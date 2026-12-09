"use strict";
// Produce a checked conditional macro certificate between two exact packets.
// The counted engine proposes steps; the Lean kernel independently checks them.
const fs=require("node:fs"), os=require("node:os"), path=require("node:path");
const cp=require("node:child_process"), assert=require("node:assert/strict");
const {step}=require("../h452-frontier-big.cjs"),{skip}=require("../h452-fast-counted.cjs");
const states=fs.readFileSync(process.argv[2],"utf8").trim().split("\n").map(JSON.parse);
const first=Number(process.argv[3]),last=Number(process.argv[4]);
const id=process.argv[5]||"dTwoEarlyGap", chunk=Number(process.argv[6]||256);
assert(/^[a-zA-Z][a-zA-Z0-9_]*$/.test(id));
assert(Number.isSafeInteger(chunk)&&chunk>0&&states[first]&&states[last]&&first<last);
const big=a=>({q:a.q,l:a.l.map(([t,v])=>[t,BigInt(v)]),r:a.r.map(([t,v])=>[t,BigInt(v)])});
const json=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const conf=s=>{
  const list=a=>"["+a.map(([t,v])=>"(."+t+","+(v-1n)+")").join(",")+"]";
  return "⟨.m"+["AR","BR","CL",null,"EL","FL"][s.q]+","+list(s.l)+","+list(s.r)+"⟩";
};
let n=BigInt(states[first].i),s=big(states[first].s), end=BigInt(states[last].i),count=0;
const spans=[],rows=[{i:n,s}];
function save(kind){
  spans.push({mode:kind,calls:count,dt:n-rows.at(-1).i});
  rows.push({i:n,s:{q:s.q,l:s.l,r:s.r}}); count=0;
}
while(n<end){
  const g=skip(s,end-n);
  if(g&&g.ms<=end-n&&s.q!==1){
    if(count)save("batch");
    n+=g.ms;s=g;count=1;save("other");
  }else{
    const k=skip(s,null,false),a=k??step(s);assert(a);
    n+=k?k.ms:1n;s=a;count++;
    if(count===chunk||n===end)save("batch");
  }
}
assert.equal(n,end);assert.deepEqual({q:s.q,l:s.l,r:s.r},big(states[last].s));
const part=Number(process.argv[7]??0),parts=Number(process.argv[8]??1);
assert(Number.isSafeInteger(part)&&Number.isSafeInteger(parts)&&part>=0&&part<parts&&parts<=spans.length);
const lo=Math.floor(part*spans.length/parts),hi=Math.floor((part+1)*spans.length/parts);
spans.splice(hi);spans.splice(0,lo);rows.splice(hi+1);rows.splice(0,lo);
end=rows.at(-1).i;
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),"h452-gaps-"));
try {
  const ledger=path.join(tmp,"chunks.jsonl");
  fs.writeFileSync(ledger,rows.map(json).join("\n")+"\n");
  console.log(`section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance`);
  for(let i=0;i<rows.length;i++)
    console.log(`${i===0||i+1===rows.length?"":"private "}def ${id}S${i} : Config := ${conf(rows[i].s)}`);
  for(let i=0;i<spans.length;i++){
    const c=spans[i],n0=rows[i].i,n1=rows[i+1].i;
    if(c.mode==="batch") console.log(`private theorem ${id}Step${i} (h : MacroAt ${n0} ${id}S${i}) :
    MacroAt ${n1} ${id}S${i+1} :=
  bCertRun_sound ${c.calls} (n:=${n0}) (k:=${c.dt}) (t:=${id}S${i+1})
    (s:=${id}S${i}) (by decide +kernel) h`);
    else {
      const ext=id+"Internal"+i;
      // Large exact tape literals can exceed execFileSync's default pipe limit.
      // Keep the child exit status check, but send its source directly to disk.
      const source=path.join(tmp,"child.lean");
      const fd=fs.openSync(source,"w");
      try {
        cp.execFileSync(process.execPath,[path.join(__dirname,"..","h452-donor-second-certificate.cjs"),
          "--ledger",ledger,String(i),String(i+1),ext,"--seed"],{stdio:["ignore",fd,"inherit"]});
      } finally { fs.closeSync(fd); }
      const out=fs.readFileSync(source,"utf8");
      const first=out.indexOf("private theorem "),last=out.indexOf("\ntheorem ",first);
      assert(first>=0&&last>first,"missing generated certificate body");
      console.log(out.slice(first,last)
        .replaceAll(ext+"Start",id+"S"+i).replaceAll(ext+"End",id+"S"+(i+1))
        .replaceAll(ext+"Step"+n0,id+"Step"+i));
    }
  }
  console.log(`theorem ${id} (h : MacroAt ${rows[0].i} ${id}S0) : MacroAt ${end} ${id}S${spans.length} := by`);
  let v="h";for(let i=0;i<spans.length;i++){console.log(`  have h${i+1} := ${id}Step${i} ${v}`);v="h"+(i+1);}
  console.log(`  exact ${v}\n#print axioms ${id}\nend`);
} finally {fs.rmSync(tmp,{recursive:true,force:true});}
