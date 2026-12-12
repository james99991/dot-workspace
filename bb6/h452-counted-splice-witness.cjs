"use strict";
const A=require("node:assert/strict");
const {raw}=require("./h452-splice-literal.cjs");
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function step(s){
 const [q,xs]=s,instr=tab[q*2+Number(xs.includes(0))];
 if(instr==="---")return null;
 const d=instr[1]==="R"?1:-1;
 return [instr.charCodeAt(2)-65,[...(instr[0]==="1"?[-d]:[]),...xs.filter(x=>x!==0).map(x=>x-d)]];
}
function ticks(s,n){for(let i=0;i<n;i++){s=step(s);A(s);}return s;}
function canonical(s){return [s[0],[...s[1]].sort((a,b)=>a-b)];}
function checkReference(s,begin,n){
 const x=raw(begin[0],begin[1],n);
 A.equal(x.t,n);A.deepEqual(canonical(s),[x.q,x.ones]);return x;
}
const paired=process.argv.includes("adjacent");
const na=paired?1475:1382,nb=paired?1137:1136,n=paired?154:157,q=paired?1:0,c=paired?20:19;
const a=ticks([0,[]],na),b=ticks([0,[]],nb);
checkReference(a,[0,[]],na);checkReference(b,[0,[]],nb);
const left=x=>x[1].filter(i=>i<0),right=x=>x[1].filter(i=>i>=0);
for(const s of [a,b]){
 A.equal(s[0],q);A.equal(left(s).length,c);A.equal(right(s).length,14);
 A.equal(new Set(s[1]).size,c+14);A(s[1].includes(-1));A.equal(s[1].includes(0),paired);
}
const adjacent=x=>x.filter(i=>x.includes(i+1)).length;
if(paired){
 A.equal(adjacent(left(a)),9);A.equal(adjacent(left(b)),11);
 A.equal(adjacent(right(a)),6);A.equal(adjacent(right(b)),8);
}
const mix=[q,[...left(a),...right(b)]],t=ticks(mix,n);
A(step(t)===null);A(checkReference(t,mix,n).halted);
if(process.argv[2]!=="lean"){console.log(JSON.stringify({a:canonical(a),b:canonical(b),mix:canonical(mix),t:canonical(t)}));process.exit();}
const lines=[];
const out=s=>lines.push(s);
const def=(name,s)=>out(`def ${name} : ExactPat := ⟨.${"ABCDEF"[s[0]]},[${s[1].join(",")}]⟩`);
out(`import H452Backward
namespace BB6.H452.${paired?"AdjacentSplice":"CountedSplice"}
open BB6.H452.Backward
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem ticksAdd (m n : Nat) (p : ExactPat) :
    exactTicks (m+n) p=(exactTicks m p).bind (exactTicks n) := by
  induction m generalizing p with
  | zero => simp [exactTicks]
  | succ m ih =>
    rw [Nat.succ_add,exactTicks,exactTicks]
    cases h : exactForward p with
    | none => rfl
    | some q => exact ih q

def seed : ExactPat := ⟨.A,[]⟩`);
def("originA",a);def("originB",b);
out("def mixed : ExactPat := exactSplice originA originB");def("stop",t);
function replay(prefix,n,start,stop,init){
 let z=init,x=start,steps=[],cut=100;
 for(let i=0;i<n;i+=cut){
  const k=Math.min(cut,n-i);
  z=ticks(z,k);const last=i+k===n,y=last?stop:prefix+(i+k);
  if(!last)def(y,z);
  const lemma=prefix+"Step"+i;
  out(`private theorem ${lemma} : exactTicks ${k} ${x} = some ${y} := by decide +kernel`);
  steps.push([lemma,k]);x=y;
 }
 out(`theorem ${prefix}Replay : exactTicks ${n} ${start} = some ${stop} := by`);
 let left=n;
 for(const [lemma,len] of steps.slice(0,-1)){
  out(`  rw [show (${left}:Nat)=${len}+${left-len} by decide,ticksAdd,${lemma},Option.bind_some]`);
  left-=len;
 }
 out("  exact "+steps.at(-1)[0]);
}
replay("a",na,"seed","originA",[0,[]]);
replay("b",nb,"seed","originB",[0,[]]);
replay("splice",n,"mixed","stop",mix);
out("end BB6.H452."+(paired?"AdjacentSplice":"CountedSplice"));
console.log(lines.join("\n"));
