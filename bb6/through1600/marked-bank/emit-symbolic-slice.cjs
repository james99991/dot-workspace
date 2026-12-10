"use strict";
// Proposal generator. Lean independently checks replay and original semantics.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const input=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const low=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const from=Number(process.argv[5]||0),to=Number(process.argv[6]||25),which=process.argv[7]||"Slice";
A(Number.isSafeInteger(from)&&Number.isSafeInteger(to)&&0<=from&&from<to);
const read=x=>({q:x.q,l:x.l.map(([t,v])=>[t,BigInt(v)]),r:x.r.map(([t,v])=>[t,BigInt(v)])});
let s=read(input.s),u=read(input.s);
const ix=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
const ds=Object.keys(low).map(Number);
for(let k=0;k<ds.length;k++){
  const d=ds[k],i=ix.at(-1-d);
  s.l[i][1]=BigInt(low[d]);u.l[i][1]=s.l[i][1]+(2n<<BigInt(k));
}
const ser=(s,u)=>{
  A.equal(s.q,u.q);
  let live=0n;
  const st=(side)=>{
    A.equal(s[side].length,u[side].length);
    return s[side].map(([t,v],i)=>{
      const [tag,a]=u[side][i];
      A.equal(tag,t);
      A(v>0n&&a>=v&&(a-v)%2n===0n);
      const mask=(a-v)/2n;
      A(!mask||t==="W");
      A.equal(live&mask,0n);
      live|=mask;
      const slots=ds.flatMap((_,k)=>(mask>>BigInt(k))&1n?k:[]);
      return "(."+t+", "+(v-1n)+", ["+slots.join(",")+"])";
    }).join(",\n");
  };
  const out="⟨."+["mAR","mBR","mCL",null,"mEL","mFL"][s.q]+", [\n"+st("l")+"\n], [\n"+st("r")+"\n]⟩";
  A.equal(live,(1n<<BigInt(ds.length))-1n);
  return out;
};
let flags=[], k=0n, first;
for(let i=0;i<to;i++){
  if(i===from) first=ser(s,u);
  const c=skip(s),y=c??step(s), z=c?skip(u,c.ms):step(u);
  A(y&&z);
  if(c){A.equal(z.ms,c.ms);A(!c.ffour&&!c.apacket&&!c.along&&!c.aodd);}
  if(i>=from){flags.push(c?"true":"false");k+=c?c.ms:1n;}
  s=y;u=z;
}
const last=ser(s,u);
const acc=process.env.H452_USE_ACC==="1";
const flagText=flags.length>8192?JSON.stringify(flags.map(f=>f==="true"?"1":"0").join(""))+".toList.map (· == '1')":"["+flags.join(",")+"]";
console.log("import H452Symbolic"+(acc?"Acc":"Core")+"\nnamespace BB6.H452.Symbolic\n"+
  "set_option exponentiation.threshold 4096\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\n"+
  "def actual"+which+"In : SymConfig := "+first+"\n"+
  "def actual"+which+"Out : SymConfig := "+last+"\n"+
  "def actual"+which+"Schedule : List Bool := "+flagText+"\n"+
  "theorem actual"+which+"Calc : "+(acc?"replayAcc":"replay")+" actual"+which+"Schedule actual"+which+"In"+(acc?" 0":"")+"=some ("+k+",actual"+which+"Out) := by\n"+
  "  decide +kernel\n"+
  "theorem actual"+which+"Sound (e : Nat → Nat) (n : Nat) (H : MacroAt n (interp e actual"+which+"In)) :\n"+
  "    MacroAt (n+"+k+") (interp e actual"+which+"Out) := "+(acc?"replayTail_sound":"replay_sound")+" e _ actual"+which+"Calc H\n"+
  "#print axioms actual"+which+"Sound\nend BB6.H452.Symbolic");
