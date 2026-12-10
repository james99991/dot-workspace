"use strict";
// Two small contextual schedules with the deep bank set at its
// exact lower budget. Exposed and deep even additions are independent.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]),out=path.resolve(process.argv[5]??".");
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const raw=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:raw.s.q,l:raw.s.l.map(([k,w])=>[k,BigInt(w)]),r:raw.s.r.map(([k,w])=>[k,BigInt(w)])};
const tags=Object.keys(rng).map(Number);
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const d of tags)s.l[names.at(-1-d)][1]=BigInt(rng[d]);
let u={q:s.q,l:s.l.map(x=>[...x]),r:s.r.map(x=>[...x])};
for(let i=0;i<tags.length;i++)u.l[names.at(-1-tags[i])][1]+=2n<<BigInt(i);
const src=[
 [86963,87216,45,4,147,315529120n,1419881040n,-31n],
 [93600,93924,79,1,495,26650273304640n,119926229870880n,94n]
];
const word=(k,w)=>[k,w], o=["O",2n], pp=i=>4n**BigInt(i);
const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
const head=(x,L,R,deep)=>({q:x.q,l:x.l.slice(0,L),r:[...x.r.slice(0,R),...deep]});
const half=(L,U)=>L.map(([tag,v],i)=>{
 const [t,w]=U[i];A(tag===t&&w>=v&&(w-v)%2n===0n);
 const d=(w-v)/2n;A(d===0n||tag==="W");
 const ts=tags.flatMap((_,i)=>((d>>BigInt(i))&1n)?[i]:[]);
 A.equal(ts.reduce((z,i)=>z+(1n<<BigInt(i)),0n),d);
 return `(.${tag},${v-1n},[${ts}])`;
});
const config=(x,y,n,bank)=>`⟨.${modes[x.q]},[${half(x.l,y.l).join(",\n")}],[${half(x.r.slice(0,-2*n),y.r.slice(0,-2*n)).join(",\n")}]++${bank}⟩`;
const advance=(x,z)=>{const a=z?skip(x,z.ms):null;if(z)A.equal(a?.ms,z.ms);
 const t=a??step(x);A(t);return t;};
let j=0;
for(const [a,b,L,R,n,f,C,D] of src){
 while(j<a){const z=skip(s);u=advance(u,z);s=z??step(s);A(s);j++;}
 const deep=(finish,tagged)=>Array.from({length:n},(_,i)=>[
  o,word("W",2n+(finish?(i+1===n?f*pp(i):0n):(i+1===n?0n:f*pp(i)))+(tagged?(2n<<BigInt(i+16)):0n))
 ]).flat();
 let x=head(s,L,R,deep(false,false)),y=head(u,L,R,deep(false,true));
 const init=config(x,y,n,"gapInBank"),flags=[];
 let elapsed=0n,cores=0,minLeft=L;
 while(j<b){
  minLeft=Math.min(minLeft,x.l.length);A(x.l.length>=7);
  const z=skip(s);
  s=z??step(s);A(s);u=advance(u,z);x=advance(x,z);y=advance(y,z);
  A.equal(x.q,s.q);A.equal(y.q,u.q);
  A.deepEqual(x.l,s.l.slice(0,x.l.length));A.deepEqual(y.l,u.l.slice(0,y.l.length));
  A.deepEqual(x.r.slice(0,-2*n),s.r.slice(0,-2*n));A.deepEqual(y.r.slice(0,-2*n),u.r.slice(0,-2*n));
  elapsed+=z?.ms??1n;cores+=!!z;flags.push(!!z);j++;
 }
 A.equal(elapsed,C*pp(n)+D);
 A.deepEqual(x.r.slice(-2*n),deep(true,false));A.deepEqual(y.r.slice(-2*n),deep(true,true));
 const fin=config(x,y,n,"gapOutBank"),name=`H452EarlyContextGap${a}`;
 fs.writeFileSync(path.join(out,name+".lean"),`import H452AllFrames
namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def gapInBank : SR :=
  packRails ((List.range ${n}).map fun i => (1+(if i+1=${n} then 0 else ${f}*4^i),[16+i]))
private def gapOutBank : SR :=
  packRails ((List.range ${n}).map fun i => (1+(if i+1=${n} then ${f}*4^i else 0),[16+i]))
def early${a}In : SymConfig := ${init}
def early${a}Out : SymConfig := ${fin}
def early${a}Schedule : List Bool := [${flags.join(",")}]
theorem early${a}Calc :
    contextualReplay early${a}Schedule early${a}In = some (${elapsed},early${a}Out) := by
  decide +kernel
theorem early${a}Sound (u : SL) (env : Nat → Nat) (k : Nat)
    (H : MacroAt k (interp env (addLeftContext u early${a}In))) :
    MacroAt (k+${elapsed}) (interp env (addLeftContext u early${a}Out)) :=
  contextualReplay_sound tickKeepsContext env u early${a}Schedule early${a}Calc H

#print axioms early${a}Sound
end BB6.H452.Symbolic
`);
 console.log({from:a,to:b,left:L,minLeft,right:R,deep:n,budget:String(f),cores});
}
