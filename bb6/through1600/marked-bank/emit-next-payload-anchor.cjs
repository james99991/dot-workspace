"use strict";
// Produce a small parametric literal lease at the first differing read.
// The anchor itself is a counted-model proposal; each literal move is checked by Lean.
const A=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const repo=path.resolve(process.argv[2]);
const {step}=require(path.join(repo,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(repo,"h452-fast-counted.cjs"));
const ds=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
const low=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:ds[1].s.q,l:ds[1].s.l.map(([k,v])=>[k,BigInt(v)]),r:ds[1].s.r.map(([k,v])=>[k,BigInt(v)])};
const indices=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(low))s.l[indices.at(-1-Number(d))][1]=BigInt(w);
let timestamp=BigInt(ds[1].i);
for(let i=0;i<4801;i++){
 const h=skip(s),y=h??step(s);A(y);timestamp+=h?h.ms:1n;s={q:y.q,l:y.l,r:y.r};
}
A.equal(s.q,4);A.equal(s.l[1][0],"W");
const origin=s.l[1][1]-1n;
let q={q:s.q,l:s.l.map(([k,v],i)=>[k,i===1?v+2n:v]),r:s.r.slice()};
const baseline=[s],tagged=[q];
for(let i=0;i<14;i++){
 const a=step(s),b=step(q);A(a&&b&&a.q===b.q&&a.l.length===b.l.length&&a.r.length===b.r.length);
 baseline.push(a);tagged.push(b);s=a;q=b;
}
const anchors=baseline.map((a,i)=>[a,tagged[i]]);
const suffix=side=>{
 const zs=anchors.flatMap(([a,b])=>[a[side],b[side]]);
 const kmin=Math.min(...zs.map(x=>x.length));let n=0;
 while(n<kmin && zs.every(x=>x.at(-1-n)[0]===zs[0].at(-1-n)[0]&&x.at(-1-n)[1]===zs[0].at(-1-n)[1]))n++;
 return Math.max(0,n-2); // Keep two common tokens visible across the boundary.
};
const ls=suffix("l"),rs=suffix("r");
const counts=[];
function form(a,b,side){
 const su=side==="l"?ls:rs, tail=side==="l"?"L":"R";
 const end=a.length-su;
 const tokens=[];
 for(let i=0;i<end;i++){
   const [k,v]=a[i],[t,z]=b[i];A.equal(k,t);
   A(z===v||(z===v+2n&&k==="W"));
   const n=v-1n;
   if(z===v) tokens.push("(."+k+","+String(n)+")");
   else {
     const c=16n+origin%2n+n-origin;
     A(c>=0n);
     counts.push([side,i,String(c)]);
     tokens.push("(.W,2*u+"+String(c)+")");
   }
 }
 return tokens.map(x=>x.replaceAll('"','')).concat([tail]).join("::");
}
const states=anchors.map(([a,b])=>"⟨.m"+["AR","BR","CL",null,"EL","FL"][a.q]+","+form(a.l,b.l,"l")+","+form(a.r,b.r,"r")+"⟩");
console.log("import H452PayloadLiteral\nnamespace BB6.H452");
console.log("/-- Prepared anchor after 4,801 counted calls: fourteen genuine literal\nmacros transport the exposed old-head payload at arbitrary same-parity surplus.\nNo ancestry from blank is claimed for this anchor. -/");
console.log("theorem h452Next2592FirstPayload (n u : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))\n    (H : MacroAt n "+states[0]+") :");
console.log("    MacroAt (n+14) "+states.at(-1)+" := by");
let last="H";
for(let i=1;i<states.length;i++){
 const cur="P"+i;
 console.log("  have "+cur+" : MacroAt (n+"+i+") "+states[i]+" := .next "+last+" (by core_step)");
 last=cur;
}
console.log("  exact "+last+"\n#print axioms h452Next2592FirstPayload\nend BB6.H452");
console.error(JSON.stringify({ls,rs,originBits:origin.toString(2).length,countedCalls:4801,literal:14}));
