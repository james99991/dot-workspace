"use strict";
const assert=require("node:assert/strict");
const {step}=require("./h452-frontier.cjs");
const mode=["mAR","mBR","mCL",null,"mEL","mFL"];
const vars=["v","x","y","z","k","b"];
const size=vars.length, limit=573;
const tailMarker=777777;
function run(p){
 const [v,x,y,z,k,b] = p;
 let s={q:0,l:[["O",1],["W",1],["O",2],["W",1],["Z",1],["W",2*v+3],["Z",1],["W",2],["O",1],["W",k+1],["Z",2],["W",b+1],["O",tailMarker]],r:[["W",2*x+20],["O",2],["W",2*y+42],["O",2],["W",2*z+2]]};
 const tr=[s];
 for(let i=1;i<=limit;i++){
   s=step(s);assert(s,JSON.stringify({p,i}));tr.push(s);
 }
 return tr;
}
const p0=Array(size).fill(0), basal=run(p0);
const perturbed=p0.map((_,i)=>run(p0.map((_,j)=>+(i===j))));
const shape=s=>[s.q,s.l.map(t=>t[0]),s.r.map(t=>t[0])];
for(const tr of perturbed)assert.deepEqual(tr.map(shape),basal.map(shape));
const pred=basal.map((s,i)=>({
 q:s.q,l:s.l.map(([t,d],j)=>[t,d,perturbed.map(tr=>tr[i].l[j][1]-d)]),
 r:s.r.map(([t,d],j)=>[t,d,perturbed.map(tr=>tr[i].r[j][1]-d)])
}));
for(const p of [[49,40,480,48,38,1],[9,1,1,3,7,5],[2,56,35,0,9,3],[8,0,0,0,4,0],[0,0,1,2,0,89],[1,0,13,0,3,2],[0,48,1,2,1,2]]) {
 const actual=run(p);
 const realize=l=>l.map(([t,d,m])=>[t,d+m.reduce((u,m,i)=>u+m*p[i],0)]);
 assert.deepEqual(actual.map(s=>({q:s.q,l:s.l,r:s.r})),pred.map(s=>({q:s.q,l:realize(s.l),r:realize(s.r)})));
}
function leanSide(side){
 const arr=side.map(([t,d,m])=>{
   if(d===tailMarker){assert(m.every(z=>z===0));return "L";}
   assert(m.every(z=>z>=0)&&d>0,JSON.stringify([t,d,m]));
   let es=m.flatMap((z,i)=>!z?[]:[(z===1?"":z+"*")+vars[i]]);
   if(d>1||!es.length)es.push(String(d-1));
   return "(."+t+","+es.join("+")+")";
 });
 if(arr.at(-1)!=="L")arr.push("[]");
 return arr.join("::");
}
const cfg=i=>{const s=pred[i];return `⟨.${mode[s.q]},${leanSide(s.l)},${leanSide(s.r)}⟩`;};
const exp=i=>`MacroAt (n+${i}) ${cfg(i)}`;
const cuts=[0,55,110,165,220,275,330,385,440,495,551,573];
const params=vars.join(" ");
for(let idx=1;idx<cuts.length;idx++){
 const start=cuts[idx-1], end=cuts[idx], len=end-start;
 console.log(`set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2200000 in
private theorem tripleWordPacketBlock${idx} {n : Nat} (${params} : Nat)
    (L : List (TokL × Nat)) (h : MacroAt n ${cfg(start)}) :
    MacroAt (n+${len}) ${cfg(end)} := by`);
 for(let i=1;i<=len;i++)
   console.log(`  have h${i} : MacroAt (n+${i}) ${cfg(start+i)} := .next ${i>1?'h'+(i-1):'h'} (by packet_clock_step)`);
 console.log(`  exact h${len}\n`);
}
console.log(`/-- Exact forward carrier feeding the finite four-word recovery. Its
affine trace is generated from concrete trials; every row is proved
against the original counted macro rule, with no numerical extrapolation. -/
theorem aTripleWordPacketFeedsFourDonor {n : Nat} (${params} : Nat)
    (L : List (TokL × Nat)) (h : MacroAt n ${cfg(0)}) :
    ${exp(275)} ∧
    ${exp(551)} ∧
    ${exp(573)} := by`);
for(let idx=1;idx<cuts.length;idx++){
 const pre=idx===1?"h":`h${cuts[idx-1]}`;
 console.log(`  have h${cuts[idx]} : ${exp(cuts[idx])} := tripleWordPacketBlock${idx} ${params} L ${pre}`);
}
console.log("  exact ⟨h275,h551,h573⟩\n\n#print axioms aTripleWordPacketFeedsFourDonor");
