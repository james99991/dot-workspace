"use strict";
const assert=require("node:assert/strict");
const {step}=require("./h452-frontier.cjs");
const mode=["mAR","mBR","mCL",null,"mEL","mFL"];
const O=n=>["O",n],W=n=>["W",n],Z=n=>["Z",n];
const T=Z(777777),R=O(777778);
const bSeed=[O(1),Z(1),O(1)];
const mk=(q,l,r)=>({q,l,r});
const specs=[
 ["coreLast",53,["a","b"],([a,b])=>mk(1,[O(3),W(a+3),T],[...bSeed,W(2*b+2)])],
 ["coreEnter",7,["a","b"],([a,b])=>mk(1,[O(3),W(a+3),T],[...bSeed,W(2*b+6),O(2),R])],
 ["coreTurn",7,["b","c","d"],([b,c,d])=>mk(1,[O(2),W(2*b+1),O(2),W(d+1),T],[W(c+2),R])],
 ["coreMiddle",25,["a","b","c"],([a,b,c])=>mk(1,[O(2),W(2*b+4),Z(1),W(a+3),T],[W(c+2),R])],
 ["coreLeave",11,["a","b","c"],([a,b,c])=>mk(1,[O(2),W(2*b+2),Z(1),W(1),Z(1),W(a+1),T],[W(c+2),R])],
 ["recoveryEnter",11,["a"],([a])=>mk(4,[O(3),T],[W(2),O(2),W(2*a+4),O(2),R])],
 ["recoveryLeave",8,["a","b","k"],([a,b,k])=>mk(1,[O(2),W(2*a+2),Z(1),W(1),Z(1),O(1),W(k+1),T],[W(b+2),R])],
 ["shortLast",23,["a","b"],([a,b])=>mk(1,[O(3),W(1),Z(1),W(a+1),T],[...bSeed,W(2*b+2)])],
 ["shortEnter",7,["a","b"],([a,b])=>mk(1,[O(3),W(1),Z(1),W(a+1),T],[...bSeed,W(2*b+4),O(2),R])],
];
function series(fn,p,n){
 let s=fn(p),r=[s];
 for(let i=1;i<=n;i++){s=step(s);assert(s,JSON.stringify({p,i}));r.push(s)}
 return r;
}
function make([name,n,vars,fn]){
 const z=vars.map(()=>0), a=series(fn,z,n), ds=vars.map((_,j)=>series(fn,vars.map((_,k)=>+(j===k)),n));
 const form=a.map((r,i)=>({q:r.q,...Object.fromEntries(["l","r"].map(side=>[side,r[side].map(([t,d],j)=>[t,d,ds.map(s=>{const [u,h]=s[i][side][j];assert.equal(t,u);return h-d;})])]))}));
 for(const z of [[0,0,0],[1,2,3],[2,11,14],[19,0,8],[257,67,0]]) {
   const p=z.slice(0,vars.length);
   const v=form.map(s=>({q:s.q,...Object.fromEntries(["l","r"].map(side=>[side,s[side].map(([t,d,c])=>[t,d+c.reduce((r,k,i)=>r+k*p[i],0)])]))}));
   for(let i=0,raw=series(fn,p,n);i<=n;i++)assert.deepEqual(v[i],{q:raw[i].q,l:raw[i].l,r:raw[i].r},JSON.stringify({name,p,i}));
 }
 function head(side){
  return side.map(([t,d,c])=>{
   assert(c.every(x=>x>=0)&&d>0,JSON.stringify({name,t,d,c}));
   if(d===T[1]||d===R[1])return d===T[1]?"T":"R";
   const expr=c.flatMap((m,i)=>m?[(m===1?"":m+"*")+vars[i]]:[]);
   if(d>1||!expr.length)expr.push(String(d-1));
   return "(."+t+","+expr.join("+")+")";
  });
 }
 function f(s,i){const h=head(s);
  if(h.at(-1)!==(i==="l"?"T":"R"))h.push("[]");
  return h.join("::");
 }
 const cfg=i=>`⟨.${mode[form[i].q]},${f(form[i].l,"l")},${f(form[i].r,"r")}⟩`;
 const turn=name==="coreTurn";
 const prefix=i=>{const h=head(form[i].l);assert.equal(h.pop(),"T");if(turn)assert.equal(h.pop(),"(.W,d)");assert(h.length>0);return "["+h.join(",")+"]";};
 const shield=turn?"((.W,d)::T)":"T";
 const noTall=name.startsWith("core")||name.startsWith("short");
 const eproof=i=>form[i].q===4?"by rintro _ ⟨_,he⟩; cases he":"by intro hm; cases hm";
 const tall=noTall?` ∧ CoreNoEThree n ${n}`:"";
 const qtail=name==="recoveryEnter"?"T":name==="recoveryLeave"?"((.W,k)::T)":null;
 const quiet=qtail?` ∧ ClockQuiet ${qtail} n ${n}`:"";
 const bindR=a[0].r.at(-1)[1]===R[1]?" (R : List (TokR × Nat))":"";
 console.log(`set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem ${name} {n : Nat} (${vars.join(" ")} : Nat) (T : List (TokL × Nat))${bindR}
    (h : MacroAt n ${cfg(0)}) :
    MacroAt (n+${n}) ${cfg(n)} ∧ CoreShield ${shield} n ${n}${quiet}${tall} := by
  have p0 := coreShieldRoot h ⟨${prefix(0)},by simp,rfl⟩`);
 if(noTall)console.log(`  have e0 := coreNoEThreeRoot h (${eproof(0)})`);
 if(qtail)console.log(`  have q0 : ClockQuiet ${qtail} n 0 := clockQuietRoot h (by clock_hidden)`);
 for(let i=1;i<=n;i++){
  console.log(`  have h${i} : MacroAt (n+${i}) ${cfg(i)} := .next ${i>1?'h'+(i-1):'h'} (by core_step)`);
  console.log(`  have p${i} := coreShieldExtend (k := ${i-1}) h${i} ⟨${prefix(i)},by simp,rfl⟩ p${i-1}`);
  if(noTall)console.log(`  have e${i} := coreNoEThreeExtend (k := ${i-1}) h${i} (${eproof(i)}) e${i-1}`);
  if(qtail)console.log(`  have q${i} := clockQuietExtend (k := ${i-1}) h${i} (by clock_hidden) q${i-1}`);
 }
 console.log(`  exact ⟨h${n},p${n}${qtail?",q"+n:""}${noTall?",e"+n:""}⟩\n\n#print axioms ${name}\n`);
}
for(const s of specs)make(s);
