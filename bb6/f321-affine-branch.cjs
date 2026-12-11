"use strict";
const A=require("node:assert/strict");
const {exactParents}=require("./f321-moving-high.cjs");
const {fullStep}=require("./f321-backward-reset.cjs");
const mod=(n,m)=>(n%m+m)%m;
const at=([a,u,d,v],j)=>[a+u*j,d+v*j];
const even=n=>mod(n,2n)===0n;
const div=(a,b)=>{A(a%b===0n);return a/b;};
function split([a,u,d,v]){
 if(d<=2n||u<0n||v<0n||!even(v)||u%4n!==0n)return null;
 const h=even(d)?null:[a+(d-3n)/2n+2n,u+v/2n,(d-3n)/2n,v/2n];
 // a < 6 at the left endpoint means a different guard at larger j.
 if(mod(a+2n,4n)===0n&&a<6n)return null;
 const f=mod(a+2n,4n)===0n?[(a-6n)/4n,u/4n,d+3n*((a-6n)/4n),v+3n*u/4n]:null;
 return [h,f];
}
function leaf([a,u,d,v]){
 const da=(m)=>v%m===0n?mod(d,m):null,aa=(m)=>u%m===0n?mod(a,m):null;
 if(da(3n)===0n)return {type:"polarity"};
 if(da(3n)===1n&&(aa(2n)===1n||da(2n)===0n))return {type:"polarity"};
 if(da(3n)===2n&&da(2n)!==null&&aa(2n)!==null&&da(2n)!==aa(2n))return {type:"polarity"};
 if(aa(2n)===1n&&[0n,2n,3n].includes(da(4n)))return {type:"odd"};
 if(da(2n)!==0n||d<=2n)return null;
 if(aa(4n)!==null&&mod(a+2n,4n)!==0n)return {type:"counter"};
 let k=0n,B=a+2n,G=u;
 while(B>0n&&B%4n===0n&&G%4n===0n){k++;B/=4n;G/=4n;}
 if(B%4n===2n&&G%4n===0n)return {type:"oddValuation",k,q:(B-2n)/4n,dq:G/4n};
 if(B%2n===1n&&G%2n===0n&&(u+v-G)%4n===0n&&mod(a+d-B+1n-6n*k,4n)!==0n)
  return {type:"farOdd",k,B,G};
 return null;
}
function climb(x,fuel=12){
 const l=leaf(x);
 if(l)return {x,l};
 if(!fuel)return null;
 const p=split(x);
 if(!p)return null;
 const H=p[0]&&climb(p[0],fuel-1),F=p[1]&&climb(p[1],fuel-1);
 if((p[0]&&!H)||(p[1]&&!F))return null;
 return {x,H,F};
}
function aut(pre,p){
 return pre===181?[[468n*p+217n,7488n,300n*p+137n,4800n],
   [42n*p+18n,672n,726n*p+331n,11616n]]:
   [[468n*p+334n,7488n,300n*p+212n,4800n]];
}
function formula(a,u){return u===0n?String(a):a===0n?u+"*j":u+"*j+"+a;}
function expr([a,u,d,v]){return [formula(a,u),formula(d,v)];}
function pad(n){return " ".repeat(n);}
function generate(t,depth=0){
 const {x,l}=t;
 const [a,d]=expr(x);
 if(l){
  const k=l.k===undefined?null:String(l.k);let out=[pad(depth)+"intro h"];
  if(l.type==="polarity")return [...out,pad(depth)+"have p := authenticCounterPolarity h",pad(depth)+"unfold CounterPolarity at p",pad(depth)+"omega"];
  if(l.type==="odd")return [...out,pad(depth)+"have p := authenticOddFirstModFour h (by omega)",pad(depth)+"omega"];
  if(l.type==="counter")return [...out,pad(depth)+"have p := counterEvenDRequiresFour h (by omega) (by omega)",pad(depth)+"omega"];
  if(l.type==="oddValuation")return [...out,pad(depth)+`exact noAuthenticEvenSecondOddValuation (k:=${k}) (q:=${formula(l.q,l.dq)}) (by omega) (by simp <;> omega) h`];
  if(l.type==="farOdd")return [...out,pad(depth)+`have p := evenAboveResetOddSource (k:=${k}) (U:=${formula(l.B,l.G)}) h (by omega) (by omega) (by simp <;> omega) (by omega)`,pad(depth)+"omega"];
  throw Error(l.type);
 }
 let out=[pad(depth)+"apply closeAboveReset (by omega)"];
 for(const [key,c] of [["H",t.H],["F",t.F]]){
  out.push(pad(depth)+"· intro "+(key==="H"?"par guard":"par lower guard"));
  if(!c){out.push(pad(depth+2)+"omega");continue;}
  const [x,y]=expr(c.x);
  const a1=key==="H"?`(${a})+((${d})-3)/2+2`:`((${a})-6)/4`;
  const d1=key==="H"?`((${d})-3)/2`:`(${d})+3*(((${a})-6)/4)`;
  // Change the goal to the exact numeric affine predecessor before
  // invoking the proof tree, with all generated equalities checked.
  out.push(pad(depth+2)+`have hA : ${a1}=${x} := by omega`);
  out.push(pad(depth+2)+`have hD : ${d1}=${y} := by omega`);
  out.push(pad(depth+2)+(key==="H"?"rw [hA,hD]":"rw [hD,hA]"));
  out.push(...generate(c,depth+2));
 }
 return out;
}
function audit(){
 let n=0,steps=0,leaves=0;
 function check(t,j){
  const [a,d]=at(t.x,j);
  if(t.l){leaves++;return;}
  const ps=[];
  if(t.H)ps.push([...at(t.H.x,j),"H"]);
  if(t.F)ps.push([...at(t.F.x,j),"F"]);
  A.deepEqual(exactParents(a,d),ps);
  for(const [x,y,z] of ps){A.deepEqual(fullStep(x,y),[a,d,z]);steps++;}
  if(t.H)check(t.H,j);
  if(t.F)check(t.F,j);
 }
 for(const v of selected())for(const j of [...Array.from({length:80},(_,i)=>BigInt(i)),2n**192n,10n**400n]){
  n++;
  for(const t of v.ts)check(t,j);
 }
 console.log(JSON.stringify({classes:selected().map(v=>[v.pre,Number(v.n)]),parameterSamples:n,guardedEdges:steps,leaves}));
}
function selected(){
 const solved=[];
 for(const pre of [181,277])for(let n=0n;n<16n;n++){
  const ts=aut(pre,n).map(x=>climb(x));
  if(ts.every(Boolean))solved.push({pre,n,ts});
 }
 return solved;
}
function emit(){
 const lines=["import F321BranchJoin","","set_option maxRecDepth 8192","set_option maxHeartbeats 2000000","","namespace BB6.F321",""];
 for(const {pre,n,ts} of selected()){
  const name=`gate${pre}Residue${n}`;
  for(const [i,t] of ts.entries()){
   const [x,y]=expr(t.x);
   lines.push(`private theorem ${name}Leaf${i} (j : Nat) : ¬ CounterReach (${x}) (${y}) := by`,...generate(t,2),"");
  }
  const eq=pre===181?"gate181RayParents":"gate277RaySource";
  const d=384n*n+BigInt(pre);
  lines.push(`theorem ${name} (j : Nat) : ¬ CounterReach (6144*j+${d+1n}) (6144*j+${d}) := by`);
  lines.push("  intro h",`  have E := ${eq} (16*j+${n})`);
  lines.push(`  have ea : 384*(16*j+${n})+${pre+1}=6144*j+${d+1n} := by omega`,
   `  have ed : 384*(16*j+${n})+${pre}=6144*j+${d} := by omega`,"  rw [ea,ed] at E");
  if(pre===181){lines.push("  rcases E.mp h with h | h");}
  else lines.push("  have h := E.mp h");
  for(const [i,t] of ts.entries()){
   const [a,b]=expr(t.x);
   const slopes=pre===181?(i===0?[468,217,300,137]:[42,18,726,331]):[468,334,300,212];
   const lead=pre===181?"  · ":"  ";
   const tab=pre===181?"    ":"  ";
   lines.push(lead+`have e1 : ${slopes[0]}*(16*j+${n})+${slopes[1]}=${a} := by omega`,
    tab+`have e2 : ${slopes[2]}*(16*j+${n})+${slopes[3]}=${b} := by omega`,
    tab+"rw [e1,e2] at h",tab+`exact ${name}Leaf${i} j h`);
  }
  lines.push("",`#print axioms ${name}`,"");
 }
 for(const pre of [181,277]){
  const rejected=selected().filter(x=>x.pre===pre).map(x=>Number(x.n));
  const live=Array.from({length:16},(_,i)=>i).filter(i=>!rejected.includes(i));
  lines.push(`theorem gate${pre}Residues (n : Nat) (r : CounterReach (384*n+${pre+1}) (384*n+${pre})) :`,
   "    "+live.map(i=>`n%16=${i}`).join(" ∨ ")+" := by",
   "  apply Classical.byContradiction","  intro h",
   `  have E : ${rejected.map(i=>`n%16=${i}`).join(" ∨ ")} := by omega`,
   `  rcases E with ${rejected.map(()=>"e").join(" | ")}`);
  for(const i of rejected){
   const b=384*i+pre;
   lines.push(`  · have a : 6144*(n/16)+${b+1}=384*n+${pre+1} := by omega`,
    `    have d : 6144*(n/16)+${b}=384*n+${pre} := by omega`,
    `    exact gate${pre}Residue${i} (n/16) (by rwa [a,d])`);
  }
  lines.push("",`#print axioms gate${pre}Residues`,"");
 }
 lines.push("end BB6.F321","");
 console.log(lines.join("\n"));
}
if(require.main===module){
 if(process.argv.includes("--lean"))emit();
 else audit();
}
module.exports={at,leaf,split,selected,climb,generate};
