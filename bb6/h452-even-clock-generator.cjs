// Generate the proposed affine tape trace; Lean checks each exact equation.
// Run with --verify to check that the source and generator match.
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {step}=require("./h452-frontier.cjs");
const L=[["W",53],["Z",2],["W",2],["O",2]], RR=[];
const N=131; // retain the opaque Q through the consuming B boundary
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function trace(a,b,L0=L, R0=RR){
 let s={q:4,l:[["O",3],...L0],r:[["W",2],["O",2],["W",2*a+4],["O",2],["W",2*b+4],...R0]},t=0,st=[];
 for(let i=0;i<=N;i++,s=step(s)){
  if(!s)throw Error('short');
  if(i)t+=s.k;
  const left=s.l.slice(-L0.length),right=R0.length?s.r.slice(-R0.length):[];
  if(!same(left,L0)||!same(right,R0))throw Error(JSON.stringify({i,a,b,s,t}));
  st.push({q:s.q,l:s.l.slice(0,-L0.length),r:R0.length?s.r.slice(0,-R0.length):s.r,t});
 }
 return st;
}
function gen(){
const v=trace(0,0), a=trace(1,0), b=trace(0,1);
for(const [x,y] of [[6,11],[30,3],[0,2],[9,0]]) {
 const w=trace(x,y);
 for(let i=0;i<=N;i++){
  const predict=(side)=>v[i][side].map(([t,d],j)=>[t,d+x*(a[i][side][j][1]-d)+y*(b[i][side][j][1]-d)]);
  if(w[i].q!==v[i].q||!same(predict('l'),w[i].l)||!same(predict('r'),w[i].r))throw Error(JSON.stringify({i,x,y,v:v[i],a:a[i],b:b[i],w:w[i]}));
 }
}
const pair=(base,pa,pb)=>{const [t,k]=base; if(pa?.[0]!==t||pb?.[0]!==t)throw Error('symbol');const c=[pa[1]-k,pb[1]-k];if(Math.min(...c)<0)throw Error(JSON.stringify({base,pa,pb}));const n=c.map((d,i)=>d?d+'*'+['a','b'][i]:null).filter(Boolean);if(k!==1||!n.length)n.push(''+(k-1));return '(.'+t+','+n.join('+')+')::';};
const row=(i)=>{const s=v[i], f=(t)=>s[t].map((x,z)=>pair(x,a[i][t][z],b[i][t][z])).join('');return '⟨.'+['mAR','mBR','mCL','','mEL','mFL'][s.q]+','+f('l')+'Q,'+f('r')+'[]⟩';};
const out=[], put=(s)=>out.push(s);
put('set_option maxHeartbeats 6000000 in\ntheorem evenLongClockRecoversX {n : Nat} (a b : Nat) (Q : List (TokL × Nat))\n    (h : MacroAt n '+row(0)+') :\n    MacroAt (n+'+N+') '+row(N)+' ∧ ClockQuiet Q n '+N+' := by');
put('  have q0 : ClockQuiet Q n 0 := clockQuietRoot h (by clock_hidden)');
for(let i=1;i<=N;i++){
 put('  have h'+i+' : MacroAt (n+'+i+') '+row(i)+' := .next '+(i===1?'h':'h'+(i-1))+' (by\n    clock_step)');
 put('  have q'+i+' : ClockQuiet Q n '+i+' := clockQuietExtend (k := '+(i-1)+') h'+i+' (by clock_hidden) q'+(i-1));
}
put('  exact ⟨h'+N+',q'+N+'⟩');
 return out.join("\n")+"\n";
}
const result=gen();
if(process.argv[2]==="--verify"){
  const proof=fs.readFileSync(path.join(__dirname,"H452.lean"),"utf8");
  const marker="-- BEGIN GENERATED EVEN CLOCK\n", end="-- END GENERATED EVEN CLOCK";
  const frag=proof.split(marker)[1]?.split(end)[0];
  assert.equal(frag,result);
  console.log("H452: the 131-step affine candidate trace matches the Lean source; Lean checks every step");
} else process.stdout.write(result);

