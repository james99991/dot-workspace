"use strict";
const {step}=require("./h452-frontier.cjs");
const Q=[["W",39],["Z",2],["W",2],["O",2]], N=2291, chunkSize=40;
const base=[4,18,34,4], vars=["a","b","c","d"], names=["mAR","mBR","mCL","","mEL","mFL"];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function trace(x,Q0=Q){
 const w=base.map((k,i)=>k+2*x[i]);
 let s={q:4,l:[["O",3],...Q0],r:[["W",2],["O",2],["W",w[0]],["O",2],["W",w[1]],["O",2],["W",w[2]],["O",2],["W",w[3]]]},out=[];
 for(let i=0;i<=N;i++,s=step(s)){
  if(!s||!same(s.l.slice(-Q0.length),Q0))throw Error(JSON.stringify({i,x,s}));
  out.push({q:s.q,l:s.l.slice(0,-Q0.length),r:s.r});
 }return out;
}
const v=trace([0,0,0,0]), one=vars.map((_,j)=>trace(vars.map((_,i)=>Number(i===j))));
function coeff(i,side,j){const [t,k]=v[i][side][j];return one.map(o=>{
 const z=o[i][side][j];if(z?.[0]!==t)throw Error('type mismatch '+JSON.stringify({i,side,j,z,t}));return z[1]-k;
 });}
for(const x of [[0,0,0,0],[49,40,480,63],[10,115,3,18],[0,2,70,0],[0,1,1,0],[3,0,0,3]]){
 const z=trace(x);
 for(let i=0;i<=N;i++)for(const side of ['l','r']){
   const y=v[i][side].map(([t,k],j)=>[t,k+coeff(i,side,j).reduce((s,c,k)=>s+c*x[k],0)]);
   if(!same(y,z[i][side])||z[i].q!==v[i].q)throw Error(JSON.stringify({x,side,i,y,observed:z[i]}));
 }
}
const sec=(i,side)=>v[i][side].map(([t,k],j)=>{
 const c=coeff(i,side,j); if(c.some(n=>n<0))throw Error(JSON.stringify({i,side,j,c,k}));
 const eq=c.map((n,s)=>n?n+'*'+vars[s]:null).filter(Boolean);
 if(k!==1||!eq.length)eq.push(''+(k-1));
 return '(.'+t+','+eq.join('+')+')::';
}).join('');
const row=(i)=>'⟨.'+names[v[i].q]+','+sec(i,'l')+'Q,'+sec(i,'r')+'[]⟩';
if(process.argv[2]!=="lean"){console.log(row(0));console.log(row(N));console.log('all probes fit the 2291-step affine trace');process.exit();}
const max=Number(process.argv[3]||N);
for(let start=0;start<max;start+=chunkSize){
 const len=Math.min(chunkSize,max-start), end=start+len;
 console.log('set_option maxHeartbeats 6000000 in\nprivate theorem fourClockPiece'+start+' {n : Nat} (a b c d : Nat) (Q : List (TokL × Nat))\n    (h : MacroAt n '+row(start)+') :\n    MacroAt (n+'+len+') '+row(end)+' ∧ ClockQuiet Q n '+len+' := by');
 console.log('  have q0 : ClockQuiet Q n 0 := clockQuietRoot h (by clock_hidden)');
 for(let j=1;j<=len;j++){
   console.log('  have h'+j+' : MacroAt (n+'+j+') '+row(start+j)+' := .next '+(j===1?'h':'h'+(j-1))+' (by clock_step)');
   console.log('  have q'+j+' : ClockQuiet Q n '+j+' := clockQuietExtend (k := '+(j-1)+') h'+j+' (by clock_hidden) q'+(j-1));
 }
 console.log('  exact ⟨h'+len+',q'+len+'⟩');
}
if(max===N){
 console.log('set_option maxHeartbeats 6000000 in\ntheorem fourEvenClockRecoversX {n : Nat} (a b c d : Nat) (Q : List (TokL × Nat))\n    (h : MacroAt n '+row(0)+') :\n    MacroAt (n+'+N+') '+row(N)+' ∧ ClockQuiet Q n '+N+' := by');
 for(let i=0;i<N;i+=chunkSize){
   const len=Math.min(chunkSize,N-i), j=i+len;
   console.log('  obtain ⟨step'+j+',seg'+j+'⟩ := fourClockPiece'+i+' a b c d Q '+(i===0?'h':'h'+i));
   console.log('  have h'+j+' : MacroAt (n+'+j+') '+row(j)+' := by simpa [Nat.add_assoc] using step'+j);
   console.log(i===0?'  have quiet'+j+' := seg'+j:'  have quiet'+j+' : ClockQuiet Q n '+j+' := clockQuietJoin (k := '+i+') (k2 := '+len+') quiet'+i+' seg'+j);
 }
 console.log('  exact ⟨h'+N+',quiet'+N+'⟩');
}
