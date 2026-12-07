"use strict";
const assert=require("node:assert/strict");
const bits=x=>x.toString(16).length*4; // width error at most 3
const branch=(a,d)=>a===d+1n?'T':(a>=d+2n?'H':(a===d?'E':(d>=3n*a+1n?'F':'M')));
function unit(a,d){
 switch(branch(a,d)){
  case 'T': return null;
  case 'H': return [a-d-2n,2n*d+3n];
  case 'E': return [2n*a+4n,1n];
  case 'F': return [4n*a+6n,d-3n*a];
  case 'M': return [4n*a+6n,(d-a)%2n===0n?2n:1n];
 }
}
function block(a,d){
 const mode=branch(a,d),S=a+d;
 if(mode==='T')return null;
 if(mode==='E'||mode==='M')return [...unit(a,d),1,mode];
 const high=mode==='H';
 const base=high?2n*(d+3n):4n*(a+2n);
 const good=i=>(base<<BigInt(high?i:2*i))<=S+BigInt(high?i+4:6*i+7);
 let h=Math.max(0,Math.floor((bits(S)-bits(base))/(high?1:2)));
 while(h>0&&!good(h-1))h--;
 while(good(h))h++;
 const Sum=S+BigInt(high?h:6*h);
 if(high){const D=((d+3n)<<BigInt(h))-3n;return [Sum-D,D,h,mode];}
 const A=((a+2n)<<BigInt(2*h))-2n;return [A,Sum-A,h,mode];
}
function grid(){
 for(let a=0n;a<=65n;a++)for(let d=0n;d<=65n;d++){
  const p=block(a,d);
  if(!p){assert.equal(unit(a,d),null);continue;}
  let x=a,y=d,k=0;do {assert.equal(branch(x,y),p[3]);[x,y]=unit(x,y);k++;}while(k<p[2]);
  assert.deepEqual([x,y],p.slice(0,2));
  if(p[3]==='F'||p[3]==='H')assert.notEqual(branch(x,y),p[3]);
 }
}
grid();
const N=Number(process.argv[2]||1000), lim=Number(process.argv[3]||2500000);
let a=1n,d=1n,r=0,total=0,k=0;const ct={H:0,F:0,M:0,E:0};
for(;r<N&&k<lim;k++){
 const next=block(a,d);
 if(!next){console.log(JSON.stringify({halt:true,r,total,k,a:a.toString(),d:d.toString()}));process.exit();}
 [a,d]=next;
 ct[next[3]]++;total+=next[2];
 if(next[3]==='M'||next[3]==='E'){
  r++; if(r%10000===0)console.log(JSON.stringify({r,k,total,bitBound:bits(a),phase:Number(d)}));
 }
}
if(N===1000){
 assert.equal(r,1000); assert.equal(total,288905); assert.equal(d,1n);
 assert.equal(a.toString(16).slice(-64),"bfccb133ddc4493c4b20b89bc5600a219a5621046c40eeef3b75c6663c53d35e");
}
console.log(JSON.stringify({verdict:"finite prefix only",r,k,total,bitBound:bits(a+d),ct,aEnd:a.toString(16).slice(-64),dEnd:d.toString(16).slice(-64)}));
