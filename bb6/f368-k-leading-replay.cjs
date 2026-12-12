"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs"),{tape,sides}=require("./f368-two-sweep.cjs");
const P="101",pair="01",B="010101",K="011101",J="000101",seam="101101";
const tails=["","1","101","11010111","000000000001","01010100111","1".repeat(25),"111001010100101111111"];
const counts={even:0,odd:0,empty:0,moves:0};
function move(w,n){for(let i=0;i<n;i++) A(transition(w));counts.moves+=n;}
function audit(j,budget,right="",out="",n=0){
  for(const [i,L] of tails.entries()){
    const nLead=i%4+1, R=j<0?right:B.repeat(j)+K+right;
    const z=tape("0",L,P+K.repeat(nLead)+pair.repeat(2)+R);
    move(z,(j<0?24+n:66+42*j+n)+6*(nLead-1));
    A.equal(z.q,0);
    A.deepEqual(sides(z),{L:J.repeat(nLead)+pair+L,R:j<0?K+out:seam+B.repeat(j+1)+out,x:"1"});
    if(j<0){
      move(z,5);counts.even++;
      A.equal(z.q,0);A.deepEqual(sides(z),{L:P+J.repeat(nLead-1)+pair+L,R:P+K+out,x:"0"});
    }else{
      counts.odd++;
      for(let m=0;m<2;m++){
        const lead=nLead+4*m,raw=tape("0","",P+K.repeat(lead)+pair.repeat(2)+R),q=Math.floor(lead/2);
        move(raw,66+42*j+n+6*(lead-1)+(lead%2?39:43)+44*q);
        A.equal(raw.q,0);
        const pre=lead%2?P+K+K+pair.repeat(2):P+K+B;
        A.deepEqual(sides(raw),{L:"",R:pre+(pair+K+pair.repeat(2)).repeat(q)+B.repeat(j+1)+out,x:"0"});
        counts.empty++;
      }
    }
  }
  if(budget>=1)audit(j,budget-1,right+B,out+K,n+14);
  for(let i=0;i+2<=budget;i++)audit(j,budget-(i+2),right+K+B.repeat(i)+K,out+K+B.repeat(i+1),n+56+42*i);
}
audit(-1,9);
for(let j=0;j<9;j++)audit(j,8-j);
console.log(counts);

const phase={even:0,odd:0,zeroPhase:0,moves:0};
function phaseMove(z,n){for(let i=0;i<n;i++)A(transition(z));phase.moves+=n;}
for(let n=0;n<6;n++)for(let r=0;r<6;r++)for(let j=0;j<5;j++)for(const L of tails){
  const suffix=[B.repeat(j),K+B.repeat(j)+K,B+K+B.repeat(j)+K+B][(n+r+j)%3];
  const out=[K.repeat(j),K+B.repeat(j+1),K+K+B.repeat(j+1)+K][(n+r+j)%3];
  const time=[14*j,56+42*j,84+42*j][(n+r+j)%3];
  const even=tape("0",L,P+K.repeat(n+1)+pair.repeat(r)+suffix);
  phaseMove(even,12+6*n+2*r+time);
  A.equal(even.q,0);
  A.deepEqual(sides(even),{L:pair.repeat(r+1)+J.repeat(n+1)+pair+L,R:out,x:"1"});
  phase.even++;
  if(r===0&&n%2===1){
    const q=(n+1)/2;
    phaseMove(even,44*q);
    A.equal(even.q,0);
    A.deepEqual(sides(even),{L:pair.repeat(2)+L,R:(K+B).repeat(q)+out,x:"1"});
    phase.zeroPhase++;
  }
  const odd=tape("0",L,P+K.repeat(n+1)+pair.repeat(r)+B.repeat(j)+K+suffix);
  phaseMove(odd,18+6*n+2*r+42*j+time);
  A.equal(odd.q,0);
  A.deepEqual(sides(odd),{L:pair+J+pair.repeat(r)+J.repeat(n+1)+pair+L,R:B.repeat(j)+out,x:"1"});
  phase.odd++;
  if(r===0&&n%2===0){
    const q=(n+2)/2|0;
    phaseMove(odd,44*q);
    A.equal(odd.q,0);
    A.deepEqual(sides(odd),{L:pair.repeat(2)+L,R:(K+B).repeat(q)+B.repeat(j)+out,x:"1"});
    phase.zeroPhase++;
  }
}
console.log({phase});
