"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs"),{tape,sides}=require("./f368-two-sweep.cjs");
const P="101",pair="01",B="010101",K="011101",seam="101101";
const tails=["","1","101","11010111","000000000001","01010100111","1".repeat(25),"111001010100101111111"];
const counts={thin:0,wide:0,moves:0};
function move(w,n){for(let i=0;i<n;i++)A(transition(w));counts.moves+=n;}
function audit(j,budget,right="",out="",n=0){
  for(const L of tails){
    const w=tape("0",L,P+pair+B.repeat(j)+K+right);
    move(w,58+42*j+n);
    A.equal(w.q,0);
    A.deepEqual(sides(w),{L,R:seam+B.repeat(j+1)+out,x:"1"});
    counts.thin++;
    if(L===""){
      move(w,31);
      A.equal(w.q,0);
      A.deepEqual(sides(w),{L,R:P+K+pair.repeat(2)+B.repeat(j+1)+out,x:"0"});
      counts.wide++;
    }
  }
  if(budget>=1)audit(j,budget-1,right+B,out+K,n+14);
  for(let i=0;i+2<=budget;i++)audit(j,budget-(i+2),right+K+B.repeat(i)+K,out+K+B.repeat(i+1),n+56+42*i);
}
for(let j=0;j<9;j++)audit(j,8-j);
console.log(counts);
