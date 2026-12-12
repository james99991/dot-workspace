"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const P="101",B="010101",p="01",K="011101",J="000101",M="011";
const tails=["","1","101001","111011101011","001010001","0".repeat(80)+"1"];
const strip=s=>s.replace(/0+$/,"");
const loaded=w=>w.replaceAll("A",p).replaceAll("K",J);
const wire=w=>w.replaceAll("A",p).replaceAll("K",K);
let checks=0,steps=0;
function replay(x,L,R,n,q,ans){
 const z=tape(x,L,R);
 for(let i=0;i<n;i++)A(transition(z));
 A.equal(z.q,q);
 A.deepEqual(sides(z),{x:ans.x,L:strip(ans.L),R:strip(ans.R)});
 checks++;steps+=n;
}
for(const L of tails)for(const R of tails){
 replay("1",p+J+p+P+p+L,"0"+R,47,0,{x:"1",L,R:K+P+B+"0"+R});
 replay("1",p+J+p+P+J+L,"0"+R,49,0,{x:"1",L:p+p+L,R:K+P+B+"0"+R});
}
function suffix(w,L,R){
 let n=0,skip=true;
 while(w.length>0){
  if(w[0]==="K")
   return {n:n+3,q:0,x:skip?"1":"0",L:(skip?p:P)+loaded(w.slice(1))+L,R:P+R};
  if(w.length===1)break;
  if(!skip){n+=3;w=w.slice(1);skip=true;R=P+R;continue;}
  if(w[1]==="A"){n+=5;w=w.slice(2);skip=false;R=M+R;}
  else{n+=10;w="A"+w.slice(2);skip=true;R=P+M+R;}
 }
 return {n,q:3,x:"0",L:(loaded(w)+L).slice(skip?1:0),R};
}
for(let n=0;n<=9;n++)for(let v=0;v<2**n;v++){
 const w=Array.from({length:n},(_,i)=>(v>>i)&1?"K":"A").join("");
 const data=[...w].reverse().join("")+"A";
 const work=2*w.length+4*[...w].filter(x=>x==="K").length;
 for(const L of tails)for(const R of tails){
  const ans=suffix(data,L,P+p+R);
  replay("0",L,P+wire(w)+P+R,9+work+ans.n,ans.q,ans);
 }
}
console.log({checks,steps});
