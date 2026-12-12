"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g).flatMap((op,i)=>op==="---"?[]:[{from:i>>1,read:String(i%2),to:op.charCodeAt(2)-65,d:op[1]==="R"?1:-1,w:op[0]}]);
const pat=(q,L,R,word)=>[q,L,R,word];
const key=([q,L,R,w])=>q+";"+L+";"+R+";"+w;
function get([q,L,R,w],x){return x<L||x>R?"?":w[x-L];}
function normalize(q,L,R,w){
 const f=w.search(/[01]/);if(f<0)return [q,0,-1,""];const s=w.length-w.match(/[?]*$/)[0].length;
 return [q,L+f,L+s-1,w.slice(f,s)];
}
function parents(p) {
 const [q,L,R,w]=p;
 return table.flatMap(h=>{
   if(h.to!==q)return [];
   const old=get(p,-h.d);if(old!=="?"&&old!==h.w)return [];
   const a=Math.min(0,L+h.d),b=Math.max(0,R+h.d);let t="";
   for(let j=a;j<=b;j++)t+=j===0?h.read:get(p,j-h.d);
   return [normalize(h.from,a,b,t)];
 });
}
const hitBlank=([q,L,R,w])=>q===0&&!w.includes("1");
function prove(p,max=50,cap=3000){
 const D=new Map(),add=(k,d,w)=>{if(!D.has(k))D.set(k,[d,w]);};
 add(key(p),0,p);
 for(const [k,[d,q]] of D){
  if(hitBlank(q))return null;
  if(D.size>cap)return null;
  for(const s of parents(q)){
    const k=key(s);
    if(D.has(k))continue;
    if(d===max)return null;
    add(k,d+1,s);
  }
 }
 return {size:D.size,depth:Math.max(...Array.from(D.values(),v=>v[0]))};
}
const cases=[
 {label:"B",mode:1,W:"100",radius:8,expected:["00110011","00110110","00110111"]},
 {label:"E, one left one",mode:4,W:"0100",radius:7,expected:["0110011","0110110","0110111"]},
 {label:"E, at least three left ones",mode:4,W:"11100",radius:7,expected:["0110011","0110110","0110111"]},
];
for(const {label,mode,W,radius,expected} of cases){
 const L=1-W.length,history=[],cuts=[];
 let branches=[""],pending=[];
 for(let r=0;r<=radius;r++){
   pending=[];
   for(const p of branches){
     const root=pat(mode,L,r,W+p), c=prove(root,40,1200);
     if(!c)pending.push(p);
     else cuts.push({p,...c});
   }
   history.push({r,left:pending.length});
   branches=pending.flatMap(p=>[p+"0",p+"1"]);
 }
 A.deepEqual(pending,expected);
 console.log(JSON.stringify({label,excludedPrefixes:cuts,remaining:pending,history}));
}
