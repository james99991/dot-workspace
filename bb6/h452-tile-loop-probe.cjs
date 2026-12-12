"use strict";
const A=require("node:assert/strict");
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function tile(q,dir,input,cap=250){
 const a=[...input],n=a.length,s=dir==="L"?-1:1;
 let t=q,h=0;
 const trace=[];
 for(let step=0;step<cap;step++){
  const op=tab[2*t+Number(a[h])];if(op==="---")return null;
  trace.push([t,h,a[h],op]);
  a[h]=op[0];t=op.charCodeAt(2)-65;h+=(op[1]==="R"?1:-1)*s;
  if(h<0)return null;
  if(h===n)return t===q?{input,output:a.join(""),clock:step+1,trace}:null;
 }
 return null;
}
function make(q,dir,n){
 const out=[];
 for(let d=1;d<=n;d++){
  for(let i=0;i<2**d;i++){
   const w=i.toString(2).padStart(d,"0"),z=tile(q,dir,w);
   if(!z||z.clock===w.length)continue;
   if(out.some(p=>w.startsWith(p.input)&&tile(q,dir,w.slice(p.input.length))))continue;
   out.push(z);
  }
 }
 return out;
}
if(require.main===module){
 for(let q=0;q<6;q++)for(const dir of ["L","R"]){
  const found=make(q,dir,Number(process.argv[2]??9));
  console.log(JSON.stringify({q,dir,count:found.length,short:found.slice(0,3)}));
 }
}
module.exports={tile,make};
