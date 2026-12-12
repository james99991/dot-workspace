"use strict";
const A=require("node:assert/strict");
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const s=new Set();let h=0,m=0,total=0,right=0,halts=null,first=null,last=null,obstruction=null;
const goal=Number(process.argv[2]??2000000);
for(let i=0;i<goal;i++){
 const v=j=>+s.has(h+j);
 if(m===2&&[0,-1,-2,-3,-4].map(v).join("")==="00111"&&[1,2,3,4].map(v).join("")==="0000"){
  total++; const f=[...s].filter(j=>j>h).sort((a,b)=>a-b);
  if(f.length){right++;if(!obstruction)obstruction={i,h,ones:f.slice(0,20)};}
  if(first===null)first=i;last=i;
 }
 const op=tab[2*m+v(0)];if(op==="---"){halts=i;break;}
 if(op[0]==="1")s.add(h);else s.delete(h);
 h+=op[1]==="R"?1:-1;m=op.charCodeAt(2)-65;
}
console.log(JSON.stringify({goal,total,right,halts,first,last,obstruction}));
