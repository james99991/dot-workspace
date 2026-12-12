"use strict";
const A=require("node:assert/strict");
const pick=(here,there)=>require("node:fs").existsSync(__dirname+"/"+here)?here:there;
const {minimize}=require(pick("./h452-dfa-kernel.cjs","../h452-dfa-kernel.cjs"));
function padLeft(x){
 const may=x.a.slice();
 let change=true;while(change){change=false;x.t.forEach(([z],i)=>{if(!may[i]&&may[z]){may[i]=true;change=true;}});}
 const S=[],ids=new Map(),table=[],a=[];
 function id(p,q,h){const k=[p,q,h].join();if(!ids.has(k)){ids.set(k,S.length);S.push([p,q,h]);}return ids.get(k);}
 id(0,0,0);
 for(const [p,q,h] of S){
  const r=x.t[q];
  a.push(p===2&&may[h]);
  if(p===0)table.push([id(0,r[0],0),id(0,r[1],0),id(1,r[2],0)]);
  else if(p===1)table.push([id(2,r[0],r[0]),id(2,r[1],r[1]),id(3,0,0)]);
  else if(p===2)table.push([id(2,r[0],h),id(2,r[1],r[1]),id(3,0,0)]);
  else table.push([id(3,0,0),id(3,0,0),id(3,0,0)]);
 }
 return minimize({t:table,a});
}
function padRight(x){
 let zs=new Set([0]);for(const q of zs)zs.add(x.t[q][0]);
 const rows=[],ids=new Map(),table=[],a=[];
 function id(start,S){const arr=[...new Set(S)].sort((a,b)=>a-b),key=start+":"+arr.join();
   if(!ids.has(key)){ids.set(key,rows.length);rows.push([start,arr]);}return ids.get(key);
 }
 id(true,zs);
 for(const [lead,S] of rows){
   a.push(S.some(q=>x.a[q]));
   table.push([0,1,2].map(b=>lead&&b===0?0:id(false,S.map(q=>x.t[q][b]))));
 }
 return minimize({t:table,a});
}
module.exports={padLeft,padRight};
if(require.main===module){
 const d0=JSON.parse(require("node:fs").readFileSync(0,"utf8"));
 console.log(JSON.stringify(d0.map(padLeft).map(padRight)));
}
