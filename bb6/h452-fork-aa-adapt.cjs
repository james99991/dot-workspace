"use strict";
const A=require("node:assert/strict");
const d=JSON.parse(require("fs").readFileSync(0,"utf8"));
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function fmt([q,p]){
 const m=new Map(p),lo=Math.min(...m.keys()),hi=Math.max(...m.keys());
 return [q,Array.from({length:1-lo},(_,j)=>m.get(-j)??"?").join(""),Array.from({length:hi},(_,j)=>m.get(j+1)??"?").join("")];
}
function root(q,L,R){const w=[...L].reverse().join("")+R;return [q,[...w].map((x,i)=>[i-L.length+1,x])];}
function back([q,ps]){
 return tab.flatMap((op,i)=>{
  if(op==="---"||op.charCodeAt(2)-65!==q)return [];
  const d=op[1]==="R"?1:-1;
  if(ps.some(([j,b])=>j===-d&&b!==op[0]))return [];
  return [[i>>1,[[0,String(i%2)],...ps.filter(x=>x[0]!==-d).map(([j,b])=>[j+d,b])]]];
 });
}
const rows=d.dead.map(({id,q,L,R,cert})=>({name:id,mode:q,L,R,root:cert[0],excluded:cert}));
for(const r of d.reports){
 const [mode,L,R]=fmt(r.rows[0].p);
 const name=r.id==="AA"?"AA":"BA";
 const leaves=[];
 const tree=r.rows.map(({p,next,arcs},i)=>{
  const arc=back(p).map(z=>{
   if(JSON.stringify(z)===JSON.stringify(next)){
    if(i===r.rows.length-1)leaves.push({depth:i+1,q:z,x:fmt(z)});
    return {z,live:true};
   }
   const a=arcs.find(a=>JSON.stringify(a.z)===JSON.stringify(z));A(a);
   if(a.cert)return {z,excluded:a.cert};
   A(a.alternatingF);leaves.push({depth:i+1,q:z,x:fmt(z)});
   return {z,live:true};
  });
  return [{q:p,arc}];
 });
 rows.push({name,mode,L,R,root:r.rows[0].p,tree,leaves});
}
for(const [name,q,L,R] of [["fromF",5,"1","0"],["fromA",0,"11","10"]]){
 const p=root(q,L,R),arcs=back(p),leaves=[],tree=[[{q:p,arc:arcs.map(z=>({z,live:true}))}]];
 if(name==="fromF"){A.equal(arcs.length,1);leaves.push({q:arcs[0],depth:1,x:fmt(arcs[0])});}
 else {
  for(const z of arcs)if(z[0]===2)leaves.push({q:z,depth:1,x:fmt(z)});
  else {
   const zz=back(z);A.equal(zz.length,1);
   tree.push([{q:z,arc:[{z:zz[0],live:true}]}]);
   leaves.push({q:zz[0],depth:2,x:fmt(zz[0])});
  }
 }
 rows.push({name,mode:q,L,R,root:p,tree,leaves});
}
console.log(JSON.stringify(rows));
