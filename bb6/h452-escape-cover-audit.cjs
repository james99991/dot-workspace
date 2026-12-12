"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const P="1110110",m=Number(process.argv[2]??2);
function parents([q,L,R]){
 const bits=new Map([...L].map((v,i)=>[-i,v]).concat([...R].map((v,i)=>[i+1,v])));
 const a=[];
 for(let i=0;i<12;i++){
  const op=table[i];if(op==="---"||op.charCodeAt(2)-65!==q)continue;
  const d=op[1]==="R"?1:-1;
  if(bits.has(-d)&&bits.get(-d)!==op[0])continue;
  const map=new Map([[0,String(i%2)]]);
  for(const [x,b] of bits)if(x!==-d)map.set(x+d,b);
  const lo=Math.min(...map.keys()),hi=Math.max(...map.keys());
  const l=Array.from({length:1-lo},(_,i)=>map.get(-i)),r=Array.from({length:hi},(_,i)=>map.get(i+1));
  A(l.every(x=>x!==undefined)&&r.every(x=>x!==undefined));
  a.push([i>>1,l.join(""),r.join("")]);
 }
 return a;
}
const rejects=([q,l,r])=>q!==0||l.includes("1")||r.includes("1");
const key=JSON.stringify;
function full(root){
 const seen=new Map([[key(root),root]]);
 for(const z of seen.values()){
  A(seen.size<100000);A(rejects(z));
  for(const x of parents(z)){const k=key(x);if(!seen.has(k))seen.set(k,x);}
 }
 return [...seen.values()];
}
function bank(initial){
 const m=new Map(),add=x=>{const [q,l,r]=x,k=q+"/"+l;
  if(!m.has(k))m.set(k,new Map());
  m.get(k).set(r,x);
 };
 for(const x of initial)add(x);
 function covers([q,l,r]){
  for(let i=1;i<=l.length;i++){
   const L=m.get(q+"/"+l.slice(0,i));if(!L)continue;
   for(let j=0;j<=r.length;j++){const h=L.get(r.slice(0,j));if(h)return h;}
  }
  return null;
 }
 return {add,covers};
}
function minimize(list){
 const b=bank([]),short=[];
 for(const x of list.sort((a,b)=>(a[1].length+a[2].length)-(b[1].length+b[2].length))){
   if(b.covers(x))continue;b.add(x);short.push(x);
 }
 return short;
}
function shrink(root,cap){
 let rows=minimize(full(root));
 const stages=[rows.length];
 for(let k=0;k<cap;k++){
  const b=bank(rows),next=[];
  for(const x of rows){
   let p=x;
   while(true){
    const l=p[1].length>1?[p[0],p[1].slice(0,-1),p[2]]:null;
    const r=p[2].length?[p[0],p[1],p[2].slice(0,-1)]:null;
    const good=[l,r].find(y=>y&&rejects(y)&&parents(y).every(b.covers));
    if(!good)break;
    b.add(good);p=good;
   }
   next.push(p);
  }
  const short=minimize(next);
  stages.push(short.length);
  const br=bank(short);
  A(br.covers(root));
  A(short.every(v=>rejects(v)&&parents(v).every(br.covers)));
  if(short.length===rows.length&&short.every((v,i)=>key(v)===key(rows[i])))break;
  rows=short;
 }
 return {rows,stages};
}
const family=[], group=[];
const phase=process.argv[3]??"all";
const canon=([q,L,R])=>[q,[...L].map((x,i)=>[-i,x]).concat([...R].map((x,i)=>[i+1,x]))];
for(const [id,G] of ["1110010","11100111"].entries()){
 for(const [q,stem,right] of [[0,"0110110"+P.repeat(m-1),"1001101110"],[2,"1111"+P.repeat(m),"101110"]]){
  if(phase!=="all"&&phase!==String(id))continue;
  const root=[q,stem+G,right],z=shrink(root,30);
  console.error(JSON.stringify({m,q,G,stages:z.stages}));
  family.push({L:root[1],R:root[2],q,root,tag:"m"+m+"Q"+q+"G"+id});
  group.push(...z.rows);
 }
}
const rows=minimize(group),br=bank(rows),by=new Map(rows.map((x,i)=>[key(x),i]));
const cover=x=>{const a=br.covers(x);A(a);return by.get(key(a));};
const es=rows.map(x=>parents(x).map(cover));
console.error(JSON.stringify({compressed:rows.length}));
console.log("[]");
console.log(JSON.stringify({namespace:"FollowCover"+m,compressed:true,
  groups:[{prefix:"cover"+m+"_"+phase,cert:rows.map(canon),edges:es,
    targets:family.map(({root,...x})=>({...x,index:cover(root)}))}]}));
