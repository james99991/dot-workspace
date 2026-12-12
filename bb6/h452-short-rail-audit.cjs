"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g).flatMap((op,i)=>op==="---"?[]:[{from:i>>1,read:String(i%2),to:op.charCodeAt(2)-65,d:op[1]==="R"?1:-1,w:op[0]}]);
const pat=(q,L,R,word)=>[q,L,R,word];
function atGate(l,r){const w=[...l].reverse().join("");return [2,1-w.length,r.length,w+r];}

function orderRoot([q,L,R,w]){return [q,[...w].flatMap((b,i)=>b==="?"?[]:[[i+L,b]])];}
function orderParents([q,ps]){
 return table.flatMap(h=>{
  if(h.to!==q||ps.some(([i,b])=>i===-h.d&&b!==h.w))return [];
  return [[h.from,[[0,h.read],...ps.filter(x=>x[0]!==-h.d).map(([i,b])=>[i+h.d,b])]]];
 });
}
const f=(l,r)=>{const a=atGate(l,r);a[0]=0;return a;};
const reps=[["zero","100000"],["one","1010000"],["two","1011000"],["large","10111"]];
function cert(p){
 const repr=p=>JSON.stringify(p),seen=new Map([[repr(p),p]]);
 for(const z of seen.values()){
  A(!(z[0]===0&&z[1].every(x=>x[1]==="0")));A(seen.size<30001);
  for(const w of orderParents(z)){const k=repr(w);if(!seen.has(k))seen.set(k,w);}
 }
 return [...seen.values()];
}
function forced(root,seq){
 let cur=orderRoot(root), rows=[];
 for(const [q,b] of seq){
  const pp=orderParents(cur), matches=pp.filter(p=>p[0]===q&&p[1][0][1]===b);
  A(matches.length===1);const next=matches[0];
  const rejected=pp.filter(p=>p!==next).map(p=>cert(p));
  rows.push({p:cur,parents:pp,next,rejected});cur=next;
 }
 return {rows,earliest:cur};
}
function normal([q,ps]){
 const l=Math.min(...ps.map(x=>x[0])),r=Math.max(...ps.map(x=>x[0])),m=new Map(ps);
 return [q,l,r,Array.from({length:1+r-l},(_,j)=>m.get(l+j)??"?").join("")];
}
const all=[]
for(const [id,r] of reps){
 const x=forced(f("011",r),[[5,"1"],[0,"1"],[2,"0"],[1,"1"],[0,"0"]]);
 all.push({id,l:"011",r,x});
 console.error([id,r,x.rows.map(y=>y.rejected.map(z=>z.length)),normal(x.earliest)]);
}
const t=forced(atGate("00111","0000"),[[1,"1"],[0,"0"]]);
all.push({id:"short",l:"00111",r:"0000",x:t});console.error(["short",t.rows.map(y=>y.rejected.map(z=>z.length)),normal(t.earliest)]);
if(process.argv[2]==="json")console.log(JSON.stringify(all));

