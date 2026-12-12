"use strict";
const A=require("node:assert/strict");
const helper=require("node:fs").existsSync(__dirname+"/f368-regular-quotient.cjs")?".":"../f368-stack";
// Minimize by predecessor splitting. Only reachable quotient states
// are returned and state 0 remains the public start.
function minimize({t,a}){
 const n=t.length;
 A(n>0&&a.length===n);
 const members=[[],[]],group=new Int32Array(n),pos=new Int32Array(n);
 const joints=Array.from({length:3},()=>new Int32Array(n).fill(-1));
 const tail=Array.from({length:3},()=>new Int32Array(n).fill(-1));
 for(let q=0;q<n;q++){
  const g=+!!a[q];group[q]=g;pos[q]=members[g].length;members[g].push(q);
  for(let b=0;b<3;b++){const j=t[q][b];tail[b][q]=joints[b][j];joints[b][j]=q;}
 }
 const pending=[0,0],queue=[],hit=new Int32Array(n+2);
 function mark(g,b){
  const k=1<<b;if(pending[g]&k)return;
  pending[g]|=k;queue.push(3*g+b);
 }
 const small=members[0].length<=members[1].length?0:1;
 if(members[small].length)for(let b=0;b<3;b++)mark(small,b);
 for(let i=0;i<queue.length;i++){
  const b=queue[i]%3,g=(queue[i]-b)/3;
  pending[g]&=~(1<<b);
  const pred=[];
  for(const z of members[g]){
   for(let p=joints[b][z];p!==-1;p=tail[b][p])pred.push(p);
  }
  const touched=[];
  for(const q of pred){
   const t=group[q],u=members[t];
   if(hit[t]===0)touched.push(t);
   const p=pos[q],j=u.length-1-hit[t]++;
   const v=u[j];u[p]=v;u[j]=q;pos[v]=p;pos[q]=j;
  }
  for(const v of touched){
   const k=hit[v],u=members[v];hit[v]=0;
   if(k===u.length)continue;
   const o=members.length,part=u.splice(u.length-k);
   members.push(part);pending.push(0);
   for(let j=0;j<part.length;j++){const q=part[j];group[q]=o;pos[q]=j;}
   const less=u.length<=part.length?v:o;
   for(let b=0;b<3;b++){
    if(pending[v]&(1<<b))mark(o,b);else mark(less,b);
   }
  }
 }
 const ids=new Map(),reachable=[],ot=[],oa=[];
 function id(q){
  if(!ids.has(q)){ids.set(q,reachable.length);reachable.push(q);}
  return ids.get(q);
 }
 id(group[0]);
 for(let i=0;i<reachable.length;i++){
  const part=members[reachable[i]],q=part[0];
  const row=t[q].map(j=>group[j]);
  for(const p of part){
   A.equal(!!a[q],!!a[p]);
   for(let b=0;b<3;b++)A.equal(row[b],group[t[p][b]]);
  }
  oa.push(!!a[q]);ot.push(row.map(id));
 }
 return {t:ot,a:oa};
}
if(require.main===module){
 const old=require(helper+"/f368-outer-preimage.cjs");
 const {complement}=require(helper+"/f368-regular-quotient.cjs");
 let seed=0x9e3779b9;
 function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
 for(let n=1;n<257;n++){
  const d={t:Array.from({length:n},()=>Array.from({length:3},()=>rand()%n)),a:Array.from({length:n},()=>rand()%4===0)};
  const x=minimize(d),y=old.minimize(d);
  A.equal(old.commonWord(x,complement(y)),null);
  A.equal(old.commonWord(y,complement(x)),null);
 }
 console.log(JSON.stringify({deterministicMinimizerEquivalenceChecks:256}));
}
module.exports={minimize};
