"use strict";
const A=require("node:assert/strict"),fs=require("node:fs");
const pow=i=>4n**BigInt(i);
const cap=w=>(w-1n)/4n;
const offset=[7n,14n,39n,46n];
const correction=[7n,-5n,1n,-11n];
function validate(w){ A(w.length>=2&&w.every(x=>x>0n&&x%2n===1n)); }
function prediction(w){
  validate(w);
  const m=w.length;
  let best=null, ties=0;
  for(let i=0;i<m-1;i++){
    const c=cap(w[i]);
    if(c>=pow(i))continue;
    const score=c*pow(m-2-i);
    if(best&&score===best.score)ties++;
    if(best===null||score<best.score)best={i,c,score};
  }
  if(best===null)return {cut:null,ties};
  const {i,c,score}=best;
  const path=[];
  for(let k=i-1;k>=0;k--)path.push(Number(c/pow(k)%4n));
  const tail=w.slice(i).map((v,j)=>v+(j+i===m-1?1n:-1n)*4n*c*pow(j));
  const time=72n*c*pow(m-i-1)+path.reduce((s,d)=>s+correction[d],0n);
  A(tail[0]===1n||tail[0]===3n);
  return {cut:{depth:i,path,tail,time,score},ties};
}
function sweep(a,ws){
  return ws.map((w,i)=>w+(i===ws.length-1?1n:-1n)*a*pow(i));
}
function pays(a,w){
  return w.length>0&&w.every((v,i)=>v%2n===1n&&(i===w.length-1||v>=a*pow(i)+1n));
}
function descend(ws){
  let w=ws,time=0n,path=[];
  if(pays(4n,w))return null;
  while(w[0]>=5n){
    const R=w.slice(1);
    let d=3;
    while(d>=0&&!pays(4n*BigInt(d),R))d--;
    A(d>=0);
    time+=offset[d]+BigInt(d)*(72n*pow(R.length-1)-19n);
    w=sweep(4n*BigInt(d),R);
    path.push(d);
  }
  return {depth:path.length,path,tail:w,time};
}
function check(w){
  const p=prediction(w);
  if(p.cut===null){ A.equal(descend(w),null); return p; }
  const {score,...a}=p.cut;
  A.deepEqual(a,descend(w));
  return p;
}
if(require.main===module){
  let seed=17327,accepted=0,failed=0,ties=0;
  const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  for(let i=0;i<24000;i++){
    const m=2+rng(30);
    const w=Array.from({length:m},(_,j)=>{
      const h=pow(j);
      const c=i%4===0 ? h+BigInt(rng(64)) : (BigInt(rng(1500))*h)/1000n;
      return 4n*c+1n+2n*BigInt(rng(2));
    });
    const res=check(w);
    if(!res.cut)accepted++; else failed++;
    ties+=res.ties;
  }
  const report={accepted,failed,equalMinimumComparisons:ties,
    tie:check([129n,7n,17n,1n]).cut.path,
    deep:check([129n,7n,9n,1n]).cut.path};
  if(process.argv[2]){
    const f=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
    const nominal=sweep(3336n,f.storedWidths.map(BigInt));
    const {cut}=check(nominal);
    A.equal(cut.depth,817);
    A(cut.path.slice(0,812).every(x=>x===3));
    A.deepEqual(cut.path.slice(812),[0,0,3,2,2]);
    report.nominal={depth:cut.depth,lastDigits:cut.path.slice(-5),storedWidth:String(cut.tail[0])};
  }
  console.log(JSON.stringify(report));
}
module.exports={prediction,descend};
