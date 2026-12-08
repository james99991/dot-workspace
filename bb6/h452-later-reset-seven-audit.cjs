"use strict";
const A=require("node:assert/strict"), fs=require("node:fs");
const [root,...files]=process.argv.slice(2);
const {resolve}=require("node:path");
const { step }= require(resolve(root)+"/h452-frontier-big.cjs");
const { skipCountOnly }= require(resolve(root)+"/h452-fast-counted.cjs");
const four=i=>4n**BigInt(i);
const ser=data=>JSON.stringify(data,(_,v)=>typeof v==="bigint"?String(v):v);
const rows=new Map();
for(const f of files)for(const l of fs.readFileSync(f,"utf8").trim().split("\n")){
  const p=JSON.parse(l);
  if(p.before?.length>=364 &&
     3n*BigInt(p.before[348])+76250530n===136n*four(p.before.length-350))rows.set(p.index,p);
}
A(rows.size>0);
for(const [index,p] of rows){
  const w=p.before.map(BigInt), h=w.length, j=h-364, N=BigInt(p.beforeScale), Q=N/1024n, P=N/1048576n, e=four(j+14);
  A(N===four(h+1));
  A(3n*w[348]+76250530n===136n*e);
  A((w[0]+1n-1216n*Q)%2n===0n);
  const x=(w[0]+1n-1216n*Q)/2n; A(x>=0n);
  const V=w.slice(1,-1).map((w,i)=>{
    const D=four(h-3-i), d=w-44n*D-2n;
    A(d%2n===0n && d>=0n,ser({index,i,d}));
    return d/2n;
  });
  const G=V.at(-2); A(G>=28n);
  const ordered=V.slice(1,-2).reverse();
  ordered.forEach((v,i)=>A(v>=4n*four(i),ser({index,i,v})));
  const predicted=[67108864n*P+2783241n,251658240n*P-881249n,29360128n*P-34801n,9437184n*P-317n,262144n*P-25n,
    2n*(256n*Q+x+1n)+1n,...V.map(v=>2n*v+1n)];
  const shadow=predicted.slice(1,-2).reverse().map(w=>w-2n);
  A(shadow.length===j+365);
  A(shadow[j+12]===w[348]-44n*e-3n);
  const extra=[];
  shadow.forEach((v,i)=>{
    if(i===j+12)return;
    const floor=(i<j+12?64n:32n)*four(i)-1n;
    A(v>=floor&&v%2n===1n,ser({index,i,v,floor}));
    if(v<64n*four(i)-1n)extra.push({i,deficit:64n*four(i)-1n-v});
  });
  A(predicted[0]-2n>=32n*four(shadow.length)-1n);
  A.deepEqual(extra,[{i:shadow.length-4,deficit:26n}]);
  A(predicted.at(-2)>=17n&&predicted.at(-1)>=5n);
  let s={q:4,l:[["O",3n],...w.flatMap((v,i)=>i===h-1?[["W",v]]:[["W",v],["Z",2n]]),["O",2n]],r:[["W",2n],["O",2n],["W",N],["O",2n],["W",10n]]};
  const time=9162n*N+66n*BigInt(h)+50404922n;
  let t=0n,k=0;
  while(t<time){
    const c=skipCountOnly(s,time-t); const d=c?.ms??1n;
    s=c??step(s); A(s); t+=d; k++;
  }
  A(t===time&&s.q===1&&s.r.length===1&&s.r[0][0]==="O"&&s.r[0][1]===1n,ser({index,t,k,q:s.q,r:s.r}));
  A.deepEqual(s.l.filter(([a])=>a==="W").map(([,w])=>w-1n),[...predicted,1n]);
  console.log(ser({index,h,k,scaleExponent:N.toString(2).length-1,checked:"D2 input, local budgets, exact reset-seven tape and time, one-mark seal remainder"}));
}
