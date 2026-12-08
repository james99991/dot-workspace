"use strict";
// Input: endpoint ledger produced by the 2^784 → 2^786 candidate replay. Finite counted evidence.
const fs=require("node:fs"),A=require("node:assert/strict"),path=__dirname;
const {step}=require(path+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(path+"/h452-fast-counted.cjs");
const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8").trim().split("\n").at(-1));
const out=process.argv[3];
const show=x=>console.log(JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v));
let N=BigInt(seed.s.r[2][1]), t0=BigInt(seed.i), w=seed.s.l.filter(([k])=>k==="W").map(x=>BigInt(x[1]));
for(let i=0;i<145;i++){
 t0+=29988n*N+84n*BigInt(w.length)+137250930n;
 const head=N/4n+(1039n*N/8n-775823n)/3n;
 A(w[0]>=head);
 const v=[2303n*4n*N/8n+4824759n,...w.map((x,j)=>j===0?x+2n-head:j===w.length-1?x:x-7n*(N/4n**BigInt(j+1))/2n)];
 N*=4n;w=v;
}
const make=(xs,N)=>({q:4,l:[["O",3n],...xs.flatMap((v,i)=>i===xs.length-1?[["W",v]]:[["W",v],["Z",2n]]),["O",2n]],r:[["W",2n],["O",2n],["W",N],["O",2n],["W",10n]]});
const j=146,D=N/(4n**BigInt(j+1)),target=19n*D/4n+2n,off=target-w[j];
A.equal(N,2n**1076n);A(off>0n);
const tEnd=29988n*N+84n*BigInt(w.length)+137250930n;
show({N,D,h:w.length,off,thin:w[j],strong:target,ratio:[w[j]*64n/D,w[j]*64n%D],t0,tEnd});
const v=make(w,N);
if(out)fs.writeFileSync(out,JSON.stringify({i:t0,s:v},(_,v)=>typeof v==="bigint"?String(v):v)+"\n");
let a=v,b=make(w.map((x,i)=>i===j?x+off:x),N),t=0n,k=0,p=["l",2*j+1],replayed=false,finished=false;
const minimum={};
function mark(a,b){
 if(a.q!==b.q||a.l.length!==b.l.length||a.r.length!==b.r.length)return null;
 let m=null;
 for(const side of ["l","r"])for(let i=0;i<a[side].length;i++){
  const [x,u]=a[side][i],[y,v]=b[side][i];
  if(x!==y)return null;
  if(u!==v){if(m||v-u!==off)return null;m=[side,i];}
 }
 return m;
}
function fmt(s){return [s.q,s.l.slice(0,6),s.r.slice(0,6),s.l.length,s.r.length]}
for(;k<3000000 && (t<tEnd||replayed);k++){
 const x=skip(a),y=b?skip(b):null;
 if(b&&(x?.ms??1n)!==(y?.ms??1n)){
  show({boundary:"first skip split",call:k,macro:[t/N,t%N],duration:[x?.ms??1n,y?.ms??1n],p,mark:a[p[0]][p[1]],frame:fmt(a)});
  b=null; replayed=true;
 }
 if(b&&x&&a.q===1&&p[0]==="r"&&p[1]>=3&&p[1]+1<a.r.length){
  const pos=p[1],tall=a.l[1][1]>=3n;
  const bill=(tall?4n:2n)*4n**BigInt((pos-3)/2)+2n, width=a.r[pos][1];
  const kind=tall?"tall":"short",slack=width-bill;
  if(!minimum[kind]||slack<minimum[kind].slack)minimum[kind]={slack,k,pos,t,mode:a.q};
 }
 const aa=x??step(a),bb=b?(y??step(b)):null;
 if(!aa){show({boundary:"possible stop",call:k,t,frame:fmt(a)});break;}
 if(b){
  p=bb?mark(aa,bb):null;
  if(!p){show({boundary:"shape split",call:k,macro:[t/N,t%N],frame:fmt(a)});b=null;replayed=true;}
 }
 a=aa;b=bb;t+=x?.ms??1n;
 if(a.q===4&&a.r[2]?.[0]==="W"&&a.r[2][1]===4n*N&&a.r.length===5&&a.l.length===v.l.length+2&&a.l[0][0]==="O"){
  A.equal(t,tEnd); A.deepEqual(p,["l",2*(j+1)+1]); A.equal(k+1,369464);
  const head=N/4n+(1039n*N/8n-775823n)/3n;
  const widths=[2303n*4n*N/8n+4824759n,...w.map((x,j)=>j===0?x+2n-head:j===w.length-1?x:x-7n*(N/4n**BigInt(j+1))/2n)];
  A.deepEqual({q:a.q,l:a.l,r:a.r},make(widths,4n*N));
  A.equal(minimum.tall?.slack,w[j]-7n*D/2n-2n);
  A.equal(minimum.short?.slack,w[j]-7n*D/2n-2n+3n*D/16n);
  show({minimum});
  finished=true;
  show({boundary:"end donor",call:k+1,t,clockMatches:t===tEnd,p,frame:fmt(a)});
  if(out)fs.appendFileSync(out,JSON.stringify({i:t0+t,s:{q:a.q,l:a.l,r:a.r}},(_,v)=>typeof v==="bigint"?String(v):v)+"\n");
  break;
 }
}

A(finished,"did not reproduce the ordinary return");
