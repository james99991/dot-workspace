"use strict";
// Exploratory counted continuation only. It never asserts blank-tape reachability.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const rows=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
const bridges=Number(process.argv[4]??3), append=process.argv[5];
if(append)fs.copyFileSync(process.argv[3],append,fs.constants.COPYFILE_EXCL);
A(Number.isSafeInteger(bridges)&&bridges>=1);
const [seed]=rows.slice(-1),decode=a=>a.map(([k,v])=>[k,BigInt(v)]);
let s={q:seed.s.q,l:decode(seed.s.l),r:decode(seed.s.r)},t=BigInt(seed.i);
const widths=s=>s.l.filter(([k])=>k==="W").map(([,v])=>v);
function donor({q,l,r}){
  return q===4&&r.length===5&&r[0][0]==="W"&&r[0][1]===2n&&r[1][0]==="O"&&r[1][1]===2n&&
    r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&r[4][0]==="W"&&r[4][1]===10n&&
    l.length>=5&&l.length%2===1&&l[0][0]==="O"&&l[0][1]===3n&&l[1][0]==="W"&&l[1][1]>=3n&&
    l.at(-1)[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)[1]===2n&&
    l.slice(2,-1).every(([k,v],i)=>i%2===0?k==="Z"&&v===2n:k==="W"&&v%2n===0n&&v>=2n);
}
function budget(s,w){
  const N=s.r[2][1],d=N/4n+(1039n*N/8n-775823n)/3n;
  A.equal(N,4n**BigInt(w.length+1));A.equal(w.at(-1),2n);
  if(w[0]<d)return "head";
  for(let i=1;i+1<w.length;i++)if(w[i]<56n*4n**BigInt(w.length-2-i)+2n)return "depth "+(w.length-1-i);
  return "paid";
}
A(donor(s));
for(let j=0;j<bridges;j++){
  const before=s,when=t;
  let found=false,calls=0;
  for(;calls<6000000;calls++){
    const h=skip(s),y=h??step(s);A(y,"prepared trace stopped");
    s={q:y.q,l:y.l,r:y.r};t+=h?h.ms:1n;
    if(donor(s)){found=true;break;}
  }
  A(found,"no prepared donor inside call budget");
  const x=widths(before),y=widths(s),scale=s.r[2][1].toString(2).length-1;
  let uniformDepths=null;
  if(x.length===y.length&&before.r[2][1]===s.r[2][1]){
    uniformDepths=0;
    for(let d=1,p=4n;d<x.length-2;d++,p*=4n){
      if(x.at(-1-d)-y.at(-1-d)!==4n*p)break;
      uniformDepths++;
    }
  }
  if(append)fs.appendFileSync(append, JSON.stringify({i:t,s},(_,v)=>typeof v==="bigint"?String(v):v)+"\n");
  const paid=budget(s,y);
  console.log(JSON.stringify({bridge:j+1,scale,words:y.length,calls:calls+1,uniformDepths,guard:paid,macro:String(t-when)}));
  if(paid==="paid"){
    let w=y,N=s.r[2][1],runs=0,stopped=null;
    for(;runs<10000;runs++){
      const debit=N/4n+(1039n*N/8n-775823n)/3n;
      const bad=w.findIndex((v,i)=>i>0&&i<w.length-1&&(v%2n!==0n||v<56n*4n**BigInt(w.length-2-i)+2n));
      if(w[0]<debit||w[0]%2n===0n){stopped="head";break;}
      if(bad!==-1){stopped="depth "+(w.length-1-bad);break;}
      w=[2303n*N/2n+4824759n,w[0]+2n-debit,
        ...w.slice(1,-1).map((v,i)=>v-56n*4n**BigInt(w.length-3-i)),2n];
      N*=4n;
    }
    console.log(JSON.stringify({ordinaryReturns:runs,stopped,scale:N.toString(2).length-1,words:w.length}));
    break;
  }
}
