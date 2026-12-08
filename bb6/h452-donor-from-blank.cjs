"use strict";
// Direct finite *counted-model* replay from the blank seed. This
// does not treat the separately saved astronomical checkpoint as
// an axiom. Neither a cap nor a counted-model stop is a verdict.
const A=require("node:assert/strict"),fs=require("node:fs"),{createHash}=require("node:crypto");
const {step,start}=require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
const is=(r,i,k,n)=>r[i]?.[0]===k&&(n===undefined||r[i][1]===n);
const d2=({q,l,r})=>q===4&&r.length===5&&is(r,0,"W",2n)&&is(r,1,"O",2n)&&is(r,2,"W")&&
 is(r,3,"O",2n)&&is(r,4,"W",10n)&&l.length>=5&&l.length%2===1&&is(l,0,"O",3n)&&is(l,1,"W")&&
 l[1][1]>=3n&&l.at(-1)[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)[1]===2n&&
 l.slice(2,-1).every(([k,n],i)=>i%2?k==="W"&&n>=2n&&n%2n===0n:k==="Z"&&n===2n);
const sr=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const texp=Number(process.argv[2]??390),target=2n**BigInt(texp),limit=Number(process.env.H452_CALLS??30000000);
A(Number.isSafeInteger(texp)&&texp>0&&Number.isSafeInteger(limit)&&limit>0);
const checkpoint=process.env.H452_MODEL_RESUME?JSON.parse(fs.readFileSync(process.env.H452_MODEL_RESUME,"utf8")):null;
const b=side=>side.map(([t,v])=>[t,BigInt(v)]);
let s=checkpoint?{q:checkpoint.s.q,l:b(checkpoint.s.l),r:b(checkpoint.s.r)}:start();
let i=checkpoint?BigInt(checkpoint.i):0n,k=checkpoint?BigInt(checkpoint.k):1n;
let count=0;
for(;count<limit;count++){
 if(process.env.H452_DONOR_LEDGER&&d2(s))
  fs.appendFileSync(process.env.H452_DONOR_LEDGER,sr({i,k,s,calls:count})+"\n");
 if(s.r[2]?.[1]===target&&d2(s)){
  const out={event:"counted-donor",fromBlank:checkpoint===null,i,k,s,calls:count};
  if(texp===390){
   A.equal(i,25207197052106189709180242229826276070116932719844646713139913015605775028984711505388608662906128765040854412765495920654n);
   A.equal(s.l.filter(([k])=>k==="W").length,194);
   A.equal(createHash("sha256").update(sr([i,k,s.q,s.l,s.r])).digest("hex"),
     "8318239f82e37f077bfaa49cbc1b057ef785cb932312da384eb4aaa8621dfb71");
  }
  if(texp===648){
   A.equal(i,11675176041920374631817510750868508693409974312564890896913819752683815570282992423811354742253681795119950982783398322042276938853086432827016602253297472774596336324127674394196601727974197504684584n);
   A.equal(s.l.filter(([k])=>k==="W").length,323);
   A.equal(createHash("sha256").update(sr([i,k,s.q,s.l,s.r])).digest("hex"),
     "e9308a98b64443d6219328939b3bb44306d3d9cf80b9eba66d9f52cce2b97f84");
  }
  console.log(sr(out));
  process.exit(0);
 }
 const g=skip(s),n=g??step(s);
 if(!n){console.log(sr({event:"model-stop",i,k,s,calls:count}));process.exit(2);}
 i+=g?g.ms:1n;k+=n.k;s=n;
}
console.log(sr({event:"call-cap",i,k,s,calls:count}));process.exit(3);
