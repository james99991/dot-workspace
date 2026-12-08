"use strict";
// Propose exact exception endpoints. Lean verifies the two exceptional paths
// independently and closes the intervening ordinary runs by guarded recurrence.
const fs=require("node:fs"),A=require("node:assert/strict"),crypto=require("node:crypto");
const {step}=require("../h452-frontier-big.cjs"),{skipCountOnly:skip}=require("../h452-fast-counted.cjs");
const ser=s=>JSON.stringify(s,(_,v)=>typeof v==="bigint"?String(v):v);
const hash=s=>crypto.createHash("sha256").update(ser(s)).digest("hex");
const L=xs=>xs.map(([k,v])=>[k,BigInt(v)]);
const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8").trim().split("\n").at(-1));
let s={q:seed.s.q,l:L(seed.s.l),r:L(seed.s.r)},t=BigInt(seed.i);
const check=(sha,bits)=>{A.equal(hash(s),sha); A.equal(s.r[2][1],2n**BigInt(bits));};
const emit=()=>console.log(ser({i:t,s}));
const O=n=>["O",n],W=n=>["W",n],Z=n=>["Z",n];
const frame=(w,N)=>({q:4,l:[O(3n),W(w[0]),...w.slice(1).flatMap(v=>[Z(2n),W(v)]),O(2n)],
   r:[W(2n),O(2n),W(N),O(2n),W(10n)]});
function ordinary(count){
 let N=s.r[2][1],w=s.l.filter(([k])=>k==="W").map(([,v])=>v);
 A.deepEqual(s,frame(w,N));
 for(let step=0;step<count;step++){
   A.equal(N,4n**BigInt(w.length+1)); A.equal(w.at(-1),2n);
   const debit=N/4n+(1039n*N/8n-775823n)/3n;
   A(w[0]%2n===1n&&w[0]>=debit);
   for(let j=1;j+1<w.length;j++)A(w[j]%2n===0n&&w[j]>=76n*4n**BigInt(w.length-2-j)+2n);
   t+=29988n*N+84n*BigInt(w.length)+137250930n;
   w=[2303n*N/2n+4824759n,w[0]+2n-debit,...w.slice(1,-1).map((v,i)=>v-56n*4n**BigInt(w.length-3-i)),2n];
   N*=4n;
 }
 s=frame(w,N);
}
function exact(dt,calls,sha,bits){
 const end=t+dt;
 for(let k=0;k<calls;k++){
   A(t<end); const a=skip(s,end-t)??step(s); A(a);
   s={q:a.q,l:a.l,r:a.r};t+=a.ms??1n;
 }
 A.equal(t,end);check(sha,bits);emit();
}
check("40035b656fccba944ebe184d2cefa273fa87cb599021423cbbdf5eda8c4f9b2d",1084);
ordinary(8);
check("7ea3f6f72d9e67a44bdcf4a07b8fbf54d1bb19ca8f33cfdf4eebdd652f61b842",1100);emit();
exact(461841502645201730926448345936924692177738560562517139738455904983306732692803610112763310061789394721999300168097453427565329009765109280948104303906113913946983813417919260662785727036314085190033373041862133984981570297435870365288546356609304523273250109502927667465084579117076329514359124975819169794668117367944136075095005133902n,364166,"09d64de45a7505f663d6d24071ce1de75c03dcde6f6ea9fb9a9d5603d49ee93e",1094);
ordinary(97);check("6f5fc69626543229aedcb87e7827e513416bbee3c4e45a257866580959ce8aaf",1288);emit();
exact(221899899813098585486450220929832644646977568129718868274553826087684914173819548531637711657157446262383202321081548904620889074941103576940182863449719015965434002126809349843485139967646162965163440786977372349876801223797623613454299543944385144953475077115363509839648402170168207563629545761095033089735083991460894194677307227717650811707908786727644524851277941218387974255949575559938n,492594,"e77f2d24bd5209ed120c36b36021ebb3219827e07020b96b68ca01344e10f58f",1278);
ordinary(183);
A.equal(s.r[2][1],2n**1644n);emit();
