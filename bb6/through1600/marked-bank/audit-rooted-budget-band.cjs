"use strict";
// Arithmetic regression on the prepared canonical fixture. Does not
// prove reachability from blank; compare with the separately checked Lean guard.
const A=require("node:assert/strict"), fs=require("node:fs");
const f=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
let [a,b,c,d,p]=["a","b","c","d","p"].map(k=>BigInt(f[k]));
const W=f.W.map(BigInt),R=[2n*p+13n,...f.R.map(BigInt)];
const pp=i=>4n**BigInt(i);
const reserve=k=>4n*pp(k)-4n;
const debit=(k,V)=>V.map((w,i)=>w+(i+1===V.length?1n:-1n)*k*pp(i));
const words=[];
for (const w of W) {
 words.push(2n*a+1n);
 [a,b,c,d]=[b-1n,c,d-1n,w];
}
const deep=words.reverse().map((w,i)=>w-reserve(i)).concat(debit(reserve(W.length),R)).slice(7);
const inspect=(V,k)=>V.every((v,i)=>v%2n===1n&&(i+1===V.length||v>=k*pp(i)+1n));
const mark=1136;
A.equal(deep.length,1286);
A(inspect(deep,4128767n)); A(!inspect(deep,4128768n));
A(deep[mark]<4128768n*pp(mark)+1n);
A(deep.every((v,i)=>i===mark||i+1===deep.length||v>=11993088n*pp(i)+1n));
const after=debit(3604480n,deep);
A(inspect(after,524287n)); A(!inspect(after,524288n));
const digitInput=debit(524272n,after);
A(inspect(digitInput,15n));A(!inspect(digitInput,16n));
const gap=16n*pp(mark)+1n-digitInput[mark];
A(pp(368)<gap&&gap<pp(369));
console.log({prepared:true,rails:deep.length,mark,fullBudget:4128767,postpayBudget:524287,digitEntryBudget:15,
 offMarkFloor:11993088,gapBounds:[368,369]});
