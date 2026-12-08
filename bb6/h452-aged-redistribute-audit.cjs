"use strict";
const A=require("node:assert/strict"),fs=require("node:fs"),root=__dirname;
const {step}=require(root+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(root+"/h452-fast-counted.cjs");
const src=JSON.parse(fs.readFileSync(process.argv[2],"utf8")), L=a=>a.map(([k,v])=>[k,BigInt(v)]);
let s={q:src.s.q,l:L(src.s.l),r:L(src.s.r)},k=0;
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x], r=s.r.filter(x=>x[0]==="W").map(x=>x[1]),a=s.l[1][1];
A.equal(s.q,1);A.deepEqual(s.l,[O(2n),W(a),Z(1n),W(1n),Z(1n),O(1n)]);
const expected=7*r.length+89;
for(;k<expected;k++){A(!skip(s));s=step(s);A(s);}
r[0]--;r.reverse();r.push(a);
A(r[0]>=4n&&r[1]>=4n&&r[2]>=2n);
const left=[O(3n),W(r[0]),O(1n),W(r[1]-1n),Z(2n),...r.slice(2).flatMap(w=>[W(w),Z(2n)]),W(2n),O(2n)];
A.deepEqual([s.q,s.l,s.r],[1,left,[O(1n),Z(1n),O(1n),W(2n)]]);
A(skip(s));
if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify({s,k},(_,v)=>typeof v==="bigint"?String(v):v));
console.log(JSON.stringify({macro:k,rightWords:r.length-1,checked:"reverse packet and 7n+89 restart"}));
