"use strict";
const A=require("node:assert/strict");
const code="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA";
const tab=code.replaceAll("_","").match(/.{3}/g);
const P="1110110", W="1011001";
function cfg(q,L,R){
 const ones=new Set();
 [...L].forEach((b,i)=>{if(b==="1")ones.add(-i);});
 [...R].forEach((b,i)=>{if(b==="1")ones.add(i+1);});
 return {q,head:0,ones};
}
function run(z,n){
 for(let k=0;k<n;k++){
   const a=tab[2*z.q+Number(z.ones.has(z.head))];
   A.notEqual(a,"---");
   if(a[0]==="1")z.ones.add(z.head);else z.ones.delete(z.head);
   z.head+=a[1]==="R"?1:-1; z.q=a.charCodeAt(2)-65;
 }
 return z;
}
function exact(z,expected){
 A.equal(z.q,expected.q);
 A.deepEqual(new Set([...z.ones].map(x=>x-z.head)),expected.ones);
}

const tails=["","1","101001","0".repeat(12)+"1","1011100101","1".repeat(25),"0001000101","0010010"];
const setups=[
 ["11101110","",8,"10011001",false],
 ["1101110","",7,"1001101",false],
 ["110110","1",6,"1011011",false],
 ["00","00011",6,"1011011",true],
 ["00","00110",6,"1011110",true]
];
let cases=0,moves=0;
for(const G of ["110010","1100111","1110010","11100111"])
for(const [preL,preR,n,afterR,short] of setups)
for(const L of tails)for(const R of tails){
 const z=run(cfg(2,preL+G+L,preR+R),n);
 exact(z,cfg(2,G+L,afterR+R));
 cases++;moves+=n;
}
console.log(JSON.stringify({cases,moves}));
