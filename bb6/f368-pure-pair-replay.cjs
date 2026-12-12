"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const P="101",pair="01",K="011101";
let cases=0,moves=0;
for(let m=0;m<80;m++)for(const L of ["","1","01","001","0101","001001","101010001"]){
 const z=tape("0","011"+L,P+pair.repeat(1+3*m)),n=21+14*m;
 for(let i=0;i<n;i++)A(transition(z));
 A.equal(z.q,3);A.deepEqual(sides(z),{x:"1",L,R:P+K.repeat(m+1)});
 A(!transition(z));cases++;moves+=n;
}
console.log(JSON.stringify({cases,moves}));
