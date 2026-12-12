"use strict";
const A=require("node:assert/strict");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {accept,encode}=require("./f368-outer-preimage.cjs");
const frame=require("./f368-framed-connector-guard.json"),
 prior=require("./f368-extended-fatal-guard.json"),
 higher=require("./f368-separator-j6-candidate.json"),allowed=graph().allow;
const P="101",K="011101",I="01",stem="1000100010001";
let framedMoves=0,framedChecks=0;
function move(c,k){for(let i=0;i<k;i++)A(transition(c));}
for(let n=0;n<40;n++)for(const L of ["","01","1","11","1000101","00001001"]){
 const c=tape("0",stem+L,P+I.repeat(n)+K),clock=14*n+88;
 move(c,clock);A.equal(c.q,0);
 A.deepEqual(sides(c),{x:"0",L:"1"+L,R:P+K+I.repeat(2)+P+I.repeat(n+3)});
 framedChecks++;framedMoves+=clock;
}
const oldRight=P+K+I.repeat(2)+P+I.repeat(7),w=encode("0","101",oldRight);
A(accept(allowed,w));A(!accept(prior,w));A(!accept(frame,w));A(!accept(higher,w));
const literal=tape("0","101",oldRight);
move(literal,209);A(literal.q===3&&sides(literal).x==="1"&&!transition(literal));
console.log(JSON.stringify({framedChecks,framedMoves,survivor:{j:7,left:"101",moves:209},
 blankTapeVerdict:false}));
