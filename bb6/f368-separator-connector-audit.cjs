"use strict";
const A=require("node:assert/strict");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const P="101",K="011101",I="01",seam="10101";
const branches=[
 {near:"10101101011",mid:"10101110101011",result:P+K,a:19,b:27},
 {near:"10101011011",mid:"10101110101011101011",result:P+K+K,a:43,b:43}
];
function move(c,k){for(let i=0;i<k;i++)A(transition(c));}
let frames=0,clocks=0,preparedStops=0,haltClocks=0;
for(const t of branches)for(let k=0;k<256;k++){
 const R="01"+k.toString(2).padStart(8,"0").replace(/0+$/,"");
 const c=tape("0","",t.near+R);move(c,t.a);
 A.equal(c.q,0);A.deepEqual(sides(c),{x:"0",L:"",R:t.mid+R});
 move(c,t.b);A.equal(c.q,0);A.deepEqual(sides(c),{x:"0",L:seam,R:t.result+R});
 frames++;clocks+=t.a+t.b;
}
for(let n=1;n<9;n++)for(let m=0;m<7;m++)for(let t=0;t<6;t++)for(const type of ["triple","double"]){
 const j=type==="triple"?3*t:6*t+1;
 const info=branches[n===1?0:1];
 const inherited=K.repeat(Math.max(n-2,0))+I.repeat(3*m+2)+P+I.repeat(j);
 const c=tape("0","",info.near+inherited);
 const k=info.a+info.b;
 move(c,k);A.equal(c.q,0);
 A.deepEqual(sides(c),{x:"0",L:seam,R:P+K.repeat(n)+I.repeat(3*m+2)+P+I.repeat(j)});
 const rest=30*n+30*m+(type==="triple"?39+14*t:95+84*t);
 move(c,rest);A.equal(c.q,3);A.equal(sides(c).x,"1");A.equal(sides(c).L,"0101");
 A(!transition(c));preparedStops++;haltClocks+=k+rest;
}
console.log(JSON.stringify({arbitraryFiniteTailFrames:frames,frameClocks:clocks,
 preparedStops,preparedDefinedTransitions:haltClocks,blankTapeVerdict:false}));
