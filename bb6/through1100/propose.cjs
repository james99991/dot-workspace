"use strict";
// Proposal only: Lean independently checks each exact transition and links the results to blank.
const fs=require("node:fs"),A=require("node:assert/strict"),crypto=require("node:crypto");
const {step}=require("../h452-frontier-big.cjs"),{skipCountOnly:skip}=require("../h452-fast-counted.cjs");
const ser=s=>JSON.stringify(s,(_,v)=>typeof v==="bigint"?String(v):v);
const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8").trim().split("\n").at(-1));
const L=xs=>xs.map(([k,v])=>[k,BigInt(v)]);
let s={q:seed.s.q,l:L(seed.s.l),r:L(seed.s.r)},t=BigInt(seed.i);
const check=(x,sha)=>A.equal(crypto.createHash("sha256").update(ser(x)).digest("hex"),sha);
check(s,"341b021d5e6bd8eff892b6de1bde7979fa5f9444b13af73e4e67ac3dc44ac72f");
A.equal(s.r[2][1],2n**1080n);
console.log(ser({i:t,s}));
const targets=[
  [3257115473625537015713350252833333359695773988434083910005090313363084257529930577634147608345503213991414416091227629513245237340512328526205153054359071932296628455949024031786526183761039712351471878622616222911062457804600301875515288937825185758651159355594968322144856969766401302889569904201435700889466628059380174950438920n,720426,1090n,"9cb83ee5f5507f614d74b75bf16cd53291b40d8b376cf7b47d3733681a74ec21"],
  [50025598680502784320003420365829577623050900900312779119735563428353274617081298069565318411028784353816901435557715518155955832384522407872342041906787514329917201698837710734777762524206120825879347633432552736961461871042744104965690326657522893937979899087302634373879324055265725979033983689236830192121710662572440195410237298n,249345,1084n,"40035b656fccba944ebe184d2cefa273fa87cb599021423cbbdf5eda8c4f9b2d"],
];
for(const [dt,calls,e,sha] of targets) {
  const end=t+dt;
  for(let k=0;k<calls;k++){
    A(t<end);
    const a=skip(s,end-t)??step(s); A(a);
    s={q:a.q,l:a.l,r:a.r}; t+=a.ms??1n;
  }
  A.equal(t,end); A.equal(s.q,4); A.equal(s.r[2][1],2n**e); check(s,sha);
  console.log(ser({i:t,s}));
}
