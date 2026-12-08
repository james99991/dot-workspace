"use strict";
// Proposal only: Lean independently checks each exact transition and links the results to blank.
const fs=require("node:fs"),A=require("node:assert/strict"),crypto=require("node:crypto");
const {step}=require("../h452-frontier-big.cjs"),{skipCountOnly:skip}=require("../h452-fast-counted.cjs");
const ser=s=>JSON.stringify(s,(_,v)=>typeof v==="bigint"?String(v):v);
const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8").trim().split("\n").at(-1));
const L=xs=>xs.map(([k,v])=>[k,BigInt(v)]);
let s={q:seed.s.q,l:L(seed.s.l),r:L(seed.s.r)},t=BigInt(seed.i);
const check=(x,sha)=>A.equal(crypto.createHash("sha256").update(ser(x)).digest("hex"),sha);
check(s,"d988bf4495be23ad7838c6835ad4bbe45e9e37de634dbad864687754dcf3d691");
A.equal(s.r[2][1],2n**1078n);
console.log(ser({i:t,s}));
const targets=[
  [349751093715028983806445921097419180837153757708169957544879484477830606101014758873783806330108039709899744099306794016310568784820798586709454385655792142986732726116510518041022974635750460783077796282352617518131924682789819962772458338735413049579925601297907585128244516222204710470568562011473530969695572625965686204184n,79250,"11c3d485ab8111c1eba1e36c654ac312ce2613e2d1e228752292f0df28f6009b"],
  [1807047317527635318291084113210664385638120571335852225907800764726776885610731652051708675332652844732978493120526584045749025986943691289617992709694677397160463116640619084690977974838128682003327945438970094329032584574903215229305808420798684545017804597343303776639544107588555545461914824685990633239109897556687866315018n,114966,"341b021d5e6bd8eff892b6de1bde7979fa5f9444b13af73e4e67ac3dc44ac72f"],
];
for(const [dt,calls,sha] of targets) {
  const end=t+dt;
  for(let k=0;k<calls;k++){
    A(t<end);
    const a=skip(s,end-t)??step(s); A(a);
    s={q:a.q,l:a.l,r:a.r}; t+=a.ms??1n;
  }
  A.equal(t,end); A.equal(s.q,4); A.equal(s.r[2][1],2n**1080n); check(s,sha);
  console.log(ser({i:t,s}));
}
