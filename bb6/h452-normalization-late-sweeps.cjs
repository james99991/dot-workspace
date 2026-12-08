"use strict";
const A=require("node:assert/strict");const fs=require("node:fs"); 
const {step}=require("./h452-frontier-big.cjs"),{skipCountOnly:skip}=require("./h452-fast-counted.cjs");
const get=path=>{const data=JSON.parse(fs.readFileSync(path,"utf8")), x=data.s??data;const c=L=>L.map(([k,x])=>[k,BigInt(x)]);return {q:x.q,l:c(x.l),r:c(x.r)};};
const check=(x,t,u)=>x?.[0]===t&&(u===null||x[1]===u);
const O=x=>['O',BigInt(x)],Z=x=>['Z',BigInt(x)],W=x=>['W',x];
function contract(s){
  const {q,l,r}=s;
  if(q!==1||!check(l[0],"O",3n)||!check(l[1],"W",null)||!check(l[2],"Z",1n)||!check(l[3],"W",null)||
     !check(l[4],"O",1n)||!check(l[5],"W",null)||!check(l[6],"Z",2n)||!check(l[7],"W",null)||
     r.length<6||r.length%2===1||!check(r[0],"O",1n)||!check(r[1],"Z",1n)||!check(r[2],"O",1n))return null;
  const [a,b,c,d]=[l[1][1],l[3][1],l[5][1],l[7][1]];
  if(a<5n||a%2n!==1n||b<4n||b%2n!==0n||c<3n||c%2n!==1n||d<2n||d%2n!==0n)return null;
  const out=[];let bill=12n;
  for(let i=3;i<r.length;i+=2){
    if(!check(r[i],"W",null)||(i>3&&!check(r[i-1],"O",2n)))return null;
    const w=r[i][1],end=i===r.length-1;
    if(w%2n!==0n||w<(end?2n:bill+2n))return null;
    out.push(O(2),W(end?w+bill:w-bill));
    bill*=4n;
  }
  return {q:1,l:[O(3),W(b-1n),Z(1),W(c+1n),O(1),W(d-1n),...l.slice(8)],r:[O(1),Z(1),O(1),W(a-3n),...out]};
}
A(process.argv.length>=4, "usage: node h452-normalization-late-sweeps.cjs LIMIT PREDONOR.json [PREDONOR.json...]");
for(const path of process.argv.slice(3)){
 let s=get(path);
 const end=Number(process.argv[2]), out=[];
 A(Number.isSafeInteger(end)&&end>33000);
 for(let i=0;i<end;){
  A(s,"machine stopped before requested checkpoint");
  const p=i>=33000&&i+33<=end?contract(s):null;
  if(!p){s=skip(s)??step(s);i++;continue;}
  let j=i,k=0,next=p,t=0n; const r0=BigInt((s.r.length-2)/2);
  const old=s.r.filter(x=>x[0]==="W").map(x=>x[1]), writes=[];
  while(next&&i+33<=end){
    writes.push(s.l[1][1]-3n);
    let h=0n;
    for(let d=0;d<33;d++){
      const a=skip(s);h+=a?.ms??1n;
      A.equal(!!a,d===0||d===19);
      s=a??step(s);A(s);i++;
    }
    A.deepEqual(next,{q:s.q,l:s.l,r:s.r});
    A.equal(h+1n,54n*4n**(r0+BigInt(k)));
    t+=h;k++;next=contract(s);
  }
  if(k>=5){
    const reserve=k=>4n*(4n**BigInt(k)-1n);
    A.equal(t+BigInt(k)+18n*4n**r0,18n*4n**(r0+BigInt(k)));
    const spends=reserve(k);
    const prediction=writes.reverse().map((w,j)=>w-reserve(j)).concat(
      old.map((w,j)=>w+(j===old.length-1?1n:-1n)*spends*4n**BigInt(j)));
    A.deepEqual(s.r.filter(x=>x[0]==="W").map(x=>x[1]),prediction);
    A(prediction.every(w=>w%2n===0n&&w>=2n));
    const sweepEnd=i;
    const q=s.r.filter(x=>x[0]==="W").map(x=>x[1]), r=BigInt(q.length);
    A.equal(s.q,1);
    const [a,b]=[s.l[1][1],s.l[3][1]];
    A.deepEqual(s.l,[O(3),W(a),Z(1),W(b),O(1),W(1n),O(2)]);
    const tail=[W(b-4n),Z(2),W(2n),O(2)];
    const newRight=[a-16n,...q.map((w,j)=>w+(j===q.length-1?1n:-1n)*60n*4n**BigInt(j))];
    let dt=0n;
    for(let d=0;d<108;d++){
      const a=skip(s); A.equal(!!a,[0,19,30,60,68].includes(d));
      dt+=a?.ms??1n;
      s=a??step(s);A(s);i++;
    }
    const turnStart=i;
    A.equal(dt,270n*4n**r+14n);
    A.deepEqual({q:s.q,l:s.l,r:s.r},{q:5,l:[O(1),Z(3),...tail],
      r:[Z(1),O(1),W(newRight[0]),...newRight.slice(1).flatMap(w=>[O(2),W(w)])]});
    for(let d=0;d<7*newRight.length;d++){
      A(!skip(s));s=step(s);A(s);i++;
    }
    const moved=[newRight[0]+1n,...newRight.slice(1)].reverse().flatMap(w=>[W(w),Z(2)]);
    A.deepEqual({q:s.q,l:s.l,r:s.r},{q:0,l:[O(1),Z(1),...moved,...tail],r:[]});
    const turnEnd=i;
    const [u,v,w,x]=[s.l[2][1],s.l[4][1],s.l[6][1],s.l[8][1]];
    const last=v===2n;
    const wanted=last?
      {q:4,l:[O(3),W(w-1n),...s.l.slice(7)],r:[W(2n),O(2),W(u-2n),O(2),W(10n)]}:
      {q:1,l:[O(3),W(v-1n),Z(1),W(w),O(1),W(x-1n),...s.l.slice(9)],
       r:[O(1),Z(1),O(1),W(u-4n),O(2),W(18n)]};
    let dT=0n;
    for(let d=0;d<(last?79:97);d++){
      const a=skip(s);A.equal(!!a,(last?[50,64]:[50,64,83]).includes(d));
      dT+=a?.ms??1n;
      s=a??step(s);A(s);i++;
    }
    A.equal(dT,last?183n:331n);
    A.deepEqual({q:s.q,l:s.l,r:s.r},wanted);
    const bits=last?(u-2n).toString(2).length-1:null;
    if(last){
      A.equal(i,end);
      A.equal(u-2n,2n**BigInt(bits));
      A.equal(BigInt(s.l.filter(x=>x[0]==="W").length+1)*2n,BigInt(bits));
    }
    out.push({start:j,sweepEnd,k,turnStart,turnEnd,restartOrReturn:i,bits});
  }
 }
 console.log(path,out);
}
