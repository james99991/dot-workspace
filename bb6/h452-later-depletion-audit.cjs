"use strict";
const A=require("node:assert/strict"), fs=require("node:fs");
// Read the JSONL packet ledgers of the counted model (not proof certificates).
const root=__dirname,{step}=require(root+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(root+"/h452-fast-counted.cjs");
const show=x=>console.log(JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v));
const rows=new Map();
for(const f of process.argv.slice(2))for(const l of fs.readFileSync(f,"utf8").trim().split("\n")){const r=JSON.parse(l);rows.set(r.index,r)}
const make=(xs,N)=>({q:4,l:[["O",3n],...xs.flatMap((v,i)=>i===xs.length-1?[["W",v]]:[["W",v],["Z",2n]]),["O",2n]],r:[["W",2n],["O",2n],["W",N],["O",2n],["W",10n]]});
function diff(a,b,off){
 if(a.q!==b.q||a.l.length!==b.l.length||a.r.length!==b.r.length)return null;
 let found=null;
 for(const p of ["l","r"])for(let i=0;i<a[p].length;i++){
  const [k,v]=a[p][i],[t,w]=b[p][i];
  if(k!==t)return null;
  if(v!==w){if(found||w-v!==off)return null;found=[p,i];}
 }
 return found;
}
const fmt=(x,n)=>[x/n,x%n];
const type=x=>!x?"single":x.ffour?"ff":x.apacket?"ap":x.aodd?"ao":x.along?"al":"B";
let tested=0;
for(const idx of [2,12,21,30,39]){
 const p=rows.get(idx);if(!p)continue;
 tested++;
 const n=BigInt(p.beforeScale), exp=n.toString(2).length-1, xs=p.before.map(BigInt), h=xs.length;
 const failures=xs.flatMap((w,j)=>j>0&&j+1<h&&w<19n*(n/4n**BigInt(j+1))/4n+2n?[j]:[]);
 A.equal(failures.length,1);
 const [j]=failures,D=n/4n**BigInt(j+1),target=19n*D/4n+2n,off=target-xs[j];
 let a=make(xs,n), b=make(xs.map((w,k)=>k===j?target:w),n),position=["l",2*j+1], t=0n,k=0;
 for(;k<2000000;k++){
  const x=skip(a), y=skip(b);
  if((x?.ms??1n)!==(y?.ms??1n)||type(x)!==type(y)){
    const [side,i]=position;
    const bounds=side==="r"&&i>=3&&i%2===1?(a.l[1]?.[1]>=3n?4n:2n)*4n**BigInt((i-3)/2)+2n:null;
    show({idx,exp,h,j,calls:k,cut:fmt(t,n),kind:[type(x),type(y)],durs:[fmt(x?.ms??1n,n),fmt(y?.ms??1n,n)]});
    show({idx,exp,position,width:a[side][i],bounds,near:[a.l.slice(0,7),a.r.slice(0,7)],lengths:[a.l.length,a.r.length]});
    A.equal(j,348);
    A.equal(t,10314n*n+65n*BigInt(h)+50404961n);
    A.equal(k,533*h+3457);
    A.equal(a.r.length,2*h+10);
    A.equal(y?.ms,1152n*n-19n);
    A(side==="r"&&i===2*h-699&&bounds!==null);
    {
     A.equal(D,4n**BigInt(h-348));
     A.equal(bounds,D/16n+2n);
     A.equal(3n*xs[j],17n*D/2n-76250530n);
     A.equal(3n*a.r[i][1],D/16n-76250530n);
     const virtual={...a,r:a.r.map((v,k)=>k===i?[v[0],bounds]:v)};
     A.equal(skip(virtual)?.ms,y?.ms);
     const ex={idx,exp};
     const frameR=widths=>[["O",1n],["Z",1n],["O",1n],
       ...widths.flatMap((w,i)=>i===0?[["W",w]]:[["O",2n],["W",w]])];
     const rail=a.r.filter(([kind])=>kind==="W").map(([,v])=>v);
     const markIndex=(i-3)/2, oldTail=rail.slice(markIndex+1);
     const swept=4n*(rail[markIndex]-2n);
     let index=(i-3)/2,left=a.l,descent=0n, digits=[];
     while(index>0){
      const pow=4n**BigInt(index), debt=rail[index],
        k=Number((debt-2n)/pow), offset=[7n,14n,39n,46n][k];
      A(k>=0&&k<=3); digits.push(k);
      const old=left[1][1],suffix=left.slice(2), [h,...remaining]=rail;
      left=[["O",3n],["W",h-BigInt(k)],...(k<2?
        [[k===0?"O":"Z",k===0?2n:1n],["W",old]]:
        [[k===2?"O":"Z",k===2?2n:1n],["W",1n],["Z",1n],["W",old-2n]]),...suffix];
      descent+=BigInt(k)*(72n*4n**BigInt(remaining.length-1)-19n)+offset;
      let c=4n*BigInt(k);
      for(let z=0;z<remaining.length;z++,c*=4n){
        rail[z]=remaining[z]+(z===remaining.length-1?c:-c);
        A(rail[z]>=2n);
      }
      rail.pop(); index--;
     }
     A.equal(oldTail.length,354);
     A.deepEqual(rail.slice(1),oldTail.map((v,k)=>
       v+(k===oldTail.length-1?1n:-1n)*swept*4n**BigInt(k)));
     A.equal(descent+5n*BigInt(digits.length-13)+457503216n*4n**354n,384n*n+1n);
     A.equal(rail[0],2n); A.equal(digits.at(-1),2);
     A.equal(left[1][1]%2n,0n);
     let counted=a, rem=descent, kc=0;
     while(rem>0n){
      const x=skip(counted,rem);
      counted=x??step(counted); A(counted);
      rem-=x?.ms??1n; A(rem>=0n); kc++;
     }
     A.equal(kc,15*digits.length+106);
     A.deepEqual([counted.q,counted.l,counted.r],[1,left,frameR(rail)]);
     for(let q=0;q<14;q++)counted=step(counted);
     const reentryL=[["O",3n],["W",rail[1]],["O",2n],["W",2n],["O",2n],...left.slice(1)];
     A.deepEqual([counted.q,counted.l,counted.r],[1,reentryL,frameR(rail.slice(2))]);
     if(process.env.H452_REENTRY_OUT_PREFIX)fs.writeFileSync(process.env.H452_REENTRY_OUT_PREFIX+idx+".json",
       JSON.stringify({i:t+descent+14n,s:counted},(_,v)=>typeof v==="bigint"?String(v):v));
     const paidClock=72n*4n**352n-19n;
     counted=skip(counted); A.equal(counted?.ms,paidClock);
     for(let q=0;q<7;q++)counted=step(counted);
     counted=skip(counted); A.equal(counted?.ms,paidClock);
     const tailV=rail.slice(2).map((w,j)=>w+(j===rail.length-3?8n:-8n)*4n**BigInt(j));
     const expectR=[["W",tailV[0]+1n],...tailV.slice(1).flatMap(w=>[["O",2n],["W",w]])];
     const expectL=[["O",2n],["W",rail[1]-2n],["Z",1n],["W",2n],["O",2n],...left.slice(1)];
     A.deepEqual([counted.q,counted.l,counted.r],[1,expectL,expectR]);
     for(let q=0;q<18;q++)counted=step(counted);
     counted=skip(counted); A.equal(counted?.ms,4n*paidClock+57n);
     const thirdV=[rail[1]-2n,tailV[0],...tailV.slice(1)];
     const thirdOut=thirdV.map((w,j)=>w+(j===thirdV.length-1?4n:-4n)*4n**BigInt(j)+(j===0?1n:0n));
     A.deepEqual(counted.r,[["W",thirdOut[0]],...thirdOut.slice(1).flatMap(w=>[["O",2n],["W",w]])]);
     A.deepEqual(counted.l,[["O",2n],["W",left[1][1]+1n],...left.slice(2)]);
     ex.audit={descent:fmt(descent,n),descCalls:kc,digits:digits.length,terminalDigit:digits.at(-1),
       leafWidth:rail[0],reentryTall:true,checkedPaidCores:3};
     show(ex);
    }
    break;
  }
  const u=x??step(a),v=y??step(b);
  A(u&&v,`unexpected stop in event ${idx}, call ${k}`);
  position=diff(u,v,off);
  A(position,`one-mark coupling failed in event ${idx}, call ${k}`);
  a=u;b=v;t+=x?.ms??1n;
 }
 A(k<2000000,`no split found in event ${idx}`);
}
A(tested>0,"no later buried phase input in the given ledgers");
