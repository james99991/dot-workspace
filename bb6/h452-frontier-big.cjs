// BigInt version of the independent counted H452 model. The same
// original macro recurrence is mirrored in h452-frontier.cjs.
// It does not independently prove that every visited state is guarded.
"use strict";
const [A,B,C,E,F]=[0,1,2,4,5];
const S=(q,l,r,k)=>({q,l,r,k});
const tag=x=>x?.[0], n=x=>x?.[1]??0n;
const tail=(t,k,x)=>k ? [[t,k],...x] : x;
function push(t,k,x) {
  if(!k) return x;
  return tag(x[0])===t ? [[t,k+n(x[0])],...x.slice(1)] : [[t,k],...x];
}
function zero(k,x) {
  if(!k || !x.length) return x;
  if(tag(x[0])!=="O" || n(x[0])<2n) return push("Z",k,x);
  return tail("Z",k-1n,push("W",1n,tail("O",n(x[0])-2n,x.slice(1))));
}
function pairs(k,x) {
  if(k>100000n)throw Error("F pair cap: "+k);
  if(!k) return x;
  const r=[];
  for(let i=1n;i<k;i++) r.push(["Z",1n],["O",1n]);
  return r.concat(zero(1n,push("O",1n,x)));
}
const o=(k,x)=>push("O",k,x), w=(k,x)=>push("W",k,x);
function step({q,l,r}) {
  const x = (q===A||q===B) ? r : l;
  const t=tag(x[0]), d=n(x[0]), u=tag(x[1]), e=n(x[1]);
  const xs=x.slice(1), ys=x.slice(2);
  if(q===A) {
    if(!t || t==="Z"&&d===1n) return S(B,o(1n,l),xs,1n);
    if(t==="Z") return S(C,o(1n,l),o(1n,tail("Z",d-2n,xs)),2n);
    if(t==="O") return S(F,l,zero(1n,tail("O",d-1n,xs)),1n);
    const k=d-1n;
    const L=w(k,zero(1n,o(1n,l)));
    return k%2n ? S(A,o(1n,L),xs,8n*(k+1n)) : S(B,L,o(1n,xs),8n*k+4n);
  }
  if(q===B) {
    if(!t) return S(C,l,[["O",1n]],1n);
    if(t!=="O") return S(C,l,o(t==="W"?3n:1n,tail(t,d-1n,xs)),1n);
    const L=zero(d,l), k=3n*(d-1n);
    if(!u||u==="Z"&&e===1n) return S(A,o(1n,L),ys,k+2n);
    if(u==="Z"&&e===2n) return S(B,o(2n,L),ys,k+3n);
    if(u==="Z") return S(C,o(2n,L),o(1n,tail("Z",e-3n,ys)),k+4n);
    if(u==="O") return null;
    if(l.length) return S(F,o(1n,L),zero(1n,o(1n,tail("W",e-1n,ys))),k+3n);
    return e%2n ? S(A,[["O",1n],["W",e]],ys,k+12n+8n*(e-1n))
      : S(B,[["W",e]],o(1n,ys),k+16n+8n*(e-2n));
  }
  if(q===C) {
    if(!t || t!=="O") return S(A,o(t==="W"?3n:1n,tail(t,(d>0n?d-1n:0n),xs)),r,1n);
    if(d===1n) return S(B,xs,o(1n,r),2n);
    if(d===2n) return S(E,xs,zero(1n,o(1n,r)),2n);
    if(d>3n) return S(A,o(1n,zero(1n,tail("O",d-4n,xs))),zero(1n,o(1n,r)),5n);
    const R=zero(1n,zero(1n,o(1n,r)));
    if(!u||u==="Z"&&e===1n) return S(C,ys,o(1n,R),4n);
    if(u==="Z") return S(A,o(1n,tail("Z",e-2n,ys)),o(1n,R),5n);
    if(u==="W") return S(E,ys,w(e,R),3n*e+3n);
    return null;
  }
  if(q===E) {
    if(!t||t==="Z"&&d===1n) return S(C,xs,o(1n,r),1n);
    if(t==="Z") return S(A,o(1n,tail("Z",d-2n,xs)),o(1n,r),2n);
    if(t==="W") return S(E,xs,w(d,r),3n*d);
    if(d>1n) return S(A,o(1n,zero(1n,tail("O",d-2n,xs))),r,3n);
    const R=zero(1n,r);
    if(!u||u==="Z"&&e===1n) return S(C,ys,o(1n,R),2n);
    if(u==="Z") return S(A,o(1n,tail("Z",e-2n,ys)),o(1n,R),3n);
    if(u==="W") return S(E,ys,w(e,R),3n*e+1n);
    return null;
  }
  if(t!=="O") return null;
  if(d%2n===0n) return S(F,xs,pairs(d/2n,r),d);
  if(u==="O") return null;
  return S(B,o(u==="W"?3n:1n,tail(u,(e>0n?e-1n:0n),ys)),o(1n,pairs((d-1n)/2n,r)),d+1n);
}
const start=()=>S(B,[["O",1n]],[],1n);
module.exports={step,start};

