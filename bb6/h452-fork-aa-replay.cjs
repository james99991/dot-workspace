const Q=require("node:assert/strict");
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function tape(q,L,R){const ones=new Set();[...L].forEach((b,i)=>{if(b==="1")ones.add(-i);});[...R].forEach((b,i)=>{if(b==="1")ones.add(i+1);});return {q,h:0,ones};}
function go(z,n){const p=[];let lo=0,hi=0;for(let i=0;i<n;i++){lo=Math.min(lo,z.h);hi=Math.max(hi,z.h);
 const x=+z.ones.has(z.h),a=tab[z.q*2+x];Q(a!=="---");p.push("ABCDEF"[z.q]+x);
 if(a[0]==="1")z.ones.add(z.h);else z.ones.delete(z.h);
 z.h+=a[1]==="R"?1:-1;z.q=a.charCodeAt(2)-65;}return {p,head:z.h,lo,hi};}
function chk(z,q,L,R){const b=tape(q,L,R);Q.equal(z.q,b.q);Q.equal(z.ones.size,b.ones.size);for(const x of b.ones)Q(z.ones.has(x+z.h));}
const ts=["","1","101001","0".repeat(12)+"1","1011100101","1".repeat(25),"0001000101","0010010"];
let cases=0,moves=0,a0,rail;
for(const L of ts)for(const R of ts){
 const z=tape(2,"00110"+L,"10101010"+R);
 a0=go(z,8);chk(z,2,"001101110"+L,"1010"+R);cases++;moves+=8;
 const f=tape(0,"1111"+L,R);
 rail=go(f,2);chk(f,0,"11"+L,"10"+R);cases++;moves+=2;
}
let mixed=0;
for(let n=1;n<11;n++)for(const L of ts)for(const R of ts){
 const X="00110"+L,S="10100100"+R;
 const z=tape(2,X,"1010".repeat(n)+S),len=8*n;
 go(z,len);chk(z,2,"00110"+"1110".repeat(n)+L,S);mixed++;moves+=len;
}
console.log(JSON.stringify({cases,mixed,moves,a0,rail}));
