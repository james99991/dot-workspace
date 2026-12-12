const Q=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const P="1110110",S="1010100",B="10100001",A="010110";
function tape(q,L,R){const ones=new Set();[...L].forEach((b,i)=>{if(b==="1")ones.add(-i);});[...R].forEach((b,i)=>{if(b==="1")ones.add(i+1);});return {q,h:0,ones};}
function go(z,n){const path=[];let lo=0,hi=0;for(let i=0;i<n;i++){const x=+z.ones.has(z.h),a=table[z.q*2+x];Q(a!=="---");
 lo=Math.min(lo,z.h);hi=Math.max(hi,z.h);path.push("ABCDEF"[z.q]+x);
 if(a[0]==="1")z.ones.add(z.h);else z.ones.delete(z.h);
 z.h+=a[1]==="R"?1:-1;z.q=a.charCodeAt(2)-65;}return [path.join(" "),z.h,lo,hi];}
function check(z,q,L,R){const b=tape(q,L,R);Q.equal(z.q,b.q);Q.equal(z.ones.size,b.ones.size);for(const x of b.ones)Q(z.ones.has(x+z.h));}
const samples=["","1","101001","0".repeat(12)+"1","1011100101","1".repeat(25),"0001000101","0010010"];
let count=0,x1,x2;
for(const L of samples)for(const R of samples)for(let k=0;k<12;k++){
 const R0=S.repeat(k)+B+R;
 const za=tape(0,A+L,S+R0);
 x1=go(za,11);check(za,0,A+P+L,R0);
 const zc=tape(2,"10110"+P+L,"0111"+R0.slice(3));
 x2=go(zc,11);check(zc,0,A+P+L,R0);count+=2;
}
console.log(JSON.stringify({count,moves:11*count,x1,x2}));

