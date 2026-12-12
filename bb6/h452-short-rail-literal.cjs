const Q=require("node:assert/strict");const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function tape(q,L,R){const ones=new Set();[...L].forEach((b,i)=>{if(b==="1")ones.add(-i);});[...R].forEach((b,i)=>{if(b==="1")ones.add(i+1);});return {q,h:0,ones};}
function go(z,n){for(let i=0;i<n;i++){const a=tab[z.q*2+ +z.ones.has(z.h)];Q(a!=="---");
 if(a[0]==="1")z.ones.add(z.h);else z.ones.delete(z.h);
 z.h+=a[1]==="R"?1:-1;z.q=a.charCodeAt(2)-65;}return z;}
function check(z,q,L,R){const b=tape(q,L,R);Q.equal(z.q,b.q);Q.equal(z.ones.size,b.ones.size);for(const x of b.ones)Q(z.ones.has(x+z.h));}
const samples=["","1","101001","0".repeat(12)+"1","1011100101","1".repeat(25),"0001000101","0010010"];
let stats={tile:0,short:0,ticks:0};
for(const L of samples)for(const R of samples)for(let k=0;k<12;k++){
  const z=tape(0,"010"+L,"10"+"1".repeat(k+1)+"0000"+R);
  go(z,5);check(z,0,"0110"+L,"10"+"1".repeat(k)+"0000"+R);
  stats.tile++;stats.ticks+=5;
  const w=tape(0,"010"+L,"10"+"1".repeat(k+1)+"0000"+R),n=5*(k+1)+2;
  go(w,n);check(w,2,"00"+"1".repeat(k+3)+"0"+L,"0000"+R);
  stats.short++;stats.ticks+=n;
}
console.log(JSON.stringify(stats));

