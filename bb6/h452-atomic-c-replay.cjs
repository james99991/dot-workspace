const Q=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function tape(q,L,R){const ones=new Set();[...L].forEach((b,i)=>{if(b==="1")ones.add(-i);});[...R].forEach((b,i)=>{if(b==="1")ones.add(i+1);});return {q,h:0,ones};}
function go(z,n){for(let i=0;i<n;i++){const x=+z.ones.has(z.h),a=table[z.q*2+x];Q(a!=="---");
 if(a[0]==="1")z.ones.add(z.h);else z.ones.delete(z.h);
 z.h+=a[1]==="R"?1:-1;z.q=a.charCodeAt(2)-65;}}
function check(z,q,L,R){const b=tape(q,L,R);Q.equal(z.q,b.q);Q.equal(z.ones.size,b.ones.size);for(const x of b.ones)Q(z.ones.has(x+z.h));}
const a="1110",b="110",u="1001",v="101";
const tails=["","1","101001","0".repeat(12)+"1","1011100101","1".repeat(25),"0001000101","0010010"];
let cases=0,moves=0;
for(const R of tails)for(const L of tails){
 const z=tape(2,"00"+L,"00"+R);go(z,3);check(z,2,b+L,"1"+R);cases++;moves+=3;
 for(const [w,o] of [[a,u],[b,v]]){const z=tape(2,w+L,R);go(z,w.length);check(z,2,L,o+R);cases++;moves+=w.length;}
}
let runs=0,steps=0;
function audit(U,d,x=""){
 for(const m of [1,3,7,9])for(const stem of ["1100","11100"])for(const R of tails){
  const G=stem+"1".repeat(m)+"0"+tails[(m+R.length)%tails.length];
  const z=tape(2,"00"+U+G,"00"+R);
  go(z,6+U.length);check(z,2,G,x+"1011"+R);
  const c=stem==="1100"?m+6:m+7;
  go(z,c);Q.equal(z.q,5);Q(!z.ones.has(z.h));runs++;steps+=6+U.length+c;
 }
 if(d){audit(U+a,d-1,u+x);audit(U+b,d-1,v+x);}
}
audit("",6);
console.log(JSON.stringify({localCases:cases,localMoves:moves,familyCases:runs,familyMoves:steps}));

