const A=require("node:assert/strict");

const {transition}=require("./f368-replay.cjs"),{tape,sides}=require("./f368-two-sweep.cjs");
const P="101",A1="01",K="011101",B=A1.repeat(3),J="000101";
const ts=["","1","101","11010111","0".repeat(12)+"1","1010010"+"1".repeat(12),"1".repeat(25),"111001010100101111111"];
function go(x,L,R,n,y,l,r){
 const z=tape(x,L,R), range=[0,0];
 for(let i=0;i<n;i++){range[0]=Math.min(z.head,range[0]);range[1]=Math.max(z.head,range[1]); A(transition(z));}
 A.equal(z.q,0);A.deepEqual(sides(z),{L:l.replace(/0+$/,""),R:r.replace(/0+$/,""),x:y});
 return [z.head,...range];
}
const war={};
const maps=[
 ["entry", "0","","10101",4,"0","0101","1"],
 ["loadBank","0","","1"+B,6,"0",B,"1"],
 ["loadPacket","0","","1"+K,6,"0",J,"1"],
 ["unloadBank","1",B,"0",8,"1","",K+"0"],
 ["unloadPacketPair","1",A1+J+J,"0",44,"1",A1,K+B+"0"],
 ["unloadBetween","1",A1+J+B,"0",36,"1",A1+J,B+"0"]
];
for(const [name,x,l,r,n,y,ll,rr] of maps)for(const L of ts)for(const R of ts){
 const ranges=go(x,l+L,r+R,n,y,ll+L,rr+R);
 A.equal(JSON.stringify(ranges),JSON.stringify(war[name]??ranges));war[name]=ranges;
}

function sample(right,out,n,counts){
 for(const L of ts){
  const z=tape("0","011"+L,P+A1+right);
  for(let i=0;i<n;i++)A(transition(z));
  A.equal(z.q,3);A.deepEqual(sides(z),{L,R:P+K+out,x:"1"});A(!transition(z));
  counts.checked++;counts.total+=n;
 }
}
const counts={checked:0,total:0};
function enumMixed(budget,right="",out="",n=21){
 sample(right,out,n,counts);
 if(budget>=1)enumMixed(budget-1,right+B,out+K,n+14);
 for(let i=0;i+2<=budget;i++)enumMixed(budget-(i+2),right+K+B.repeat(i)+K,out+K+B.repeat(i+1),n+56+42*i);
}
enumMixed(9);
console.log({war,...counts});

const odd={checked:0,total:0};
function auditOdd(j,budget,right="",out="",n=0){
  for(const L of ts){
    const z=tape("0",L,P+A1+B.repeat(j)+K+right),moves=22+42*j+n;
    for(let i=0;i<moves;i++)A(transition(z));
    A.equal(z.q,0);
    A.deepEqual(sides(z),{L:B+L,R:"101101"+B.repeat(j)+out,x:"1"});
    odd.checked++;odd.total+=moves;
  }
  if(budget>=1)auditOdd(j,budget-1,right+B,out+K,n+14);
  for(let i=0;i+2<=budget;i++)auditOdd(j,budget-(i+2),right+K+B.repeat(i)+K,out+K+B.repeat(i+1),n+56+42*i);
}
for(let j=0;j<9;j++)auditOdd(j,8-j);
console.log({odd});
