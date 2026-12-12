const Q=require("node:assert/strict"),{transition}=require("./f368-replay.cjs"),{tape,sides}=require("./f368-two-sweep.cjs");
const P="101",A="01",K="011101",M="011",J="000101",B=A.repeat(3);
const ts=["","1","101","11010111","0000000000001","1010010"+"1".repeat(12),"1".repeat(25),"111001010100101111111"];
function check(n,x,l,r,y,ll,rr,L,R){
 const z=tape(x,l+L,r+R);let lo=0,hi=0;
 for(let i=0;i<n;i++){lo=Math.min(lo,z.head);hi=Math.max(hi,z.head);Q(transition(z));}
 Q.equal(z.q,0);Q.deepEqual(sides(z),{L:(ll+L).replace(/0+$/,""),R:(rr+R).replace(/0+$/,""),x:y});return [z.head,lo,hi];
}
for(const u of [
 [33,"0",A.repeat(7)+J+J,P+P,"0",P+J,P+K.repeat(3)+A],
 [10,"1",P+J,K,"0",P,P+M+K],
 [12,"1",A,P+P,"1","",P+P+A],
 [12,"1",J,P+P,"0",A+A,P+P+A],
 [8,"1",A+J,"0","1",A,P+P+"0"],
]){
 let range;
 for(const L of ts)for(const R of ts)range=check(...u,L,R);
 console.log([u,range]);
}

const stats={carrier:0,origin:0,bank:0,definedMoves:0};
function run(z,n){
 for(let i=0;i<n;i++)Q(transition(z));
 stats.definedMoves+=n;
}
function state(z,q,x,L,R){Q.equal(z.q,q);Q.deepEqual(sides(z),{L:L.replace(/0+$/,""),R:R.replace(/0+$/,""),x});}
for(const L of ts)for(let m=0;m<18;m++){
 let z=tape("0",P+A+L,P+K+K+A.repeat(5)+K+A.repeat(1+3*m)+K);
 run(z,50+6*m);
 state(z,0,"1",A.repeat(2+3*m)+J+A.repeat(5)+J+J+A+P+A+L,P+P);
 run(z,12*(2+3*m)+12);
 state(z,0,"0",A.repeat(7)+J+J+A+P+A+L,P+P+B.repeat(m+1));
 run(z,33);
 state(z,0,"0",P+J+A+P+A+L,P+K.repeat(3)+A.repeat(4+3*m));
 run(z,88+14*m);
 state(z,0,"0",P+A+P+A+L,P+M+K.repeat(5+m)); 
 run(z,24);
 state(z,3,"1",A+A+L,P+M+K.repeat(6+m));Q(!transition(z));stats.origin++;
}
function carrier(L,w,b,k){
 let z=tape("0",P+J+A+P+L,P+w+A);
 run(z,26+14*b+16*k);
 state(z,0,"0",P+A+P+L,P+M+K.repeat(1+b+k));
 run(z,24);
 state(z,3,"1",A+L,P+M+K.repeat(2+b+k));Q(!transition(z));stats.carrier++;
}
function dfs(n,w="",b=0,k=0){
 for(const L of ts)carrier(L,w,b,k);
 if(n){dfs(n-1,w+B,b+1,k);dfs(n-1,w+K,b,k+1);}
}
dfs(7);
for(const L of ts)for(let m=0;m<20;m++){
 let z=tape("0",A.repeat(7)+J+J+A+P+L,P+P+B.repeat(m));
 run(z,131+14*m);state(z,3,"1",A+L,P+M+K.repeat(m+5));Q(!transition(z));stats.bank++;
}
console.log(stats);

