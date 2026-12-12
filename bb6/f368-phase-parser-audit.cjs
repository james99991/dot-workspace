const Q=require("node:assert/strict"),{transition}=require("./f368-replay.cjs"),{tape,sides}=require("./f368-two-sweep.cjs");
const P="101",A="01",K="011101",B=A.repeat(3),J="000101";
const tails=["","1","101","11010111","0000000000001","1010010"+"1".repeat(12),"1".repeat(25),"111001010100101111111"];
function check(n,x,l,r,y,ll,rr,L,R){
 const z=tape(x,l+L,r+R);let lo=0,hi=0;
 for(let i=0;i<n;i++){lo=Math.min(lo,z.head);hi=Math.max(hi,z.head);Q(transition(z));}
 Q.equal(z.q,0);Q.deepEqual(sides(z),{L:(ll+L).replace(/0+$/,""),R:(rr+R).replace(/0+$/,""),x:y});return [z.head,lo,hi];
}
const laws=[
 [2,"0","",P,"0",A,"1"],
 [2,"0","","1"+A,"0",A,"1"],
 [12,"1",A+J+A,"0","1",A+J,A+"0"],
 [10,"1",A+A+J,"0","1",A+A,K+"0"],
 [13,"1",B+J,"0","0",P,P+K+"0"],
 [5,"1",J,"0","0",P,P+"0"],
];
for(const l of laws){let ranges;for(const L of tails)for(const R of tails)ranges=check(...l,L,R);console.log([l,ranges]);}

const audit={words:0,cases:0,moves:0,types:{}};
function model(w,L){
 let n=6, p=1, out="";
 for(const a of w)n+=a==="A"?2:6;
 const v=[...w].reverse();
 for(let i=0;i<v.length;i++){
  if(v[i]==="A"){
   if(++p===3){n+=8;out=K+out;p=0;}
  }else if(p===0){
   const rest=v.slice(i+1).map(a=>a==="A"?A:J).join("");
   return {type:"phase0",n:n+5,x:"0",l:P+rest+A+L,r:P+out};
  }else if(p===2){n+=10;out=K+out;}
  else {
   let j=i+1;while(v[j]==="A")j++;
   const gap=j-i-1;
   if(j===v.length)return {type:"pending",n:n+12*gap,x:"1",l:A+J+A+L,r:A.repeat(gap)+out};
   n+=44+12*gap;out=K+A.repeat(gap+3)+out;i=j;
  }
 }
 if(p===2){n+=8;out=K+out;p=-1;}
 return {type:p===-1?"bare":("left"+(p+1)),n,x:"1",l:A.repeat(p+1)+L,r:out};
}
function test(w){
 audit.words++;
 for(const L of tails){
  const ans=model(w,L),z=tape("0",L,P+[...w].map(a=>a==="A"?A:K).join(""));
  for(let i=0;i<ans.n;i++)Q(transition(z));
  Q.equal(z.q,0);Q.deepEqual(sides(z),{L:ans.l,R:ans.r,x:ans.x});
  audit.cases++;audit.moves+=ans.n;audit.types[ans.type]=(audit.types[ans.type]??0)+1;
  if(ans.type==="bare"){
    const H=tape("0","011"+L,P+[...w].map(a=>a==="A"?A:K).join(""));
    for(let i=0;i<ans.n+5;i++)Q(transition(H));
    Q.equal(H.q,3);Q.deepEqual(sides(H),{L,R:P+ans.r,x:"1"});Q(!transition(H));
  }
 }
}
function dfs(u,d){test(u);if(d){dfs(u+"A",d-1);dfs(u+"K",d-1);}}
dfs("",11);console.log(audit);

