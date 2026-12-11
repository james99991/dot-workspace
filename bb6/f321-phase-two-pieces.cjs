"use strict";
const mod=(a,m)=>(a%m+m)%m;
function phaseTwoPieces(a,word="",correlated=false){
 let U=a+2n,k=0n;
 while(U%4n===0n){U/=4n;k++;}
 if(k===0n||U<=1n||U%2n===0n)return [];
 const j=k-1n,x=4n**j*U-2n,B=(U+1n+6n*j)/2n;
 const pref="H"+"F".repeat(Number(j));
 const pieces=[];
 const z=(a+2n)/2n-B-3n;
 const line=correlated&&U%8n===1n;
 if(z>=1n&&z%6n===1n&&(!line||z<=2n||z%8n===3n||z%8n===5n))
  pieces.push({a:U+z,d:z,da:0n,dd:0n,len:0n,lastR:"",word:pref+"F"+word,kind:"F"});
 const l=x+1n-B,upper=2n*x-B;
 const floor=l>1n?l:1n, first=floor+mod(1n-floor,6n);
 const emit=(q,delta,limit)=>pieces.push({a:U+q,d:q,da:delta,dd:delta,
  len:delta?(limit-q)/delta:0n,lastR:"",word:pref+"M"+word,kind:"M"});
 if(line){
  if(first<=2n&&first<=upper)emit(first,0n,first);
  const x=floor>2n?floor:3n;
  for(const r of [13n,19n]){
   const q=x+mod(r-x,24n);
   if(q<=upper)emit(q,24n,upper);
  }
 }else if(first<=upper)emit(first,6n,upper);
 return pieces;
}
module.exports={phaseTwoPieces};
