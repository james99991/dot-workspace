"use strict";
const {armNineteenBands}=require("./f321-arm-nineteen.cjs");
const mod=(a,m)=>(a%m+m)%m;
function phaseTwoPieces(a,word="",correlated=false,tower=false){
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
   if(q>upper)continue;
   if(r===19n&&tower){
    for(const s of armNineteenBands(U,q,(upper-q)/24n,pref+"M"+word))
     pieces.push({...s,kind:"M"});
   }else if(r===13n&&tower){
    // When t>0 and t=0 mod 4 the z=13+24t arm is forced Far.
    const n=(q-13n)/24n,len=(upper-q)/24n;
    for(let i=0n;i<4n&&i<=len;i++){
     let Z=q+24n*i,L=(len-i)/4n;
     if((n+i)%4n!==0n){emit(Z,96n,Z+96n*L);continue;}
     if(Z===13n){emit(Z,0n,Z);Z+=96n;L--;}
     if(L<0n)continue;
     const farSlice=(z,span,dz,second)=>{
      const x=(U+z-6n)/4n,y=z+3n*x,dx=dz/4n,dy=dz+3n*dx;
      const a=second?(x-6n)/4n:x,da=second?dx/4n:dx;
      const d=second?y+3n*a:y,dd=second?dy+3n*da:dy;
      pieces.push({a,d,da,dd,len:span,lastR:"",word:(second?"FF":"F")+pref+"M"+word,kind:"M"});
     };
     if(U%128n===17n){
      for(let j=0n;j<4n&&j<=L;j++){
       const z=Z+96n*j;
       farSlice(z,(L-j)/4n,384n,((z-13n)/24n)%16n===4n);
      }
     }else farSlice(Z,L,96n,false);
    }
   }else emit(q,24n,upper);
  }
 }else if(first<=upper)emit(first,6n,upper);
 return pieces;
}
module.exports={phaseTwoPieces};
