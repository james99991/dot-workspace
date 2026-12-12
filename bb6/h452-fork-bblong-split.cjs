"use strict";
const A=require("node:assert/strict"),fs=require("node:fs");
const T=fs.readFileSync(0,"utf8");
const h=T.slice(T.indexOf("namespace "),T.indexOf("def cell "));
const split=T.split(/(?=private def dataRows\d+_0 : Array)|(?=def cycle : List Nat)/);
A.equal(split.length,13);
const mods=[];
fs.writeFileSync("H452ForkBBLongReaders.lean",split[0]+"end BB6.H452.ForkBBLongCertificate\n");
for(const s of split.slice(1,-1)){
 const n=s.match(/^private def dataRows(\d+)_0/)[1];
 const name="H452ForkBBLongRule"+n;
 mods.push(name);
 fs.writeFileSync(name+".lean","import H452ForkBBLongReaders\n"+h+s+"end BB6.H452.ForkBBLongCertificate\n");
}
fs.writeFileSync("H452ForkBBLongCertificate.lean",mods.map(n=>"import "+n+"\n").join("")+h+split.at(-1));
console.log(mods.join("\n"));
