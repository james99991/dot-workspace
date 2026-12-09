"""Price all selected exact ZIP members, then stage only Lean import objects."""
import argparse, json, os, shutil, sys, zipfile
from pathlib import Path, PurePosixPath
p=argparse.ArgumentParser()
p.add_argument('out',type=Path); p.add_argument('archives',type=Path,nargs='+')
p.add_argument('--extract',action='store_true'); a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
unique={}; allmembers={}; clashes=[]
for z in a.archives:
    with zipfile.ZipFile(z) as f:
        for i in f.infolist():
            if i.is_dir(): continue
            name=PurePosixPath(i.filename)
            if name.is_absolute() or '..' in name.parts: raise ValueError(f'unsafe path {name}')
            desc=(i.file_size,i.CRC)
            allmembers[str(name)]=desc
            if not str(name).endswith('.olean'): continue
            if str(name) in unique and unique[str(name)][2]!=desc:
                clashes.append((str(name),unique[str(name)][0].name,z.name))
            unique[str(name)]=(z,i.filename,desc)
required=sum(v[2][0] for v in unique.values())
existing=sum(a.out.joinpath(n).stat().st_size for n in unique if a.out.joinpath(n).is_file())
free=shutil.disk_usage(a.out).free
print(json.dumps(dict(zip_bytes=sum(z.stat().st_size for z in a.archives),files=len(allmembers),
                      expanded_bytes=sum(d[0] for d in allmembers.values()),olean_files=len(unique),
                      olean_bytes=required,existing_olean_bytes=existing,free=free,clashes=clashes)),flush=True)
if clashes: sys.exit('unexpected conflicting Lean imports')
if a.extract:
    if free < required-existing+512*(1<<20): sys.exit('insufficient extraction space plus work margin')
    for z in a.archives:
        with zipfile.ZipFile(z) as f:
            for name,(src,m,v) in unique.items():
                if src!=z: continue
                out=a.out.joinpath(name); out.parent.mkdir(parents=True,exist_ok=True)
                if out.is_file() and out.stat().st_size==v[0]:
                    import zlib
                    with out.open('rb') as prior:
                        crc=0
                        for bulk in iter(lambda:prior.read(1<<20),b''): crc=zlib.crc32(bulk,crc)
                    if crc==v[1]: continue
                tmp=out.with_suffix('.partial')
                with f.open(m) as d,tmp.open('wb') as h: shutil.copyfileobj(d,h,1<<20)
                os.replace(tmp,out)
