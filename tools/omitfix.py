import re,sys,subprocess,collections
mod=sys.argv[1]; path=sys.argv[2]
out=subprocess.run(["lake","build",mod],capture_output=True,text=True).stdout
lines=out.splitlines()
todo={}
i=0
while i<len(lines):
    m=re.match(r"warning: (\S+):(\d+):(\d+): automatically included section variable\(s\) unused in theorem",lines[i])
    if m and m.group(1)==path:
        ln=int(m.group(2)); insts=[]
        j=i+1
        while j<len(lines) and lines[j].startswith("  ["):
            insts.append(lines[j].strip()); j+=1
        todo[ln]=insts
    i+=1
src=open(path).read().split("\n")
for ln in sorted(todo,reverse=True):
    insts=todo[ln]
    k=ln-1  # 0-based index of theorem line
    # walk up over docstring / attributes
    start=k
    # if previous lines form a docstring block ending with -/ just above
    j=k-1
    while j>=0 and (src[j].startswith("@[") ):
        j-=1
    if j>=0 and src[j].rstrip().endswith("-/"):
        # find docstring start
        while j>=0 and not src[j].lstrip().startswith("/--"):
            j-=1
        start=j
    else:
        start=j+1
    omit="omit "+" ".join(insts)+" in"
    if start>0 and src[start-1].startswith("omit ") and src[start-1].rstrip().endswith(" in"):
        src[start-1]=src[start-1][:-3].rstrip()+" "+" ".join(insts)+" in"
    else:
        src.insert(start,omit)
open(path,"w").write("\n".join(src))
print("omits added at",sorted(todo))
