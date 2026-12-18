import re,sys,subprocess,collections
mod=sys.argv[1]; path=sys.argv[2]
out=subprocess.run(["lake","build",mod],capture_output=True,text=True).stdout+ ""
lines=out.splitlines()
todo=collections.defaultdict(list)
for i,l in enumerate(lines):
    m=re.match(r"warning: (\S+):(\d+):(\d+): This simp argument is unused:",l)
    if m and m.group(1)==path:
        arg=lines[i+1].strip()
        todo[int(m.group(2))].append(arg)
src=open(path).read().split("\n")
for ln,args in todo.items():
    # the simp call may span several lines starting at ln-1
    j=ln-1
    block=j
    while "]" not in src[block]: block+=1
    text="\n".join(src[j:block+1])
    for a in args:
        text=re.sub(r",\s*"+re.escape(a)+r"(?=[,\]])","",text,count=1) if re.search(r",\s*"+re.escape(a)+r"(?=[,\]])",text) else re.sub(r"\["+re.escape(a)+r",\s*","[",text,count=1)
    src[j:block+1]=text.split("\n")
open(path,"w").write("\n".join(src))
print("fixed",dict(todo))
