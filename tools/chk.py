import sys,subprocess,re,os
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),"..")
f=sys.argv[1]; maxl=int(sys.argv[2]) if len(sys.argv)>2 else 60
out=subprocess.run(["lake","env","lean",f],capture_output=True,text=True,cwd=ROOT).stdout
blocks=[];cur=None
for line in out.splitlines():
    if re.match(r"^\S+\.lean:\d+:\d+: ",line):
        if cur: blocks.append(cur)
        cur=[line]
    elif cur is not None: cur.append(line)
if cur: blocks.append(cur)
n=0
skipctx=re.compile(r"^(inst✝|gp :|core :|κ :|aSpec :|Pf :)")
for b in blocks:
    h=b[0]
    if ": error" in h or "declaration uses `sorry`" in h:
        n+=1
        for l in b[:maxl]:
            if not skipctx.match(l): print(l)
        print("-----")
print("ERR/SORRY blocks:",n," total blocks:",len(blocks))
