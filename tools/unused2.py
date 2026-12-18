import re,sys,subprocess,os
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),"..")
mod=sys.argv[1]; path=sys.argv[2]
out=subprocess.run(["lake","build",mod],capture_output=True,text=True,cwd=ROOT).stdout
lines=out.splitlines()
todo=[]
for i,l in enumerate(lines):
    m=re.match(r"warning: (\S+):(\d+):(\d+): This simp argument is unused:",l)
    if m and m.group(1)==path:
        todo.append((int(m.group(2)),int(m.group(3)),lines[i+1].strip()))
src=open(path).read().split("\n")
# line/col -> absolute offset (col counts unicode codepoints)
offs=[0]
for l in src: offs.append(offs[-1]+len(l)+1)
text="\n".join(src)
done=[]
for ln,col,arg in sorted(set(todo),reverse=True):
    p=offs[ln-1]+col
    if text[p:p+len(arg)]!=arg:
        print("MISMATCH",ln,col,arg,repr(text[p:p+20])); continue
    q=p+len(arg)
    # remove following comma+whitespace if present, else preceding comma
    m=re.match(r"\s*,\s*",text[q:])
    if m:
        # keep indentation if arg started a line
        text=text[:p]+text[q+m.end():]
    else:
        m2=re.search(r",\s*$",text[:p])
        if m2: text=text[:m2.start()]+text[q:]
        else: print("LONE",ln,col,arg); continue
    done.append((ln,arg))
open(path,"w").write(text)
print("removed",len(done),"of",len(set(todo)))
