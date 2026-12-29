"""Produce proof data. The generator is outside the trust boundary."""
def bits(m):
    while m:
        yield (m & -m).bit_length()-1
        m &= m-1

def build(n, lo, hi, r, order):
    m = lo if r == 0 else hi
    for d in range(n, 0, -1):
        starts = m & (m >> d)
        if starts.bit_count() <= 2:
            a,b = (list(bits(starts))+[0,0])[:2]
            return (1,31+d*32+a*1024+b*32768,None)
    assert r and order, (n,lo,hi,r)
    i,*rest = order
    left = build(n,lo,hi^(1<<i),r,rest)
    right = build(n,lo|(1<<i),hi,r-1,rest)
    size = 1 + left[0] + right[0]
    code = 0
    if size<=LIMIT:
        code = i + 32*left[0] + (left[1]<<20) + (right[1]<<(20+20*left[0]))
    return size,code,(i,left,right)

def emit(n,t,lo,hi,r):
    if t[0]<=LIMIT:
        blocks.append((n,lo,hi,r,t[1]))
        return f'block{len(blocks)}'
    i,l,h=t[2]
    a=emit(n,l,lo,hi^(1<<i),r)
    b=emit(n,h,lo|(1<<i),hi,r-1)
    return f'(fork {n} {lo} {hi} {r} {i} {a} {b})'

LIMIT = 241
blocks=[]
proofs={}
for n in (27,26):
    N=n+3
    order=sorted(range(N),key=lambda i:min(i,N-1-i))
    tree=build(n,0,(1<<N)-1,14,order)
    start=len(blocks)
    proofs[n]=emit(n,tree,0,(1<<N)-1,14)
    print(n, 'lags,', tree[0], 'nodes,', (tree[0]+1)//2, 'leaves,',len(blocks)-start, 'blocks')

units=[]
for start in range(0,len(blocks),36):
    name=f'Checks{start//36:02}'
    units.append(name)
    with open(name+'.lean','w') as out:
        print('import Kernel\nnamespace Factor\nset_option maxHeartbeats 0',file=out)
        for j,(n,l,h,r,c) in enumerate(blocks[start:start+36],start+1):
            print(f'theorem test{j} : check {n} 31 {l} {h} {r} {hex(c)} = true := by decide +kernel',file=out)
        print('end Factor',file=out)
with open('Roots.lean','w') as out:
    print(''.join('import '+u+'\n' for u in units)+'import Sound\nnamespace Factor\nset_option maxHeartbeats 0\nset_option maxRecDepth 4000',file=out)
    for j,(n,l,h,r,c) in enumerate(blocks,1):
        print(f'theorem block{j} : Closed {n} {l} {h} {r} := sound (test{j})',file=out)
    for n,p in proofs.items():
        print(f'theorem root{n} : Closed {n} 0 (2^{n+3}-1) 14 :=\n  '+p,file=out)
    print('end Factor',file=out)
