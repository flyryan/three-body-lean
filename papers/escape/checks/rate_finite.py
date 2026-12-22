"""A reducible locus with an equation for each velocity coordinate and infinite fibers."""
from fractions import Fraction as Q
from itertools import product

# The two position lines are perpendicular. Unit masses, G=1, h=0.
# Pick one represented placement on each at gaps 5/2. Energy leaves a rational ellipse.
def placement(i):
    return [Q(5,2)*int(j%3==i) for j in range(6)]
def rates(i,t):
    a=Q(t*t-1,t*t+t+1)
    b=Q(-t*(2+t),t*t+t+1)
    w=[a,b,-a-b]
    assert sum(w)==0 and sum(v*v for v in w)/2==2*Q(2,5)+Q(1,5)
    return tuple((w[j//3+1]-w[j//3])*int(j%3==i) for j in range(6))
seen = [set(),set()]
checked = 0
for i,t in product([0,1],range(0,63)):
    p=placement(i)
    y=rates(i,t)
    assert p[0]*p[1]==0 and p[0]+p[1]!=0
    for j in range(6):
        # One coefficient per reading. Each is nonzero on some component.
        k=1 if j%3==0 else 0
        assert p[k]*y[j]==0 and placement(k)[k]!=0
        checked+=1
    seen[i].add(y)
assert [len(s) for s in seen]==[63,63]
# The multiplication by the exceptional factor in the forward argument
# cannot simply be suppressed. A finite graph away from x=0, all y at x=0.
fail=0
for x,y in product(range(-8,9),repeat=2):
    if x and y!=x*x:
        continue
    assert x*(y-x*x)==0
    fail+=int(y!=x*x)
assert fail==16
print(f"PASS {checked} coordinate equations, 63 different lifts on each of two lines and {fail} failures without the position factor.")
