"""Two root certificates for equal spatial collision measurements through 23.

Standard library only. Run python3 -B checks/research/impact_root.py. No solver
or floating-point number is used by any acceptance test. The two arrays
are guesses at the roots, rounded to integer multiples of 2**-256.

Let F be the eleven real polynomial constraints below. Let x0 denote the
supplied center and B a dyadic approximate inverse of its Jacobian. On the
closed max-norm ball |y| <= radius we check that G(y) = y - F(x0+B y)
has max-norm Lipschitz constant at most 1/2 and |G(0)| < radius/2.
Thus G has a fixed point there, giving F(x0+B y) = 0 exactly. Invertibility
of B is not required. At the same time we check strict physical conditions
on the whole box, and a gap at order 24.

Implementation of the derivative bound: for all y and z in that ball,
a scalar tracked by Pair has a common value interval plus intervals d_i
such that its difference across the points is sum_i d_i (y_i-z_i).
For a product use f(y) [g(y)-g(z)] + g(z) [f(y)-f(z)]. There is no
differentiation hypothesis. All integer quotients round down, including
when negative. Extra radii cover their discarded fractions.
"""
from fractions import Fraction

DIM = 11
BITS = 320
UNIT = 1 << BITS
RADIUS = UNIT >> 160
SEEDS = (
    (67739007781392424862818892881515301867377488663471362002246667671381736643,
     25795586223283898573188189538784699041377817652485935116021901674147409999888,
     209021682047569372573266261632258736641128038082527820897428089468974473,
     79597221724806828053977032224782323633880694416759909150611404403252645993,
     115791671193197468054102502616517797134421150063639725914365625827835564309587,
     345911047596481024409152808131164631836041157431799107407463310257733837759,
     45702847197248665716251009531749662591977774827277545990254056494047456582594,
     66805823739524420341740500456676796144012762363522195642812278782958096723779,
     21730668988043941814970933429093855874544500241793597193975235042779138754727,
     -5163679036185329770466385230106856476762141620987737101060876218042909410209,
     79608725709121865422038534887110126315970130620458284757828817170052909479),
    (36652867328410319468916107439816067571864965903379715988388086975879422882,
     25765694235659765529783622981706186018901313277478854355675165634824525516221,
     87706428835964371835749065295254982565919284915011589411844032272125660,
     61654576915937063064572668807703915144267854731693096657339091636898943202,
     -115791913824325657262547497092085293446019844309619180523868342518031507004158,
     -190072914872178797980485764170048918820083306543972670384578593439089168235,
     48374557014988052019000679728983545023234250372110838349942282211930202093650,
     66829936907055537147424639846632452670226119491502452815626332081320465678222,
     21926931412722668152139375599882161787215454908842463130597744924918319542164,
     -4108589043751267757751345786119935617189657922789220769098677871477722863620,
     61660640551954825581061402004474503618027267374465112569309859401047104656)
)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


class Ball:
    """midpoint and radius in multiples of 1/UNIT."""
    __slots__ = "mid", "rad"

    def __init__(self, mid, rad=0):
        check(type(mid) is int and type(rad) is int and rad >= 0, "integer interval")
        self.mid, self.rad = mid, rad

    def bound(self):
        return abs(self.mid) + self.rad

    def pos(self):
        return self.mid > self.rad

    def __neg__(self):
        return Ball(-self.mid, self.rad)

    def __add__(self, b):
        return Ball(self.mid+b.mid, self.rad+b.rad)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        total = self.rad*b.bound() + abs(self.mid)*b.rad
        return Ball(self.mid*b.mid // UNIT, total//UNIT + 2)

    def scale(self, n):
        return Ball(self.mid*n, self.rad*abs(n))

    def divide(self, n):
        check(type(n) is int and n != 0, "divisor")
        return Ball(self.mid//n, self.rad//abs(n) + 2)


class Pair:
    __slots__ = "box", "row"

    def __init__(self, box, row):
        self.box, self.row = box, row

    @staticmethod
    def literal(x):
        return Pair(Ball(x*UNIT), (Ball(0),)*DIM)

    def __add__(self, b):
        if type(b) is int:
            b = Pair.literal(b)
        return Pair(self.box+b.box, tuple(x+y for x,y in zip(self.row,b.row)))

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self.box, tuple(-x for x in self.row))

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        if type(b) is int:
            return Pair(self.box.scale(b), tuple(x.scale(b) for x in self.row))
        return Pair(self.box*b.box,
                    tuple(self.box*y + b.box*x for x,y in zip(self.row,b.row)))

    __rmul__ = __mul__

    def __truediv__(self, n):
        return Pair(self.box.divide(n), tuple(x.divide(n) for x in self.row))


def signal(h, r, w, z, V, a, g, cusp, count=12):
    """Even part of the Gram recurrence for p=y=0. The odd rows vanish.

    With u^3=t after translating the contact and D=u*d/du, write
    x=ell*u^2 X, y=R Y. The ten lower-case letters denote
    XX, XY, YY, X DX, Y DX, X DY, Y DY, DX DX, DX DY, DY DY.
    n below is the actual power in u. The series indexed by j store n=2j.
    """
    zero = Pair.literal(0)
    rows = {key: [zero]*(count+1) for key in "abcdefghijpKLRSTUFMV"}
    for key in "acpTF":
        rows[key][0] = Pair.literal(1)
    rows["b"][0] = z

    def old(key, delay=0):
        return rows[key][j-delay] if delay <= j else zero

    def save(key, value):
        rows[key][j] = value

    def conv(keys, adjust=False):
        c,d = keys
        return sum(((2*n+2*i if adjust else 1) * rows[c][i] * rows[d][j-i]
                    for i in range(1,j)), zero)

    for j in range(1, count+1):
        n = 2*j
        save("L", -9*h*old("V",2))
        save("R", -9*g*r*old("V",4))
        save("S", -9*g*old("F",3))
        save("h", 2*(conv("Kd")+conv("Le"))/(n+2))
        save("i", zero if n == 2 else
             (conv("Kf")+conv("Lg")+conv("Rd")+conv("Se"))/(n-2))
        save("j", 9*V if n == 6 else 2*(conv("Rf")+conv("Sg"))/(n-6))
        save("M", conv("ap",True)/n - 9*h*(old("F",3)-w*old("V",3)))
        rhs = old("h")+old("M")+conv("Ka")+old("L")*z+conv("Lb")
        save("a", a if n == 2 else 2*rhs/(n*(n+1)-6))
        save("d", old("a")*n/2)
        save("p", -(3*n*old("a")+conv("ap",True))/(2*n))
        save("K", 3*old("a")+old("M"))
        save("e", (old("i")+old("K")*z+conv("Kb")+old("L")+conv("Lc"))/(n+1))
        save("f", (old("i")+old("R")+conv("Ra")+old("S")*z+conv("Sb"))/(n-3))
        save("g", (old("j")+old("R")*z+conv("Rb")+old("S")+conv("Sc"))/(n-3))
        save("b", (old("e")+old("f"))/n)
        save("c", 2*old("g")/n)
        save("T", old("c")+r*old("a",2))
        save("U", 2*old("b",1)-w*old("a",2))
        save("F", -(3*n*old("T")+conv("TF",True)+r*conv("UV",True))/(2*n))
        save("V", -(3*n*old("U")+conv("TV",True)+conv("UF",True)
                    -w*conv("UV",True))/(2*n))
    return [rows["c"][i]+cusp*rows["a"][i-2] for i in range(5,count+1)]


def system(x):
    h,k,r,s,w,l,z,b,V,a,cusp = x
    g = h + Pair.literal(2)/9
    C = l*l+4*s
    u = signal(h,r,w,z,V,a,g,cusp)
    v = signal(k,s,l,b,V,a,g,cusp)
    equations = [g*r-cusp*h, g*s-cusp*k, w*w+4*r-1, 4*C*C*C-81*(g-k)*(g-k)]
    equations.extend(a-b for a,b in zip(u,v))
    return equations


def approximate_inverse(matrix):
    """An untrusted proposal. Only integer interval tests decide acceptance."""
    aug = [[Fraction(u.mid, UNIT) for u in row]
           + [Fraction(int(i==j)) for j in range(DIM)] for i,row in enumerate(matrix)]
    for i in range(DIM):
        k = max(range(i,DIM), key=lambda j: abs(aug[j][i]))
        aug[i], aug[k] = aug[k], aug[i]
        den = aug[i][i]
        aug[i] = [x/den for x in aug[i]]
        for k in range(DIM):
            if k != i:
                aug[k] = [x-aug[k][i]*y for x,y in zip(aug[k],aug[i])]
    return [[round(v*UNIT) for v in row[DIM:]] for row in aug]


def inputs(center, matrix, radius):
    check(len(center) == len(matrix) == DIM and all(len(u) == DIM for u in matrix), "shape")
    return [Pair(Ball(x, sum(abs(y)*radius//UNIT + 1 for y in row)),
                 tuple(Ball(y) for y in row)) for x,row in zip(center,matrix)]


def proof(seed, branch, change=False):
    center = [x << (BITS-256) for x in seed]
    diag = [[UNIT*int(i==j) for j in range(DIM)] for i in range(DIM)]
    base = system(inputs(center,diag,0))
    check(len(base) == DIM+1, "row count")
    B = approximate_inverse([row.row for row in base[:DIM]])
    if change:
        B[0] = [0]*DIM
    box = inputs(center, B, RADIUS)
    enclosures = system(box)
    err = max(r.box.bound() for r in base[:DIM])
    lip = max(sum((Ball(int(i==j)*UNIT)-k).bound() for j,k in enumerate(row.row))
              for i,row in enumerate(enclosures[:DIM]))
    check(err*2<RADIUS, "fixed-point center")
    check(lip*2<UNIT, "fixed-point contraction")
    h,k,r,s,w,l,z,b,V,a,cusp = box
    g = h+Pair.literal(2)/9
    for term in [h,k-h,g-k,r,s,-z*z+1,-b*b+1,V,cusp]:
        check(term.box.pos(), "geometry")
    gap = enclosures[-1].box
    E = (5*cusp*a/9+V/2-g).box
    check((-E).pos(), "negative energy")
    check((-branch*gap.mid) - gap.rad > UNIT//(10**9) + 1, "separating coefficient")
    print(f"branch {branch:+d}  residual < 2^{err.bit_length()-BITS}"
          f"  contraction < 2^{lip.bit_length()-BITS}"
          f"  box radius < 2^{max(x.box.rad for x in box).bit_length()-BITS}")
    print(f"  energy {E.mid/UNIT:.15g}  order-24 difference {gap.mid/UNIT:.15g}")
    return center, B


def main():
    for seed, branch in zip(SEEDS, (1,-1)):
        proof(seed,branch)
        for mode in ("broken inverse", "drift", "sign"):
            wrong = list(seed)
            if mode == "drift":
                wrong[1] += 1 << 172
            try:
                proof(wrong, -branch if mode == "sign" else branch, mode == "broken inverse")
            except ArithmeticError as ex:
                check(str(ex) == {"broken inverse": "fixed-point contraction",
                                   "drift": "fixed-point center",
                                   "sign": "separating coefficient"}[mode], (mode, ex))
                continue
            raise ArithmeticError("negative control accepted: "+mode)
    print("two certificates accepted, six damaged inputs rejected")


if __name__ == "__main__":
    main()
