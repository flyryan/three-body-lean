"""Two algebraically independent implementations of the regularized field.

All scalars are exact rationals or truncated exact rational series.
The second implementation differentiates a multiquadratic Hamiltonian
with centered two-point differences. There is no step-size error.
"""

from dataclasses import dataclass

from flint import fmpq as Q

I = range(3)
AX = range(4)


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def scale(c, u):
    return tuple(c * a for a in u)


def add(*vs):
    return tuple(map(sum, zip(*vs, strict=True)))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v, strict=True))


def flatten(v):
    return tuple(x for vec in v for x in vec)


def parts(z):
    require(len(z) == 26, "26 coordinates required")
    return (
        tuple(z[4 * i : 4 * i + 4] for i in I),
        tuple(z[12 + 4 * i : 16 + 4 * i] for i in I),
        z[24],
        z[25],
    )


def L(u, w):
    a, b, c, d = u
    e, f, g, h = w
    return (
        c * e + d * f + a * g + b * h,
        -d * e + c * f + b * g - a * h,
        a * e + b * f - c * g - d * h,
    )


def LT(u, x):
    a, b, c, d = u
    p, q, r = x
    return (
        c * p - d * q + a * r,
        d * p + c * q + b * r,
        a * p + b * q - c * r,
        b * p - a * q - d * r,
    )


def hopf(u):
    a, b, c, d = u
    return 2 * (a * c + b * d), 2 * (b * c - a * d), a * a + b * b - c * c - d * d


def quarter_polar(u, w):
    # Half the symmetric bilinear polarization, B = L(u,w)/2.
    return scale(Q(1, 8), sub(hopf(add(u, w)), hopf(sub(u, w))))


def body_velocity(data, P):
    return tuple(scale(1 / data.m[i], sub(P[i - 1], P[i])) for i in I)


@dataclass(frozen=True)
class Data:
    m: tuple
    G: Q
    e: Q

    @property
    def c(self):
        return tuple(self.G * self.m[i] * self.m[(i + 1) % 3] for i in I)

    @property
    def alpha(self):
        return tuple(1 / self.m[i] + 1 / self.m[(i + 1) % 3] for i in I)

    @property
    def width(self):
        weight = max(Q(1), sum(1 / x for x in self.m) + sum(self.c) + abs(self.e))
        return 1 / (20480 * weight)


def project(z, tangent):
    chi = dot(z, tangent)
    return sub(tangent, scale(chi, z))


def field(data, z):
    """Direct evaluation of SpaceSphereData and SpaceData."""
    u, w, _t, h = parts(z)
    m, c, alpha = data.m, data.c, data.alpha
    r = tuple(dot(v, v) for v in u)
    b = tuple(scale(Q(1, 2), L(v, p)) for v, p in zip(u, w, strict=True))
    D = tuple(alpha[i] * dot(w[i], w[i]) / 8 - h * h * c[i] for i in I)
    X, Y = [], []
    for i in I:
        j, k = (i + 1) % 3, (i + 2) % 3
        q = add(scale(-r[k] / m[j], b[j]), scale(-r[j] / m[i], b[k]))
        A = r[k] * D[j] + r[j] * D[k] - dot(b[j], b[k]) / m[k] - data.e * r[j] * r[k]
        X.append(
            add(scale(alpha[i] * r[j] * r[k] / 4, w[i]), scale(Q(1, 2), LT(u[i], q)))
        )
        Y.append(sub(scale(-2 * A, u[i]), scale(Q(1, 2), LT(w[i], q))))
    shift = scale(Q(1, 2), add(*(add(L(X[i], w[i]), L(u[i], Y[i])) for i in I)))
    R = sum(r)
    dx = scale(h * R, flatten(X))
    dy = flatten(
        tuple(sub(scale(h * R, Y[i]), scale(2 * h, LT(u[i], shift))) for i in I)
    )
    return project(z, dx + dy + (R * r[0] * r[1] * r[2], 0 * h))


def hamiltonian(data, z):
    """Scalar Hamiltonian before gauge correction, with the h² gravity factor."""
    u, w, _, h = parts(z)
    r = [dot(v, v) for v in u]
    b = [quarter_polar(v, p) for v, p in zip(u, w, strict=True)]
    s = -data.e * r[0] * r[1] * r[2]
    m, c = data.m, data.c
    for i in I:
        # Split the diagonal coefficient into the kinetic contributions of
        # the two incident masses instead of using alpha.
        s += (
            (
                dot(w[i], w[i]) / (8 * m[i])
                + dot(w[i], w[i]) / (8 * m[(i + 1) % 3])
                - c[i] * h * h
            )
            * r[i - 1]
            * r[(i + 1) % 3]
        )
        s -= r[(i + 1) % 3] * dot(b[i - 1], b[i]) / m[i]
    return s


def shift_slot(z, i, step):
    return z[:i] + (z[i] + step,) + z[i + 1 :]


def partial(fun, z, i):
    return (fun(shift_slot(z, i, 1)) - fun(shift_slot(z, i, -1))) / 2


def gradient_field(data, z):
    """No L, LT, X, Y, project or per-edge canonical formula is used here."""
    u, w, _, h = parts(z)
    r = [sum(t * t for t in a) for a in u]
    R = sum(r)
    H = lambda zz: hamiltonian(data, zz)
    grad = tuple(partial(H, z, i) for i in range(24))
    raw = grad[12:] + tuple(-v for v in grad[:12])
    a, b = parts(raw + (0, 0))[:2]

    def gauge(sgn):
        return add(
            *(
                quarter_polar(add(u[i], scale(sgn, a[i])), add(w[i], scale(sgn, b[i])))
                for i in I
            )
        )

    g = scale(Q(1, 2), sub(gauge(1), gauge(-1)))
    correction = tuple(
        partial(lambda v: dot(g, hopf(v)), u[i], k) for i in I for k in AX
    )
    raw = tuple(
        h * (R * raw[i] - (correction[i - 12] if i >= 12 else 0)) for i in range(24)
    )
    tang = raw + (R * r[0] * r[1] * r[2], 0 * h)
    scalar = sum(z[i] * tang[i] for i in range(25))
    return tuple(tang[i] - scalar * z[i] for i in range(26))
