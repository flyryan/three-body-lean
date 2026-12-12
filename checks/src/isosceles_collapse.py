"""Jacobi shape field and event brackets used by the energy diagram."""
from dataclasses import dataclass
from fractions import Fraction as F

from .validated_three_body import Interval as I, UnverifiedStep, _rational


def shape_field(state, rt):
    # sin,cos of Jacobi angle, angular and radial speed, two reciprocals,
    # physical time divided by r^(3/2).
    s, c, w, v, A, B, d = state
    return (
        c * w,
        -s * w,
        (s * A * A * F(1, 2) - s * c * B * B * B * 4) * rt - w * v * F(1, 2),
        w * w * F(1, 2),
        A * A * s * w,
        -s * c * w * B * B * B * 2,
        1 - d * v * F(3, 2),
    )


def sign(I):
    if I.lo > 0:
        return 1
    if I.hi < 0:
        return -1
    return 0


def magn(x):
    return max(abs(x.lower), abs(x.upper))


@dataclass(frozen=True)
class Hit:
    crossings: int
    orientation: int
    state: tuple
    left: F
    right: F

    def velocities_time(self):
        """Incoming center-zero velocity of the apex, duration at base length one."""
        s, c, w, v, A, _B, d = self.state
        root = I.point(2, s.bits).sqrt()
        r = A * root.reciprocal()
        dy = (
            -self.orientation
            * (I.point(F(3, 2), s.bits) * r.reciprocal()).sqrt()
            * (v * s + w * c)
        )
        dx = -root * r.sqrt().reciprocal() * (v * c - w * s)
        return dx, dy * 2 / 3, d * r * r.sqrt()

    def height(self):
        s, _c, _w, _v, A, _B, _d = self.state
        return self.orientation * I.point(3, s.bits).sqrt() * s * A / 2


def locate(steps, which, target, rounds=70):
    """Verify completeness for one scalar level on the entire supplied arc."""
    out = []
    for j, step in enumerate(steps):
        y = step.box()
        if y[1].lo <= 0:
            raise UnverifiedStep("Base no longer known to be positive")
        zero = y[which] - target
        if sign(zero):
            continue
        ds = shape_field(y, I.point(2, step.bits).sqrt())[which]
        direction = sign(ds)
        if not direction:
            raise UnverifiedStep("Could not exclude a tangent level")
        L, R = F(0), F(1)

        def f(t, step=step, direction=direction):
            return (step.box(t, t)[which] - target) * direction

        if f(L).lo > 0 or f(R).hi < 0:
            continue
        if f(L).hi >= 0 or f(R).lo <= 0:
            raise UnverifiedStep("Unresolved cell boundary")
        left, right = L, R
        for _ in range(rounds):
            mid = (L + R) / 2
            if f(mid).hi < 0:
                left = L = mid
            else:
                R = mid
        L, R = F(0), F(1)
        for _ in range(rounds):
            mid = (L + R) / 2
            if f(mid).lo > 0:
                right = R = mid
            else:
                L = mid
        if not left < right or f(left).hi >= 0 or f(right).lo <= 0:
            raise UnverifiedStep("Unresolved level")
        state = step.box(left, right)
        out.append(
            Hit(
                0,
                sign(state[0]),
                state,
                (j + left) * step.width,
                (j + right) * step.width,
            )
        )
    return out
