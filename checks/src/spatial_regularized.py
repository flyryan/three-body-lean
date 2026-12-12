"""Validated Kustaanheimo–Stiefel charts in the frame of the center of mass.

The 17 coordinates are (u[4], w[4], y[3], P[3], s[2], t). For chart pair
(i,j,k), x = q_j - q_i = Q(u) and y = q_k - (m_i*q_i+m_j*q_j)/(m_i+m_j).
The clock is physical time and the independent variable is fictitious time.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction as F
from functools import lru_cache

from .planar_regularized import _Graph, _sqrt_rational
from .validated_three_body import (
    Interval, Rational, UnverifiedStep, _convolution, _inflate_hull, _rational,
    reciprocal_sqrt,
)


def _positive_parameter(value, bits):
    if isinstance(value, Interval):
        if value.bits != bits or value.lo <= 0:
            raise ValueError("Mass and gravity enclosures must be positive at the system precision.")
    else:
        value = _rational(value)
        if value <= 0:
            raise ValueError("Require positive masses and G>0.")
    return value


def _divide(numerator, denominator):
    if isinstance(denominator, Interval):
        return numerator*denominator.reciprocal()
    return numerator/denominator


@dataclass(frozen=True)
class SpatialSystem:
    """Fixed parameters in input body order, with energy and parameter enclosures."""

    masses: tuple[Rational | Interval, Rational | Interval, Rational | Interval]
    gravitational_constant: Rational | Interval
    energy: Interval
    pair: tuple[int, int, int] = (0, 1, 2)

    def __post_init__(self):
        if not isinstance(self.energy, Interval):
            raise TypeError("Energy must be an interval enclosure.")
        masses = tuple(_positive_parameter(mass, self.bits) for mass in self.masses)
        gravity = _positive_parameter(self.gravitational_constant, self.bits)
        pair = tuple(self.pair)
        if len(masses) != 3:
            raise ValueError("Require three masses.")
        if any(type(index) is not int for index in pair) or sorted(pair) != [0, 1, 2]:
            raise ValueError("Pair chart must be a permutation (i,j,k) of (0,1,2).")
        object.__setattr__(self, "masses", masses)
        object.__setattr__(self, "gravitational_constant", gravity)
        object.__setattr__(self, "pair", pair)

    @property
    def bits(self):
        return self.energy.bits

    @property
    def pair_mass(self):
        i, j, _ = self.pair
        return self.masses[i] + self.masses[j]

    @property
    def total_mass(self):
        return sum(self.masses)

    @property
    def mu(self):
        i, j, _ = self.pair
        return _divide(self.masses[i]*self.masses[j], self.pair_mass)

    @property
    def nu(self):
        return _divide(self.pair_mass*self.masses[self.pair[2]], self.total_mass)

    @property
    def alpha(self):
        return _divide(self.masses[self.pair[0]], self.pair_mass)

    @property
    def beta(self):
        return _divide(self.masses[self.pair[1]], self.pair_mass)

    @property
    def kappa(self):
        i, j, _ = self.pair
        return self.gravitational_constant*self.masses[i]*self.masses[j]

    @property
    def c1(self):
        i, _, k = self.pair
        return self.gravitational_constant*self.masses[i]*self.masses[k]

    @property
    def c2(self):
        _, j, k = self.pair
        return self.gravitational_constant*self.masses[j]*self.masses[k]

    def validate_box(self, box):
        if len(box) != 17 or any(not isinstance(x, Interval) or x.bits != self.bits for x in box):
            raise ValueError("Require 17 dyadic intervals at the system precision.")


def _rational_vector(values, length):
    if len(values) != length:
        raise ValueError(f"Require a vector of length {length}.")
    return tuple(_rational(value) for value in values)


def _square(value):
    # The graph builds series products. Direct interval evaluations use a
    # nonnegative bound, including when a coordinate interval straddles zero.
    return value.square() if isinstance(value, Interval) else value*value


def _norm_squared(vector):
    return sum(_square(value) for value in vector)


def _dot(first, second):
    return sum(a*b for a, b in zip(first, second))


def _cross(first, second):
    a, b, c = first
    d, e, f = second
    return b*f-c*e, c*d-a*f, a*e-b*d


def _hopf(u):
    a, b, c, d = u
    # Q(u) = (2 Re(u1*conj(u2)), 2 Im(u1*conj(u2)), |u1|²-|u2|²).
    return 2*(a*c+b*d), 2*(b*c-a*d), _square(a)+_square(b)-_square(c)-_square(d)


def _half_dq(u):
    a, b, c, d = u
    return (c, d, a, b), (-d, c, b, -a), (a, b, -c, -d)


def _from_jacobi(system, pair_vector, outer_vector):
    """Map centered Jacobi positions or velocities to input body order."""
    i, j, k = system.pair
    center_offset = tuple(_divide(-system.masses[k]*coord, system.total_mass) for coord in outer_vector)
    rows = [None]*3
    rows[i] = tuple(c-system.beta*x for c, x in zip(center_offset, pair_vector))
    rows[j] = tuple(c+system.alpha*x for c, x in zip(center_offset, pair_vector))
    rows[k] = tuple(_divide(system.pair_mass*y, system.total_mass) for y in outer_vector)
    return tuple(rows)


def collision_initial_state(direction, y, outer_momentum, energy: Rational, *,
                            masses=(1, 1, 1), gravitational_constant=1, bits=128,
                            pair=(0, 1, 2), physical_time: Rational = 0):
    """Enclose the exact collision with w = sqrt(8*mu*kappa/|direction|²)*direction.

    The nonzero rational direction determines the ray of w (equivalently u').
    Giving the energy separately fixes the physical branch on the energy shell.
    """
    direction = _rational_vector(direction, 4)
    y = _rational_vector(y, 3)
    momentum = _rational_vector(outer_momentum, 3)
    norm_squared = _norm_squared(direction)
    if norm_squared == 0:
        raise ValueError("Collision momentum direction must be nonzero.")
    system = SpatialSystem(tuple(map(_rational, masses)), _rational(gravitational_constant),
                           Interval.point(energy, bits), pair)
    scale = _sqrt_rational(8*system.mu*system.kappa/norm_squared, bits)
    reciprocal = reciprocal_sqrt(_norm_squared(y), bits)
    w = tuple(component*scale for component in direction)
    zero = Interval.point(0, bits)
    box = (zero,)*4 + w + tuple(Interval.point(value, bits) for value in y+momentum)
    return system, box+(reciprocal, reciprocal, Interval.point(physical_time, bits))


def _interval_cartesian(rows, bits):
    if len(rows) != 3 or any(len(row) != 3 for row in rows):
        raise ValueError("Require three spatial vectors.")
    if any(not isinstance(x, Interval) or x.bits != bits for row in rows for x in row):
        raise ValueError("Cartesian intervals must use the chart precision.")


def cartesian_entry(system, positions, velocities, physical_time, *, hopf_chart=None):
    """Lift centered Cartesian intervals on a proved noncollision overlap.

    The system carries the inherited fixed center-of-mass energy. The caller
    supplies an enclosure of a physical state consistent with that energy.
    Choose a Hopf section by the larger proved radicand, or force '+' or '-'.
    """
    bits = system.bits
    _interval_cartesian(positions, bits)
    _interval_cartesian(velocities, bits)
    if not isinstance(physical_time, Interval) or physical_time.bits != bits:
        raise ValueError("The clock interval must use the chart precision.")
    if hopf_chart not in (None, "+", "-"):
        raise ValueError("A Hopf chart must be '+' or '-'.")

    i, j, k = system.pair
    x = tuple(positions[j][d]-positions[i][d] for d in range(3))
    exterior = tuple(tuple(positions[k][d]-positions[body][d] for d in range(3))
                     for body in (i, j))
    radius_squared, s1_squared, s2_squared = map(_norm_squared, (x, *exterior))
    if any(value.lo <= 0 for value in (radius_squared, s1_squared, s2_squared)):
        raise ValueError("Entering a KS chart requires three strictly positive separation bounds.")

    radius = radius_squared.sqrt()
    X, Y, Z = x
    plus, minus = (radius+Z)/2, (radius-Z)/2
    if hopf_chart is None:
        hopf_chart = "+" if plus.lo >= minus.lo else "-"
    radicand = plus if hopf_chart == "+" else minus
    if radicand.lo <= 0:
        raise ValueError("The selected Hopf radicand is not proved strictly positive.")
    root = radicand.sqrt()
    if root.lo <= 0:
        raise ValueError("The selected Hopf square root needs higher precision.")
    inverse = root.reciprocal()/2
    zero = Interval.point(0, bits)
    u = (root, zero, X*inverse, -Y*inverse) if hopf_chart == "+" else (X*inverse, Y*inverse, root, zero)

    y = tuple(d1-system.beta*delta for d1, delta in zip(exterior[0], x))
    relative_velocity = tuple(velocities[j][d]-velocities[i][d] for d in range(3))
    outer_velocity = tuple(velocities[k][d]-velocities[i][d]-system.beta*relative_velocity[d]
                           for d in range(3))
    p = tuple(system.mu*v for v in relative_velocity)
    w = tuple(2*_dot(row, p) for row in zip(*_half_dq(u)))
    momentum = tuple(system.nu*v for v in outer_velocity)
    s1, s2 = (value.sqrt().reciprocal() for value in (s1_squared, s2_squared))
    return u+w+y+momentum+(s1, s2, physical_time)


@dataclass(frozen=True)
class CartesianState:
    positions: tuple[tuple[Interval, Interval, Interval], ...]
    velocities: tuple[tuple[Interval, Interval, Interval], ...]
    physical_time: Interval
    pair_separation: Interval


def project_position(system, box):
    """Enclose positions even when the selected pair is at collision."""
    system.validate_box(box)
    return _from_jacobi(system, _hopf(box[:4]), box[8:11])


def reconstruct_cartesian(system, box):
    """Recover finite position and velocity where the selected pair is separated."""
    system.validate_box(box)
    u, w = box[:4], box[4:8]
    rho = _norm_squared(u)
    if rho.lo <= 0 or any(s.lo <= 0 for s in box[14:16]):
        raise ValueError("Finite Cartesian state reconstruction requires positive pair separations.")
    inverse = _divide(rho.reciprocal(), 2*system.mu)
    relative_velocity = tuple(_dot(row, w)*inverse for row in _half_dq(u))
    outer_velocity = tuple(_divide(momentum, system.nu) for momentum in box[11:14])
    return CartesianState(project_position(system, box),
                          _from_jacobi(system, relative_velocity, outer_velocity), box[16], rho)


def hamiltonian_interval(system, box):
    """Enclose the regularized energy-shell expression, also at u=0."""
    system.validate_box(box)
    kinetic = _divide(_norm_squared(box[4:8]), 8*system.mu)
    outer_energy = (_divide(_norm_squared(box[11:14]), 2*system.nu)
                    -system.c1*box[14]-system.c2*box[15]-system.energy)
    return kinetic-system.kappa+_norm_squared(box[:4])*outer_energy


def gauge_interval(system, box):
    """Enclose the momentum of the diagonal phase action on the KS lift."""
    system.validate_box(box)
    a, b, c, d = box[:4]
    return _dot((-b, a, -d, c), box[4:8])


def _rotation_generators(u):
    a, b, c, d = u
    # These three generators lift e_j×Q(u) under DQ. Pairing with
    # w=DQ^T p gives (Q×p)_j and extends polynomially to u=0.
    return ((-d, c, -b, a), (-c, -d, a, b), (-b, a, d, -c))


def angular_momentum_interval(system, box):
    """Enclose centered angular momentum in variables regular at collision."""
    system.validate_box(box)
    w = box[4:8]
    generators = _rotation_generators(box[:4])
    outer = _cross(box[8:11], box[11:14])
    return tuple(j+_dot(generator, w)/2 for generator, j in zip(generators, outer))


def _contract_reciprocals(system, box):
    pair, outer = _hopf(box[:4]), box[8:11]
    values = list(box)
    for index, ratio in ((14, system.beta), (15, -system.alpha)):
        squared = sum((y+x*ratio).square() for x, y in zip(pair, outer))
        if squared.lo > 0:
            from_positions = squared.sqrt().reciprocal()
            low = max(box[index].lo, from_positions.lo)
            high = min(box[index].hi, from_positions.hi)
            if low > high:
                raise UnverifiedStep("The exterior reciprocal graph could not be enclosed.")
            values[index] = Interval(low, high, system.bits)
    return tuple(values)


def contract_physical_endpoint(system, box, angular_momentum):
    """Narrow the physical KS endpoint using its graph, gauge and conserved spin.

    At given positions each gauge or angular-momentum constraint is linear
    in the four inner and three outer momenta. Isolating any momentum with
    a sign-definite coefficient gives another enclosure for that component.
    These divisions remain optional at every step, including at a binary.
    """
    values = list(_contract_reciprocals(system, box))
    a, b, c, d = values[:4]
    zero = Interval.point(0, system.bits)
    momentum = values[4:8] + values[11:14]
    y0, y1, y2 = values[8:11]
    outer = ((zero, -y2, y1), (y2, zero, -y0), (-y1, y0, zero))
    constraints = [((-b, a, -d, c, zero, zero, zero), zero)]
    for generator, exterior, target in zip(_rotation_generators(values[:4]), outer, angular_momentum):
        constraints.append((tuple(x/2 for x in generator) + exterior, target))
    for coefficients, target in constraints:
        for i, coefficient in enumerate(coefficients):
            if coefficient.lo <= 0 <= coefficient.hi:
                continue
            other = sum(p*k for j, (p, k) in enumerate(zip(momentum, coefficients)) if i != j)
            bound = (target-other)*coefficient.reciprocal()
            low, high = max(momentum[i].lo, bound.lo), min(momentum[i].hi, bound.hi)
            if low > high:
                raise UnverifiedStep("The KS momentum constraints have empty intersection.")
            momentum[i] = Interval(low, high, system.bits)
    values[4:8], values[11:14] = momentum[:4], momentum[4:]
    return tuple(values)


@lru_cache(maxsize=32)
def _field_graph(system):
    graph = _Graph(system.bits)
    variables = tuple(graph.node("input", j) for j in range(17))
    u, w, y, p = variables[:4], variables[4:8], variables[8:11], variables[11:14]
    s1, s2 = variables[14:16]
    rho, x = _norm_squared(u), _hopf(u)
    d1 = tuple(outer+inner*system.beta for outer, inner in zip(y, x))
    d2 = tuple(outer-inner*system.alpha for outer, inner in zip(y, x))
    s1_cube, s2_cube = s1*s1*s1, s2*s2*s2
    potential_part = _divide(_norm_squared(p), 2*system.nu)-s1*system.c1-s2*system.c2-system.energy
    g1 = tuple(value*system.c1*s1_cube for value in d1)
    g2 = tuple(value*system.c2*s2_cube for value in d2)
    gx = tuple(a*system.beta-b*system.alpha for a, b in zip(g1, g2))
    gy = tuple(a+b for a, b in zip(g1, g2))
    half_dq = _half_dq(u)

    uprime = tuple(_divide(value, 4*system.mu) for value in w)
    wprime = tuple(-2*potential_part*value-2*rho*_dot(row, gx)
                   for value, row in zip(u, zip(*half_dq)))
    yprime = tuple(_divide(rho*value, system.nu) for value in p)
    pprime = tuple(-rho*value for value in gy)
    xprime = tuple(_divide(_dot(row, w), 2*system.mu) for row in half_dq)
    d1prime = tuple(dy+dx*system.beta for dy, dx in zip(yprime, xprime))
    d2prime = tuple(dy-dx*system.alpha for dy, dx in zip(yprime, xprime))
    fields = uprime+wprime+yprime+pprime+(-s1_cube*_dot(d1, d1prime),
                                         -s2_cube*_dot(d2, d2prime), rho)
    return tuple(graph.nodes), tuple(field.index for field in fields)


@lru_cache(maxsize=32)
def convolution_slots(system, order):
    """Exact coefficient pairs visited, including pairs skipped for zero operands."""
    nodes, _ = _field_graph(system)
    products = [node for node in nodes if node[0] == "mul"]
    # Degree zero uses Interval.square() directly for a square node.
    if not order:
        return 0
    return len(products)*order*(order+1)//2 - sum(n[1] == n[2] for n in products)


def spatial_coefficients(system, box, order):
    """Enclose the Taylor coefficients of the polynomial KS field."""
    system.validate_box(box)
    if not isinstance(order, int) or order < 0:
        raise ValueError("Require a nonnegative integer Taylor order.")
    nodes, outputs = _field_graph(system)
    state = [[interval] for interval in box]
    values = [[] for _ in nodes]
    zero = Interval.point(0, system.bits)
    for degree in range(order):
        for j, (operation, *arguments) in enumerate(nodes):
            first = arguments[0]
            if operation == "input":
                value = state[first][degree]
            elif operation == "constant":
                value = first if degree == 0 else zero
            elif operation == "add":
                value = values[first][degree]+values[arguments[1]][degree]
            elif operation in ("scale", "rational_scale"):
                value = values[first][degree]*arguments[1]
            elif operation == "mul":
                second = arguments[1]
                if degree == 0 and first == second:
                    value = values[first][0].square()
                else:
                    value = _convolution(values[first], values[second], degree, zero)
            else:
                raise RuntimeError("Unknown coefficient graph node.")
            values[j].append(value)
        for j, output in enumerate(outputs):
            state[j].append(values[output][degree]/(degree+1))
    return tuple(zip(*state))


@dataclass(frozen=True)
class SpatialStep:
    start_time: F
    step_size: F
    order: int
    initial_box: tuple[Interval, ...]
    tube: tuple[Interval, ...]
    picard_image: tuple[Interval, ...]
    endpoint_box: tuple[Interval, ...]
    third_separation_lower_bounds: tuple[F, F]
    coefficients: tuple[tuple[Interval, ...], ...] = field(repr=False, compare=False)
    remainder: tuple[Interval, ...] = field(repr=False, compare=False)

    @property
    def end_time(self):
        return self.start_time+self.step_size

    @property
    def end_box(self):
        return self.endpoint_box

    @property
    def remainder_width(self):
        """Largest width of the scaled remainder before the final dyadic rounding."""
        return abs(self.step_size)**(self.order+1)*max(v.width for v in self.remainder)

    def enclose_offsets(self, lower: Rational, upper: Rational) -> tuple[Interval, ...]:
        """Enclose the solution at every signed offset in a subinterval."""
        lower, upper = _rational(lower), _rational(upper)
        if not min(0, self.step_size) <= lower <= upper <= max(0, self.step_size):
            raise ValueError("Offsets must lie in the certified step.")
        bits = self.initial_box[0].bits
        offset = Interval.bounds(lower, upper, bits)
        # Monotonicity of the integer power on each half-axis means the
        # exact range is given by the two rational endpoints (and zero).
        degree = self.order+1
        extremes = lower**degree, upper**degree
        power = Interval.bounds(min(extremes), max(extremes), bits)
        result = []
        for j, last in enumerate(self.coefficients[-1]):
            value = last
            for row in reversed(self.coefficients[:-1]):
                value = value*offset+row[j]
            value += self.remainder[j]*power
            lo, hi = max(value.lo, self.tube[j].lo), min(value.hi, self.tube[j].hi)
            if lo > hi:
                raise UnverifiedStep("Inconsistent Taylor and Picard subinterval enclosures.")
            result.append(Interval(lo, hi, bits))
        return tuple(result)


def _picard_tube(system, box, dt, tube_iterations):
    def image_of(candidate):
        field = spatial_coefficients(system, candidate, 1)[1]
        return tuple(x+dt*f for x, f in zip(box, field))

    field = spatial_coefficients(system, box, 1)[1]
    displacement = tuple(dt*f for f in field)
    estimate = tuple(x+change for x, change in zip(box, displacement))
    tube = _inflate_hull(box, estimate)
    for _ in range(tube_iterations):
        if any(s.lo <= 0 for s in tube[14:16]):
            break
        image = image_of(tube)
        if all(b.interior_contains(p) for b, p in zip(tube, image)):
            return tube, image
        grown = _inflate_hull(tube, image)
        tube = tuple(b if b.interior_contains(p) else larger for b, p, larger in zip(tube, image, grown))

    # A single radius gives room to every component, even when its initial
    # derivative vanishes and coupling creates a nonzero displacement.
    radius = max(16, 2*max(max(-change.lo, change.hi) for change in displacement))
    tube = tuple(Interval(x.lo-radius, x.hi+radius, x.bits) for x in box)
    if any(s.lo <= 0 for s in tube[14:16]):
        raise UnverifiedStep("Exterior reciprocal distances are not positive in the KS tube.")
    image = image_of(tube)
    if not all(b.interior_contains(p) for b, p in zip(tube, image)):
        raise UnverifiedStep("Spatial regularized Picard inclusion was not verified.")
    return tube, image


def spatial_step(system, box, step_size: Rational, *, start_time: Rational = 0,
                 order=14, tube_iterations=10):
    """Prove a signed fictitious-time step for a box carrying a physical KS lift.

    Picard inclusion and interval Taylor remainder hold for every state in the
    box. The exterior separation bounds use the exact positive reciprocal
    graph on the physical solution. The selected pair may collide in the tube.
    """
    h, start = _rational(step_size), _rational(start_time)
    if h == 0 or not isinstance(order, int) or order < 1:
        raise ValueError("Require a nonzero step and positive integer Taylor order.")
    if not isinstance(tube_iterations, int) or tube_iterations < 1:
        raise ValueError("Require a positive number of tube iterations.")
    system.validate_box(box)
    box = tuple(box)
    dt = Interval.bounds(min(0, h), max(0, h), system.bits)
    tube, image = _picard_tube(system, box, dt, tube_iterations)
    coefficients = spatial_coefficients(system, box, order)
    remainder = spatial_coefficients(system, tube, order+1)[order+1]
    endpoint = []
    for component, last in enumerate(coefficients[order]):
        value = last
        for degree in range(order-1, -1, -1):
            value = value*h+coefficients[degree][component]
        value += remainder[component]*h**(order+1)
        lo, hi = max(value.lo, tube[component].lo), min(value.hi, tube[component].hi)
        if lo > hi:
            raise UnverifiedStep("Inconsistent spatial endpoint and tube enclosures.")
        endpoint.append(Interval(lo, hi, system.bits))
    separations = tuple(1/s.upper for s in tube[14:16])
    return SpatialStep(start, h, order, box, tube, image, tuple(endpoint), separations,
                       coefficients, remainder)
