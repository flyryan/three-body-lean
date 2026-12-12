"""Full planar Levi-Civita interval solver for arbitrary positive masses.

The eleven polynomial coordinates are (u1,u2,w1,w2,y1,y2,P1,P2,s1,s2,t).
Exact collision seeds and both fictitious-time directions are supported. The
collision-passage checker only certifies the explicitly initialized collision;
it does not infer a general planar collision from one coordinate changing sign.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from typing import Sequence

from .validated_three_body import Interval, Rational, UnverifiedStep, _convolution, _inflate_hull, _rational, reciprocal_sqrt


def _vector(vector):
    if len(vector) != 2:
        raise ValueError("A planar vector must contain two coordinates.")
    return tuple(_rational(x) for x in vector)


@dataclass(frozen=True)
class CollisionSeed:
    direction: tuple[F, F]
    scale_squared: F
    y: tuple[F, F]
    outer_momentum: tuple[F, F]
    energy: F


@dataclass(frozen=True)
class PlanarSystem:
    masses: tuple[F, F, F]
    gravitational_constant: F
    energy: Interval
    center_position: tuple[F, F] = (F(0), F(0))
    center_velocity: tuple[F, F] = (F(0), F(0))
    collision_seed: CollisionSeed | None = None

    def __post_init__(self):
        masses = tuple(_rational(mass) for mass in self.masses)
        gravity = _rational(self.gravitational_constant)
        if len(masses) != 3 or any(m <= 0 for m in masses) or gravity <= 0:
            raise ValueError("Require three positive masses and G>0.")
        if not isinstance(self.energy, Interval):
            raise TypeError("Energy must be an interval enclosure.")
        object.__setattr__(self, "masses", masses)
        object.__setattr__(self, "gravitational_constant", gravity)
        object.__setattr__(self, "center_position", _vector(self.center_position))
        object.__setattr__(self, "center_velocity", _vector(self.center_velocity))

    @property
    def bits(self):
        return self.energy.bits

    @property
    def pair_mass(self):
        return self.masses[0] + self.masses[1]

    @property
    def total_mass(self):
        return sum(self.masses)

    @property
    def mu(self):
        return self.masses[0] * self.masses[1] / self.pair_mass

    @property
    def nu(self):
        return self.pair_mass * self.masses[2] / self.total_mass

    @property
    def alpha(self):
        return self.masses[0] / self.pair_mass

    @property
    def beta(self):
        return self.masses[1] / self.pair_mass

    @property
    def kappa(self):
        return self.gravitational_constant * self.masses[0] * self.masses[1]

    @property
    def c1(self):
        return self.gravitational_constant * self.masses[0] * self.masses[2]

    @property
    def c2(self):
        return self.gravitational_constant * self.masses[1] * self.masses[2]

    def validate_box(self, box):
        if len(box) != 11 or any(not isinstance(x, Interval) or x.bits != self.bits for x in box):
            raise ValueError("Require eleven dyadic intervals at the system precision.")


def _shell(masses, gravitational_constant, bits, center_position=(0, 0), center_velocity=(0, 0)):
    return PlanarSystem(tuple(masses), gravitational_constant, Interval.point(0, bits),
                        center_position, center_velocity)


def _with_energy(shell, energy, seed=None):
    return PlanarSystem(shell.masses, shell.gravitational_constant, energy,
                        shell.center_position, shell.center_velocity, seed)


def regularized_initial_state(u, w, y, outer_momentum, *, masses=(1, 1, 1),
                              gravitational_constant=1, bits=128,
                              center_position=(0, 0), center_velocity=(0, 0)):
    """Initialize physical noncollision data from rational canonical LC vectors."""
    u, w, y, momentum = map(_vector, (u, w, y, outer_momentum))
    shell = _shell(masses, gravitational_constant, bits, center_position, center_velocity)
    rho = sum(value*value for value in u)
    if rho == 0:
        raise ValueError("Use collision_initial_state for u=0 and provide its energy.")
    x = (u[0]**2-u[1]**2, 2*u[0]*u[1])
    d1 = tuple(y[d]+shell.beta*x[d] for d in range(2))
    d2 = tuple(y[d]-shell.alpha*x[d] for d in range(2))
    s1 = reciprocal_sqrt(sum(value*value for value in d1), bits)
    s2 = reciprocal_sqrt(sum(value*value for value in d2), bits)
    rational_part = sum(value*value for value in w)/(8*shell.mu*rho)
    rational_part += sum(value*value for value in momentum)/(2*shell.nu) - shell.kappa/rho
    energy = Interval.point(rational_part, bits)-shell.c1*s1-shell.c2*s2
    box = tuple(Interval.point(value, bits) for value in u+w+y+momentum)
    box += (s1, s2, Interval.point(0, bits))
    return _with_energy(shell, energy), box


def collision_initial_state(w, y, outer_momentum, energy: Rational, *, masses=(1, 1, 1),
                            gravitational_constant=1, bits=128,
                            center_position=(0, 0), center_velocity=(0, 0)):
    """Initialize an exact isolated collision on K=0, requiring |w|²=8*mu*kappa.

    E is essential additional collision data: the term carrying E vanishes at
    u=0. Merely specifying u,w,y,P does not determine the postcollision energy.
    """
    w, y, momentum = map(_vector, (w, y, outer_momentum))
    energy = _rational(energy)
    shell = _shell(masses, gravitational_constant, bits, center_position, center_velocity)
    if sum(value*value for value in w) != 8*shell.mu*shell.kappa:
        raise ValueError("Collision momentum does not satisfy the exact energy-shell condition.")
    seed = CollisionSeed(w, F(1), y, momentum, energy)
    return _collision_state_from_seed(shell, seed)


def _sqrt_rational(value, bits):
    value = _rational(value)
    if value < 0:
        raise ValueError("Negative squared distance.")
    numerator = value.numerator << (2*bits)
    lo = isqrt(numerator//value.denominator)
    hi = lo + (lo*lo*value.denominator != numerator)
    return Interval(lo, hi, bits)


def _collision_state_from_seed(shell, seed):
    direction_norm = sum(value*value for value in seed.direction)
    if seed.scale_squared <= 0 or direction_norm*seed.scale_squared != 8*shell.mu*shell.kappa:
        raise ValueError("Invalid exact algebraic collision momentum normalization.")
    reciprocal = reciprocal_sqrt(sum(value*value for value in seed.y), shell.bits)
    scale = _sqrt_rational(seed.scale_squared, shell.bits)
    momentum = tuple(value*scale for value in seed.direction)
    zero = Interval.point(0, shell.bits)
    box = (zero, zero)+momentum+tuple(Interval.point(value, shell.bits) for value in seed.y+seed.outer_momentum)
    system = _with_energy(shell, Interval.point(seed.energy, shell.bits), seed)
    return system, box+(reciprocal, reciprocal, zero)


def collision_initial_state_from_direction(direction, y, outer_momentum, energy: Rational, *,
                                           masses=(1, 1, 1), gravitational_constant=1, bits=128,
                                           center_position=(0, 0), center_velocity=(0, 0)):
    """Initialize any positive rational masses from an exactly normalized direction.

    For nonzero rational d, define the exact algebraic momentum
    w=sqrt(8*mu*kappa/|d|²)*d. The retained direction and rational squared scale
    establish K=0 by construction, even when no rational w is available.
    """
    direction, y, momentum = map(_vector, (direction, y, outer_momentum))
    energy = _rational(energy)
    norm = sum(value*value for value in direction)
    if norm == 0:
        raise ValueError("Collision momentum direction must be nonzero.")
    shell = _shell(masses, gravitational_constant, bits, center_position, center_velocity)
    seed = CollisionSeed(direction, 8*shell.mu*shell.kappa/norm, y, momentum, energy)
    return _collision_state_from_seed(shell, seed)


def cartesian_initial_state(positions, velocities, *, masses=(1, 1, 1),
                            gravitational_constant=1, bits=128):
    """Map exact rational Cartesian data into a rigorous LC square-root chart.

    For x1>=0 use the chart with u1>0; otherwise use the chart with u2>0.
    Insufficient precision to bound the chosen denominator away from zero raises
    an error. All three initial collisions are rejected.
    """
    if len(positions) != 3 or len(velocities) != 3:
        raise ValueError("Require three planar positions and velocities.")
    q, v = tuple(map(_vector, positions)), tuple(map(_vector, velocities))
    shell = _shell(masses, gravitational_constant, bits)
    center_position = tuple(sum(shell.masses[j]*q[j][d] for j in range(3))/shell.total_mass for d in range(2))
    center_velocity = tuple(sum(shell.masses[j]*v[j][d] for j in range(3))/shell.total_mass for d in range(2))
    shell = _shell(masses, gravitational_constant, bits, center_position, center_velocity)
    x = tuple(q[1][d]-q[0][d] for d in range(2))
    relative_velocity = tuple(v[1][d]-v[0][d] for d in range(2))
    y = tuple(q[2][d]-shell.alpha*q[0][d]-shell.beta*q[1][d] for d in range(2))
    outer_velocity = tuple(v[2][d]-shell.alpha*v[0][d]-shell.beta*v[1][d] for d in range(2))
    d2 = sum(value*value for value in x)
    if d2 == 0:
        raise ValueError("Cartesian input contains a pair collision.")
    radius = _sqrt_rational(d2, bits)
    if x[0] >= 0:
        u1 = ((radius+x[0])/2).sqrt()
        u2 = u1.reciprocal()*(x[1]/2)
    else:
        u2 = ((radius-x[0])/2).sqrt()
        u1 = u2.reciprocal()*(x[1]/2)
    relative_momentum = tuple(shell.mu*value for value in relative_velocity)
    w1 = 2*(u1*relative_momentum[0]+u2*relative_momentum[1])
    w2 = 2*(-u2*relative_momentum[0]+u1*relative_momentum[1])
    momentum = tuple(shell.nu*value for value in outer_velocity)
    s1 = reciprocal_sqrt(sum((q[2][d]-q[0][d])**2 for d in range(2)), bits)
    s2 = reciprocal_sqrt(sum((q[2][d]-q[1][d])**2 for d in range(2)), bits)
    kinetic = shell.mu*sum(value*value for value in relative_velocity)/2
    kinetic += shell.nu*sum(value*value for value in outer_velocity)/2
    energy = Interval.point(kinetic, bits)-shell.kappa*reciprocal_sqrt(d2, bits)-shell.c1*s1-shell.c2*s2
    box = (u1, u2, w1, w2)+tuple(Interval.point(value, bits) for value in y+momentum)
    return _with_energy(shell, energy), box+(s1, s2, Interval.point(0, bits))


class _Expression:
    def __init__(self, graph, index):
        self.graph, self.index = graph, index

    def __add__(self, other):
        other = self.graph.coerce(other)
        return self.graph.node("add", self.index, other.index)

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-self.graph.coerce(other))

    def __rsub__(self, other):
        return self.graph.coerce(other) + (-self)

    def __mul__(self, other):
        if not isinstance(other, _Expression):
            coefficient = other if isinstance(other, Interval) else Interval.point(other, self.graph.bits)
            return self.graph.node("scale", self.index, coefficient)
        return self.graph.node("mul", self.index, other.index)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        # Preserve an exact rational scalar; conversion to an interval is still
        # outward and therefore harmless, but exact scalar division is tighter.
        return self.graph.node("rational_scale", self.index, 1/_rational(scalar))


class _Graph:
    def __init__(self, bits):
        self.bits, self.nodes, self.lookup = bits, [], {}

    def node(self, operation, *arguments):
        key = (operation,)+arguments
        if key not in self.lookup:
            self.lookup[key] = len(self.nodes)
            self.nodes.append(key)
        return _Expression(self, self.lookup[key])

    def coerce(self, value):
        if isinstance(value, _Expression):
            if value.graph is not self:
                raise ValueError("Mixed coefficient graphs.")
            return value
        interval = value if isinstance(value, Interval) else Interval.point(value, self.bits)
        return self.node("constant", interval)


@lru_cache(maxsize=32)
def _field_graph(system):
    graph = _Graph(system.bits)
    u1, u2, w1, w2, y1, y2, p1, p2, s1, s2, _ = [graph.node("input", j) for j in range(11)]
    rho = u1*u1+u2*u2
    x1, x2 = u1*u1-u2*u2, 2*u1*u2
    d1 = (y1+system.beta*x1, y2+system.beta*x2)
    d2 = (y1-system.alpha*x1, y2-system.alpha*x2)
    s1cube, s2cube = s1*s1*s1, s2*s2*s2
    potential_part = (p1*p1+p2*p2)/(2*system.nu)-system.c1*s1-system.c2*s2-system.energy
    gx = tuple(system.beta*system.c1*d1[d]*s1cube-system.alpha*system.c2*d2[d]*s2cube for d in range(2))
    gy = tuple(system.c1*d1[d]*s1cube+system.c2*d2[d]*s2cube for d in range(2))
    ltgx = (u1*gx[0]+u2*gx[1], -u2*gx[0]+u1*gx[1])
    yprime = (rho*p1/system.nu, rho*p2/system.nu)
    lw = (u1*w1-u2*w2, u2*w1+u1*w2)
    d1prime = tuple(yprime[d]+system.beta*lw[d]/(2*system.mu) for d in range(2))
    d2prime = tuple(yprime[d]-system.alpha*lw[d]/(2*system.mu) for d in range(2))
    fields = (
        w1/(4*system.mu), w2/(4*system.mu),
        -2*potential_part*u1-2*rho*ltgx[0], -2*potential_part*u2-2*rho*ltgx[1],
        *yprime, -rho*gy[0], -rho*gy[1],
        -s1cube*(d1[0]*d1prime[0]+d1[1]*d1prime[1]),
        -s2cube*(d2[0]*d2prime[0]+d2[1]*d2prime[1]), rho,
    )
    return tuple(graph.nodes), tuple(field.index for field in fields)


def planar_coefficients(system, box, order):
    """Enclose divided Lie derivatives using an acyclic polynomial product graph."""
    system.validate_box(box)
    if not isinstance(order, int) or order < 0:
        raise ValueError("Require a nonnegative integer Taylor order.")
    state = [[interval] for interval in box]
    nodes, outputs = _field_graph(system)
    values = [[] for _ in nodes]
    zero = Interval.point(0, system.bits)
    for k in range(order):
        for j, (operation, *arguments) in enumerate(nodes):
            if operation == "input":
                value = state[arguments[0]][k]
            elif operation == "constant":
                value = arguments[0] if k == 0 else zero
            elif operation == "add":
                value = values[arguments[0]][k]+values[arguments[1]][k]
            elif operation == "mul":
                value = _convolution(values[arguments[0]], values[arguments[1]], k, zero)
            elif operation in ("scale", "rational_scale"):
                value = values[arguments[0]][k]*arguments[1]
            else:
                raise RuntimeError("Unknown coefficient graph node.")
            values[j].append(value)
        for j, output in enumerate(outputs):
            state[j].append(values[output][k]/(k+1))
    return tuple(tuple(component[k] for component in state) for k in range(order+1))


def hamiltonian_interval(system, box):
    system.validate_box(box)
    u1, u2, w1, w2, _, _, p1, p2, s1, s2, _ = box
    return (w1.square()+w2.square())/(8*system.mu)-system.kappa+(u1.square()+u2.square())*(
        (p1.square()+p2.square())/(2*system.nu)-system.c1*s1-system.c2*s2-system.energy)


def angular_momentum_interval(system, box):
    """Enclose conserved angular momentum about the center of mass.

    About a fixed origin, add M*(center_position cross center_velocity).
    """
    system.validate_box(box)
    u1, u2, w1, w2, y1, y2, p1, p2, _, _, _ = box
    return (u1*w2-u2*w1)/2+y1*p2-y2*p1


@dataclass(frozen=True)
class PlanarStep:
    start_time: F
    step_size: F
    order: int
    initial_box: tuple[Interval, ...]
    tube: tuple[Interval, ...]
    picard_image: tuple[Interval, ...]
    endpoint_box: tuple[Interval, ...]
    third_separation_lower_bounds: tuple[F, F]

    @property
    def end_time(self):
        return self.start_time+self.step_size


def planar_step(system, box, step_size: Rational, *, start_time: Rational = 0, order=14, tube_iterations=10):
    """Certify one positive or negative fictitious-time step."""
    h, start = _rational(step_size), _rational(start_time)
    if h == 0 or not isinstance(order, int) or order < 1:
        raise ValueError("Require nonzero rational step size and positive integer order.")
    if not isinstance(tube_iterations, int) or tube_iterations < 1:
        raise ValueError("Require a positive number of tube iterations.")
    system.validate_box(box)
    box = tuple(box)
    time_interval = Interval.bounds(min(0, h), max(0, h), system.bits)
    field = planar_coefficients(system, box, 1)[1]
    estimate = tuple(x+time_interval*f for x, f in zip(box, field))
    tube = _inflate_hull(box, estimate)
    for _ in range(tube_iterations):
        if any(s.lo <= 0 for s in tube[8:10]):
            raise UnverifiedStep("Exterior reciprocal distances are not positive in the tube.")
        field = planar_coefficients(system, tube, 1)[1]
        image = tuple(x+time_interval*f for x, f in zip(box, field))
        if all(b.interior_contains(p) for b, p in zip(tube, image)):
            break
        grown = _inflate_hull(tube, image)
        tube = tuple(b if b.interior_contains(p) else larger for b, p, larger in zip(tube, image, grown))
    else:
        raise UnverifiedStep("Planar regularized Picard inclusion was not verified.")
    coefficients = planar_coefficients(system, box, order)
    remainder = planar_coefficients(system, tube, order+1)[order+1]
    endpoint = []
    for component in range(11):
        value = coefficients[order][component]
        for k in range(order-1, -1, -1):
            value = value*h+coefficients[k][component]
        value += remainder[component]*h**(order+1)
        lo, hi = max(value.lo, tube[component].lo), min(value.hi, tube[component].hi)
        if lo > hi:
            raise UnverifiedStep("Inconsistent planar endpoint and tube enclosures.")
        endpoint.append(Interval(lo, hi, system.bits))
    separations = tuple(1/s.upper for s in tube[8:10])
    return PlanarStep(start, h, order, box, tube, image, tuple(endpoint), separations)


@dataclass(frozen=True)
class PlanarTrajectory:
    system: PlanarSystem
    times: tuple[F, ...]
    boxes: tuple[tuple[Interval, ...], ...]
    steps: tuple[PlanarStep, ...]

    @property
    def minimum_third_separation(self):
        if not self.steps:
            return min(1/s.upper for s in self.boxes[0][8:10])
        return min(bound for step in self.steps for bound in step.third_separation_lower_bounds)


def integrate_planar(system, initial_box, end_time: Rational, *, step_size: Rational = F(1, 1000),
                     order=14, max_halvings=20, max_steps=10000):
    """Integrate from tau=0 to either signed end_time; physical time is component10.

    Use one of the module's physical initializers. For arbitrary supplied boxes,
    only the polynomial enclosure is assured, not the Newtonian interpretation.
    """
    target, nominal_h = _rational(end_time), _rational(step_size)
    if nominal_h <= 0 or not isinstance(order, int) or order < 1:
        raise ValueError("Require positive nominal step size and positive integer order.")
    if not isinstance(max_halvings, int) or max_halvings < 0 or not isinstance(max_steps, int) or max_steps < 1:
        raise ValueError("Invalid adaptation limits.")
    system.validate_box(initial_box)
    direction = 1 if target >= 0 else -1
    box = tuple(initial_box)
    times, boxes, steps = [F(0)], [box], []
    while direction*(target-times[-1]) > 0:
        if len(steps) >= max_steps:
            raise UnverifiedStep("Maximum number of planar certified steps exceeded.")
        h = direction*min(nominal_h, abs(target-times[-1]))
        last_error = None
        for _ in range(max_halvings+1):
            try:
                step = planar_step(system, box, h, start_time=times[-1], order=order)
                break
            except UnverifiedStep as error:
                last_error = error
                h /= 2
        else:
            raise UnverifiedStep(f"Cannot certify planar step at {times[-1]}: {last_error}")
        steps.append(step)
        times.append(step.end_time)
        box = step.endpoint_box
        boxes.append(box)
    return PlanarTrajectory(system, tuple(times), tuple(boxes), tuple(steps))


@dataclass(frozen=True)
class CartesianState:
    positions: tuple[tuple[Interval, Interval], ...]
    velocities: tuple[tuple[Interval, Interval], ...]
    physical_time: Interval
    pair_separation: Interval


def reconstruct_cartesian(system, box):
    """Reconstruct finite Newtonian states only when the box excludes u=(0,0)."""
    system.validate_box(box)
    u1, u2, w1, w2, y1, y2, p1, p2, _, _, physical_time = box
    rho = u1.square()+u2.square()
    if rho.lo <= 0:
        raise ValueError("Finite Cartesian velocity reconstruction requires rho>0.")
    inverse_rho = rho.reciprocal()
    x = (u1.square()-u2.square(), 2*u1*u2)
    relative_velocity = ((u1*w1-u2*w2)*inverse_rho/(2*system.mu),
                         (u2*w1+u1*w2)*inverse_rho/(2*system.mu))
    y, outer_velocity = (y1, y2), (p1/system.nu, p2/system.nu)
    center = tuple(Interval.point(system.center_position[d], system.bits)+system.center_velocity[d]*physical_time for d in range(2))
    pair_center = tuple(center[d]-system.masses[2]*y[d]/system.total_mass for d in range(2))
    pair_velocity = tuple(Interval.point(system.center_velocity[d], system.bits)-system.masses[2]*outer_velocity[d]/system.total_mass for d in range(2))
    positions = (
        tuple(pair_center[d]-system.beta*x[d] for d in range(2)),
        tuple(pair_center[d]+system.alpha*x[d] for d in range(2)),
        tuple(center[d]+system.pair_mass*y[d]/system.total_mass for d in range(2)),
    )
    velocities = (
        tuple(pair_velocity[d]-system.beta*relative_velocity[d] for d in range(2)),
        tuple(pair_velocity[d]+system.alpha*relative_velocity[d] for d in range(2)),
        tuple(Interval.point(system.center_velocity[d], system.bits)+system.pair_mass*outer_velocity[d]/system.total_mass for d in range(2)),
    )
    return CartesianState(positions, velocities, physical_time, rho)


@dataclass(frozen=True)
class SeededCollisionPassage:
    collision_fictitious_time: F
    collision_physical_time: F
    regularized_component: int
    signed_speed_lower: F
    third_separation_lower: F
    angular_momentum: F  # About the center of mass, not an arbitrary fixed origin.
    incoming_physical_time: Interval
    outgoing_physical_time: Interval


def certify_seeded_collision_passage(incoming, outgoing):
    """Certify the exact initialized collision and its two noncollision branches.

    This is not a generic collision-event detector. Exact seed provenance, K=0,
    and one uniformly signed regularized velocity component establish that the
    seed is the only collision on these two short certified branches.
    """
    system = incoming.system
    seed = system.collision_seed
    if seed is None or outgoing.system != system:
        raise UnverifiedStep("Both trajectories must share an exact collision seed.")
    rebuilt_system, rebuilt_box = _collision_state_from_seed(system, seed)
    if rebuilt_system != system or incoming.boxes[0] != rebuilt_box or outgoing.boxes[0] != rebuilt_box:
        raise UnverifiedStep("Collision seed provenance does not match both initial boxes.")
    if not incoming.steps or not outgoing.steps or incoming.times[-1] >= 0 or outgoing.times[-1] <= 0:
        raise UnverifiedStep("Require negative and positive fictitious-time branches.")
    all_steps = incoming.steps+outgoing.steps
    for component in range(2):
        direction = 1 if seed.direction[component] > 0 else -1
        bounds = [(step.tube[2+component].lower if direction == 1 else -step.tube[2+component].upper)/(4*system.mu)
                  for step in all_steps]
        if min(bounds) > 0:
            break
    else:
        raise UnverifiedStep("No regularized velocity component has a certified fixed sign.")
    before = reconstruct_cartesian(system, incoming.boxes[-1])
    after = reconstruct_cartesian(system, outgoing.boxes[-1])
    if before.physical_time.upper >= 0 or after.physical_time.lower <= 0:
        raise UnverifiedStep("Physical clocks do not strictly bracket the seeded collision.")
    angular_momentum = seed.y[0]*seed.outer_momentum[1]-seed.y[1]*seed.outer_momentum[0]
    return SeededCollisionPassage(F(0), F(0), component, min(bounds),
        min(incoming.minimum_third_separation, outgoing.minimum_third_separation), angular_momentum,
        before.physical_time, after.physical_time)
