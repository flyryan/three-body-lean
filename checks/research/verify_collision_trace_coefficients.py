#!/usr/bin/env python3
"""Check the binary-collision inertia coefficients in exact rational arithmetic.

Run from the repository with python checks/run.py size.
The direct KS Taylor calculation does not use the radial energy recurrence or
its directional transfer factors. Those give the independent expected values.
"""

from sympy.polys.domains import QQ
from sympy.polys.rings import ring


POLYNOMIALS, z = ring("z", QQ)
M1, M2, M3, GRAVITY = map(QQ, (1, 2, 4, 2))
PAIR_MASS = M1 + M2
MU = M1 * M2 / PAIR_MASS
NU = PAIR_MASS * M3 / (PAIR_MASS + M3)
ALPHA, BETA = M1 / PAIR_MASS, M2 / PAIR_MASS
KAPPA = GRAVITY * M1 * M2
C1, C2 = GRAVITY * M1 * M3, GRAVITY * M2 * M3
OUTER_COUPLING = C1 + C2
ENERGY = QQ(1, 5)
OUTER_POSITION = (3, 0, 4)
OUTER_VELOCITY = (1, 2, 0)
OUTER_DISTANCE = QQ(5)
RADIUS_CUSP = QQ(3)


def coefficient(polynomial, degree):
    return polynomial.get((degree,), QQ.zero)


def truncate(polynomial, degree):
    return POLYNOMIALS.from_dict({
        monomial: value for monomial, value in polynomial.items()
        if monomial[0] <= degree
    })


def compose(polynomial, argument, degree):
    """Compose truncated series by Horner's method, with argument(0) = 0."""
    value = POLYNOMIALS.zero
    for power in range(degree, -1, -1):
        value = truncate(value * argument, degree) + coefficient(polynomial, power)
    return value


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def scale(factor, vector):
    return tuple(factor * value for value in vector)


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def hopf(u):
    a, b, c, d = u
    return (2 * (a * c + b * d), 2 * (b * c - a * d), a**2 + b**2 - c**2 - d**2)


def hopf_jacobian(u):
    a, b, c, d = u
    return (
        (2*c, 2*d, 2*a, 2*b),
        (-2*d, 2*c, 2*b, -2*a),
        (2*a, 2*b, -2*c, -2*d),
    )


def ks_field(state):
    u, w, y, outer_momentum, reciprocal1, reciprocal2, _ = state
    x = hopf(u)
    jacobian = hopf_jacobian(u)
    rho = dot(u, u)
    d1, d2 = add(y, scale(BETA, x)), add(y, scale(-ALPHA, x))
    g1 = scale(C1 * reciprocal1**3, d1)
    g2 = scale(C2 * reciprocal2**3, d2)
    gradient_x = add(scale(BETA, g1), scale(-ALPHA, g2))
    gradient_y = add(g1, g2)
    outer_energy = (dot(outer_momentum, outer_momentum) / (2 * NU)
                    - C1 * reciprocal1 - C2 * reciprocal2 - ENERGY)
    u_prime = scale(1 / (4 * MU), w)
    pair_force = tuple(-rho * dot(column, gradient_x) for column in zip(*jacobian))
    w_prime = add(scale(-2 * outer_energy, u), pair_force)
    x_prime = tuple(dot(row, u_prime) for row in jacobian)
    y_prime = scale(rho / NU, outer_momentum)
    d1_prime = add(y_prime, scale(BETA, x_prime))
    d2_prime = add(y_prime, scale(-ALPHA, x_prime))
    return (
        u_prime, w_prime, y_prime, scale(-rho, gradient_y),
        -reciprocal1**3 * dot(d1, d1_prime),
        -reciprocal2**3 * dot(d2, d2_prime),
        rho,
    )


def ks_taylor(initial_u_prime, order):
    u = (POLYNOMIALS.zero,) * 4
    w = tuple(map(POLYNOMIALS, scale(4 * MU, initial_u_prime)))
    y = tuple(map(POLYNOMIALS, OUTER_POSITION))
    outer_momentum = tuple(map(POLYNOMIALS, scale(NU, OUTER_VELOCITY)))
    reciprocal = POLYNOMIALS(1 / OUTER_DISTANCE)
    state = (u, w, y, outer_momentum, reciprocal, reciprocal, POLYNOMIALS.zero)
    for degree in range(order):
        field = ks_field(state)

        def advance(value, derivative):
            return value + coefficient(derivative, degree) * z**(degree + 1) / (degree + 1)

        vectors = tuple(
            tuple(advance(value, derivative) for value, derivative in zip(vector, vector_prime))
            for vector, vector_prime in zip(state[:4], field[:4])
        )
        scalars = tuple(advance(value, derivative)
                        for value, derivative in zip(state[4:], field[4:]))
        state = (*vectors, *scalars)
    return state


def check_ks_constraints(state, order):
    u, w, y, p, reciprocal1, reciprocal2, _ = state
    x = hopf(u)
    d1, d2 = add(y, scale(BETA, x)), add(y, scale(-ALPHA, x))
    energy_offset = dot(p, p) / (2 * NU) - C1 * reciprocal1 - C2 * reciprocal2 - ENERGY
    hamiltonian = dot(w, w) / (8 * MU) - KAPPA + dot(u, u) * energy_offset
    a, b, c, d = u
    assert not truncate(hamiltonian, order)
    assert not truncate(dot(w, (-b, a, -d, c)), order)
    assert not truncate(reciprocal1**2 * dot(d1, d1) - 1, order)
    assert not truncate(reciprocal2**2 * dot(d2, d2) - 1, order)


def inertia_series(initial_u_prime):
    """Return coefficients through degree 14 in s = cbrt(t - t_c)."""
    order = 14
    state = ks_taylor(initial_u_prime, order + 2)
    check_ks_constraints(state, order + 2)
    u, _, y, _, _, _, physical_time = state
    assert truncate(physical_time, 3) == z**3
    fictitious_time = z
    for degree in range(2, order + 1):
        composed_clock = compose(physical_time, fictitious_time, degree + 2)
        fictitious_time -= coefficient(composed_clock, degree + 2) * z**degree / 3
    assert compose(physical_time, fictitious_time, order + 2) == z**3
    inertia = MU * dot(u, u)**2 + NU * dot(y, y)
    return compose(inertia, fictitious_time, order)


def curvature_coefficient(inertia, degree):
    """Convert one inertia coefficient to a physical second derivative."""
    power = degree + 6
    return QQ(power * (power - 3), 9) * coefficient(inertia, power)


def energy_offset_at_collision():
    return NU * dot(OUTER_VELOCITY, OUTER_VELOCITY) / 2 - OUTER_COUPLING / OUTER_DISTANCE - ENERGY


def radial_baseline(quadrupole, degree):
    """Coefficient of F_b from the radial recurrence in the research note."""
    h = POLYNOMIALS.one
    offset = energy_offset_at_collision()
    for power in range(1, degree + 3):
        energy = offset + quadrupole * RADIUS_CUSP**2 * z**4 * h**2
        residual = h * (2*h + z*h.diff(z))**2 + 18*h*z**2*energy / (MU * RADIUS_CUSP**2) - 4
        h -= coefficient(residual, power) * z**power / (4 * (power + 3))
    inverse_h = POLYNOMIALS.one
    for power in range(1, degree + 3):
        inverse_h -= coefficient(inverse_h * h, power) * z**power

    yv = dot(OUTER_POSITION, OUTER_VELOCITY)
    speed_squared = dot(OUTER_VELOCITY, OUTER_VELOCITY)
    squared_radius_second = speed_squared - OUTER_COUPLING / (NU * OUTER_DISTANCE)
    outer_terms = {
        0: 2 * OUTER_COUPLING / OUTER_DISTANCE,
        3: -2 * OUTER_COUPLING * yv / OUTER_DISTANCE**3,
        6: OUTER_COUPLING * (3*yv**2 / OUTER_DISTANCE**5
                            - squared_radius_second / OUTER_DISTANCE**3),
    }
    return (
        2 * KAPPA * coefficient(inverse_h, degree + 2) / RADIUS_CUSP
        - 2 * quadrupole * RADIUS_CUSP**2 * coefficient(h*h, degree - 4)
        + outer_terms.get(degree, 0) + (4 * ENERGY if degree == 0 else 0)
    )


def compare_observations(inertia, direction):
    e = scale(1 / OUTER_DISTANCE, OUTER_POSITION)
    chi = dot(e, direction)
    a = RADIUS_CUSP
    tide = GRAVITY * M3 * MU
    quadrupole = -tide * (3*chi**2 - 1) / (2 * OUTER_DISTANCE**3)
    octupole = -tide * (ALPHA - BETA) * (5*chi**3 - 3*chi) / (2 * OUTER_DISTANCE**4)
    quadrupole_rate = -tide * (
        6*chi * dot(direction, OUTER_VELOCITY)
        + (3 - 15*chi**2) * dot(e, OUTER_VELOCITY)
    ) / (2 * OUTER_DISTANCE**4)
    fourth_tide = -GRAVITY * M3 * (M1*BETA**4 + M2*ALPHA**4) * (
        35*chi**4 - 30*chi**2 + 3
    ) / (8 * OUTER_DISTANCE**5)
    offset = energy_offset_at_collision()
    scaled_offset = a * offset / KAPPA
    scaled_quadrupole = a**3 * quadrupole / KAPPA
    scaled_octupole = a**4 * octupole / KAPPA
    scaled_fourth_tide = a**5 * fourth_tide / KAPPA
    eighth_curvature = QQ(8, 2559375) * KAPPA / a * (
        -590625 * scaled_fourth_tide
        + 393750 * scaled_octupole * scaled_offset
        + 5500 * scaled_quadrupole * scaled_offset**2
        + 1213 * scaled_offset**5
    )
    constant_curvature = (4 * ENERGY + 2 * OUTER_COUPLING / OUTER_DISTANCE
                          + 2 * energy_offset_at_collision() / 5)

    def q(degree):
        return curvature_coefficient(inertia, degree)

    checks = (
        ("c_0", coefficient(inertia, 0), NU * dot(OUTER_POSITION, OUTER_POSITION)),
        ("c_3", coefficient(inertia, 3), 2 * NU * dot(OUTER_POSITION, OUTER_VELOCITY)),
        ("q_-2", q(-2), 2 * KAPPA / a),
        ("q_0", q(0), constant_curvature),
        ("q_2", q(2), 4 * a * offset**2 / (35 * KAPPA)),
        ("q_4 - F_0[4]", q(4) - radial_baseline(QQ.zero, 4), -QQ(16, 9) * a**2 * quadrupole),
        ("q_6 - F_B0[6]", q(6) - radial_baseline(quadrupole, 6), -QQ(20, 11) * a**3 * octupole),
        ("q_7", q(7), -QQ(40, 21) * a**2 * quadrupole_rate),
        ("q_8", q(8), eighth_curvature),
    )
    for label, actual, expected in checks:
        assert actual == expected, f"{label}: got {actual}, expected {expected}"
    return checks


def main():
    if not __debug__:
        raise SystemExit("Checks require Python assertions.")
    first_seed = (1, 1, 1, 0)
    second_seed = (1, -1, 1, 0)
    first_direction = scale(QQ(1, dot(first_seed, first_seed)), hopf(first_seed))
    second_direction = scale(QQ(1, dot(second_seed, second_seed)), hopf(second_seed))
    assert dot(OUTER_POSITION, first_direction) == dot(OUTER_POSITION, second_direction)
    assert dot(OUTER_VELOCITY, first_direction) != dot(OUTER_VELOCITY, second_direction)
    first_inertia = inertia_series(first_seed)
    second_inertia = inertia_series(second_seed)
    for label, actual, _ in compare_observations(first_inertia, first_direction):
        print(f"{label} = {actual}")
    compare_observations(second_inertia, second_direction)
    assert truncate(first_inertia, 12) == truncate(second_inertia, 12)
    first_directional_coefficient = coefficient(first_inertia, 13)
    second_directional_coefficient = coefficient(second_inertia, 13)
    assert first_directional_coefficient != second_directional_coefficient
    print("PASS: KS constraints and all nine inertia observations agree for both spatial seeds.")
    print("PASS: The two inertia series agree through degree 12 and differ at degree 13 "
          f"({first_directional_coefficient} versus {second_directional_coefficient}).")


if __name__ == "__main__":
    main()
