"""Check the shared-coefficient and comparison budgets without integrating an orbit."""

from equations import require
from flint import arb
from plan import forecast


def depth(n):
    return max(1, n.bit_length())


def pair(n, k, answer_at_k):
    """Directly simulate the comparison at the uncertain grid point both ways."""
    lo, hi = 0, n
    calls = 0
    for _ in range(depth(n)):
        mid = (lo + hi) // 2
        calls += 1
        if mid < k or (mid == k and answer_at_k):
            lo = mid
        else:
            hi = mid
    return (min(lo, n), min(lo + 1, n)), calls


def check_pair(n, k):
    for answer in (False, True):
        indices, calls = pair(n, k, answer)
        require(k in indices and len(indices) == 2, "missing grid point")
        require(all(0 <= j <= n for j in indices), "index outside grid")
        require(calls == depth(n), "wrong number of comparisons")


def ops(n):
    """One pass through degree n for the instruction counts checked by Lean at runtime."""
    triangle = n * (n + 1) // 2
    products = 496 * triangle + 78 * n
    additions = 496 * triangle + (313 + 26) * n
    require(products + additions == 496 * n * (n + 1) + 417 * n, "arithmetic count")
    return products, additions


def figures(p):
    work = 2 * (p.steps + 1) * p.terms
    require(p.cap == work * p.trials, "relation to exhaustive bound")
    return {
        "two directions": work,
        "one direction": work // 2,
        "ratio of coefficient budgets": p.trials,
        "center comparisons": depth(p.steps),
        "comparisons within a center": depth(p.nodes),
        "comparisons per query": depth(p.steps) + 2 * depth(p.nodes),
        "scalar ops for one sweep per table": 2 * (p.steps + 1) * sum(ops(p.terms - 1)),
    }


def main():
    for n in range(257):
        for k in range(n + 1):
            check_pair(n, k)
        products = sum(496 * (j + 1) + 78 for j in range(n))
        additions = sum(496 * (j + 1) + 339 for j in range(n))
        require(ops(n) == (products, additions), "column sums")
    require(ops(8) == (18480, 20568), "eight-degree example")
    require(20 * sum(ops(90)) == 81995400, "twenty sets of 91 terms")
    p = forecast(20000)
    q = forecast(32000)
    require(p == q and figures(p) == figures(q), "different precision results")
    for n in (p.steps, p.nodes):
        # The search never allocates arrays of these sizes in this check.
        for k in (0, 1, n // 2, n - 1, n):
            check_pair(n, k)
    for key, n in figures(p).items():
        print(key, n if n < 10**12 else arb(n).str(16))
    print("All shared budget checks passed. No trajectory was computed.")


if __name__ == "__main__":
    main()
