"""Check the four-summand example and its comparison with grouped layers.

Run with Python 3.12, without optimization. All checks use exact arithmetic.
The general sumset inequality is proved in the accompanying note.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod


K = frozenset({1, 2, 3, 4})
T = Fraction(625, 63)


def blocks(indices):
    """All nonempty subsets in a fixed order."""
    for size in range(1, len(indices) + 1):
        yield from map(frozenset, combinations(sorted(indices), size))


def span(generators):
    """Enumerate a linear span in F_5^r, allowing dependent generators."""
    columns = list(zip(*generators, strict=True))
    return {
        tuple(sum(a * x for a, x in zip(coeffs, col, strict=True)) % 5
              for col in columns)
        for coeffs in product(range(5), repeat=len(generators))
    }


def factor_counts(dim, vectors):
    """Count C_r and C_r + (V x {0}) in F_5^r x Z/6Z by set addition."""
    space = set(product(range(5), repeat=dim))
    base = {(x, 0) for x in space} | {((0,) * dim, label) for label in range(1, 6)}
    # Every shift has label zero.
    expanded = {
        (tuple((x + y) % 5 for x, y in zip(u, v, strict=True)), label)
        for u, label in base
        for v in vectors
    }
    assert len(expanded) == 5**dim + 5 * len(vectors)
    return len(base), len(expanded)


def growth_ratios():
    """The two labelled factors can be counted separately by Cartesianity."""
    lines = {1: (0, 0), 2: (1, 0), 3: (0, 1), 4: (1, 1)}
    basis = {i: tuple(int(i == j) for j in sorted(K)) for i in K}
    ratios = {}
    for block in blocks(K):
        v2 = span([lines[i] for i in block])
        v4 = span([basis[i] for i in block])
        assert len(v2) == 5 ** min(2, len(block - {1}))
        assert len(v4) == 5 ** len(block)
        a2, c2 = factor_counts(2, v2)
        a4, c4 = factor_counts(4, v4)
        ratio = Fraction(5 * c2 * c4, a2 * a4)
        if len(block) == 1:
            assert ratio > 5
        elif len(block) == 2:
            assert ratio == (T if 1 in block else 3 * T)
        else:
            assert ratio == (5 * T if len(block) == 3 else 15 * T)
        ratios[block] = ratio
    assert len(ratios) == 15
    return ratios


def groupings(indices):
    """Generate each set partition once by inserting the least index."""
    if not indices:
        yield ()
        return
    first = frozenset({min(indices)})
    for rest in groupings(indices - first):
        yield (first,) + rest
        for i, group in enumerate(rest):
            yield rest[:i] + (group | first,) + rest[i + 1:]


def layers(groups):
    """Return the unions of each layer and their common coverage number."""
    for size in range(1, len(groups) + 1):
        unions = [frozenset.union(*part) for part in combinations(groups, size)]
        yield unions, comb(len(groups) - 1, size - 1)


def check_grouped_bounds(ratios):
    partitions = list(groupings(K))
    assert len(set(map(frozenset, partitions))) == len(partitions) == 15
    count = 0
    for groups in partitions:
        assert frozenset.union(*groups) == K and sum(map(len, groups)) == 4
        for unions, degree in layers(groups):
            assert all(sum(i in block for block in unions) == degree for i in K)
            # Raise both bounds to the layer's coverage number.
            value = prod(ratios[block] for block in unions)
            assert value >= (15 * T) ** degree
            assert (value == (15 * T) ** degree) == (unions == [K])
            count += 1
    assert count == 37
    print(f"15 groupings, {count} layers. Minimum bound = {15 * T}")


def det(columns):
    """Determinant of a square matrix given by its columns, of order at most 4."""
    total = 0
    for p in permutations(range(len(columns))):
        inversions = sum(a > b for a, b in combinations(p, 2))
        total += (-1) ** inversions * prod(col[i] for col, i in zip(columns, p))
    return total


def check_small_cases():
    # The incidence matrix has full row rank (singleton columns). At a vertex
    # the positive columns are independent and can be extended to a basis.
    for n, expected in [(1, 1), (2, 2), (3, 6)]:
        indices = range(1, n + 1)
        ground = frozenset(indices)
        universe = list(blocks(ground))
        grouped = {
            tuple(Fraction(int(b in unions), degree) for b in universe)
            for groups in groupings(ground)
            for unions, degree in layers(groups)
        }
        vertices = set()
        for basis in combinations(universe, n):
            columns = [tuple(int(i in b) for i in indices) for b in basis]
            denominator = det(columns)
            if denominator == 0:
                continue
            # Cramer's rule for the equations "coverage = 1".
            weights = {}
            for j, block in enumerate(basis):
                replaced = columns.copy()
                replaced[j] = (1,) * n
                weights[block] = Fraction(det(replaced), denominator)
            if min(weights.values()) >= 0:
                vertices.add(tuple(weights.get(b, 0) for b in universe))
        assert len(vertices) == expected and vertices <= grouped
        print(f"k = {n}. Fractional partition vertices from grouped layers = {expected}")


def check_optimum(ratios):
    # Cubes of d_1 = t / (5t)^(1/3) and d_i = (5t)^(1/3) for i > 1.
    dual = {1: T**2 / 5, 2: 5 * T, 3: 5 * T, 4: 5 * T}
    assert min(dual.values()) > 1
    tight = set()
    for block, ratio in ratios.items():
        cost = prod(dual[i] for i in block)
        assert cost <= ratio**3
        if cost == ratio**3:
            tight.add(block)

    # Three times the proposed weights. Equality requires unit coverage at
    # every index and zero weight off the tight blocks. Check uniqueness.
    weights = {frozenset({1, i}): 1 for i in (2, 3, 4)}
    weights[frozenset({2, 3, 4})] = 2
    assert tight == set(weights)
    assert all(sum(w for b, w in weights.items() if i in b) == 3 for i in K)
    assert abs(det([tuple(int(i in b) for i in sorted(K)) for b in weights])) == 3
    cube = prod(ratios[b] ** w for b, w in weights.items())
    assert cube == prod(dual.values()) == T**3 * (5 * T)**2
    assert cube < (15 * T)**3
    print("15 dual constraints. Tight blocks 12, 13, 14, 234. Unique optimum.")
    print(f"Fractional cover bound cubed = {cube}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE to enable the checks.")
    check_small_cases()
    growth = growth_ratios()
    check_grouped_bounds(growth)
    check_optimum(growth)
