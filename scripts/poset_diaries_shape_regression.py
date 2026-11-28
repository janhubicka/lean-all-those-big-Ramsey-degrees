"""Optional finite sanity check for unrestricted hereditary compression.

Not a Lean proof. Enumerate every family of ternary words through length two
and all nested pairs. Run separately from CI: python scripts/poset_diaries_shape_regression.py.
"""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def prec(u, v):
    for a, b in zip(u, v):
        if a > b:
            return False
        if a == 0 and b == 2:
            return True
    return False


@lru_cache(None)
def coord_le(u, v):
    return len(u) == len(v) and all(a <= b for a, b in zip(u, v))


@lru_cache(None)
def compatible(u, v):
    pairs = tuple(zip(u, v))
    return (2, 0) not in pairs and (
        (0, 2) not in pairs or all(a <= b for a, b in pairs)
    )


def compatible_pair(u, v):
    return (u >= v or compatible(u, v)) and (v >= u or compatible(v, u))


@lru_cache(None)
def level_signature(level):
    # The lex order forces the unique candidate isomorphism.
    return len(level), tuple(
        (prec(u, v), coord_le(u, v)) for u in level for v in level
    )


@lru_cache(None)
def levels(family):
    last = max(map(len, family), default=0)
    return tuple(
        tuple(sorted({w[:n] for w in family if len(w) >= n}))
        for n in range(last + 2)
    )


@lru_cache(None)
def interesting(family):
    lev = levels(family)
    lengths = set(map(len, family))
    return tuple(
        n for n, (A, B) in enumerate(zip(lev, lev[1:]))
        if n in lengths
        or level_signature(A) != level_signature(B)
        or any(
            not compatible_pair(u, v) and compatible_pair(u[:n], v[:n])
            for u in B for v in B
        )
    )


def shape(family, w):
    return tuple(w[i] for i in interesting(family) if i < len(w))


def subsets(words):
    for mask in range(1 << len(words)):
        yield tuple(w for i, w in enumerate(words) if (mask >> i) & 1)


def check_family(S):
    C = tuple(sorted({shape(S, w) for w in S}))
    assert len(C) == len(S), (S, "injectivity")
    for u in S:
        for v in S:
            U, V = shape(S, u), shape(S, v)
            assert (
                prec(u, v), u < v, compatible(u, v), v[:len(u)] == u
            ) == (
                prec(U, V), U < V, compatible(U, V), V[:len(U)] == U
            ), (S, u, v, U, V)
    count = 0
    for Z in subsets(S):
        W = tuple(sorted({shape(S, z) for z in Z}))
        assert set(interesting(Z)).issubset(interesting(S)), (S, Z, "boring_subset")
        for z in Z:
            assert shape(Z, z) == shape(W, shape(S, z)), (S, Z, z, "recompression")
        count += 1
    return count


if __name__ == "__main__":
    words = tuple(sorted(
        w for n in range(3) for w in product(range(3), repeat=n)
    ))
    count = sum(check_family(S) for S in subsets(words))
    assert count == 3 ** len(words)
    print(f"Passed {2 ** len(words)} families and {count} nested pairs.")
