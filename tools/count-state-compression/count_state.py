"""Exact finite expectations for count-dependent Pólya urn readings."""

from fractions import Fraction as F
from math import comb


def next_row(counts, prior=None):
    prior = tuple(prior) if prior is not None else (1,)*len(counts)
    if len(prior) != len(counts) or not prior or any(x<=0 for x in prior) or any(k<0 for k in counts):
        raise ValueError("use positive initial weights and nonnegative counts")
    return tuple(F(a+k, sum(prior)+sum(counts)) for a,k in zip(prior,counts))


def count_rows(colors, repeats):
    """Stream each equally probable count state. A bar placement is an increasing grid point."""
    from itertools import combinations
    if colors < 2 or repeats < 0:
        raise ValueError("use at least two colors and a nonnegative history length")
    for bars in combinations(range(1,repeats+colors), colors-1):
        endpoints = (0,)+bars+(repeats+colors,)
        yield tuple(b-a-1 for a,b in zip(endpoints,endpoints[1:]))


def finite_expectation(function, colors, repeats):
    """Integrate an observable on posterior frequency rows using counts, without enumerating words."""
    values = (function(next_row(k)) for k in count_rows(colors,repeats))
    return sum(values)/F(comb(repeats+colors-1,colors-1))


def posterior_variance(colors, repeats):
    """Exact mean-square gap error; multiply by half a Hessian bound for a smooth integration error."""
    if colors<2 or repeats<0:
        raise ValueError("use at least two colors and a nonnegative history length")
    return F(colors-1,(colors+1)*(repeats+colors))
