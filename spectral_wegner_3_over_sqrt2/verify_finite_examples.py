"""Reproduce the finite comparisons outside the Lean proof in Sections 1, 4 and 5."""
from collections import deque
from fractions import Fraction
from math import isqrt
from pathlib import Path
import re


def check(condition, message):
    if not condition:
        raise ValueError(message)


def verify_figure():
    """Check Figure 1, including both vertices on the tooth at cycle site 8."""
    drawing = Path(__file__).with_name("hero_wegner_quipu.tex").read_text(encoding="utf-8")
    # Read the four labeled maps (i,t) -> slot (color) in the drawing source.
    pattern = r"\$\((\d+),(\d+)\)\{\\mapsto\}(\d+)\\;\(c\{=\}(\d+)\)\$"
    callouts = [tuple(map(int, match)) for match in re.findall(pattern, drawing)]
    teeth = [(2, 1), (8, 1), (8, 2), (14, 1)]
    check(sorted((i, t) for i, t, _, _ in callouts) == teeth,
          "Figure 1 labeled teeth differ from the spectral witness")
    vertices = [(i, 0) for i in range(17)] + teeth
    graph = {v: set() for v in vertices}
    for i, t in vertices:
        neighbor = ((i + 1) % 17, 0) if t == 0 else (i, t - 1)
        graph[i, t].add(neighbor)
        graph[neighbor].add((i, t))

    # Positive integer weights certify A*w < (2121/1000)*w componentwise.
    weights = dict(zip(vertices, [350, 392, 481, 401, 369, 381, 439, 550, 727,
                                  550, 439, 381, 369, 401, 481, 392, 350,
                                  227, 441, 208, 227]))
    check(all(1000 * sum(weights[u] for u in neighbors) < 2121 * weights[v]
              for v, neighbors in graph.items()), "Figure 1 spectral witness failed")
    check(2 * 2121**2 < 9 * 1000**2, "Figure 1 witness exceeds the spectral cap")

    def slot(i, t):
        if t == 0:
            return 2 * i
        return 2*i + 2*t - 1 if 2*i < 17 else 2*i + 1 - 2*t

    slots = {v: slot(*v) for v in graph}
    check(all(slots[i, t] == s and s % 11 == c for i, t, s, c in callouts),
          "Figure 1 labeled slot or color disagrees with the map")
    check(len(set(slots.values())) == len(graph) and all(0 <= x < 33 for x in slots.values()),
          "Figure 1 slot map is not an injection into the doubled circle")
    checked = 0
    for source in graph:
        distance = {source: 0}
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for v in graph[u] - distance.keys():
                distance[v] = distance[u] + 1
                queue.append(v)
        check(len(distance) == len(graph), "Figure 1 graph is disconnected")
        for v in graph:
            if v <= source:
                continue
            gap = abs(slots[v] - slots[source])
            check(min(gap, 33 - gap) <= 2 * distance[v], "Figure 1 distance bound failed")
            check(distance[v] > 5 or gap % 11 != 0, "Figure 1 coloring failed")
            checked += 1
    check(checked == 210, "Figure 1 vertex or pair count changed")
    print(f"Figure 1: {len(graph)} vertices, {checked} pairs, radius < 2121/1000, valid 11-coloring")


def ceildiv(a, b):
    return (a + b - 1) // b


def palette_cost(length, separation):
    return ceildiv(length, length // separation)


def capacity(k, tier):
    gaps = {1: (), 2: ((1, 7),), 3: ((1, 6), (2, 10)), 4: ((1, 5), (2, 9))}
    best = 2*k + 1
    for height, gap in gaps[tier]:
        for use_odd, length in ((False, 2*k + 1 - 4*height), (True, 2*k + 1 - 2*height)):
            roots = length // gap
            if use_odd and roots % 2 == 0:
                roots -= 1
            if length >= 3 and roots >= 1:
                best = max(best, length + roots*height)
    return best


def verify_exceptional_slots():
    expected = {(5, b) for b in (1, 2, 3, 4)} | {(7, b) for b in (2, 3, 4)} | {(9, b) for b in (2, 3)}
    for k in (5, 7, 9):
        length = 3*k + 2
        for tier in range(1, 5):
            height = (k - 1) // 2
            if tier < 4:
                height = min(tier, height)
            first = ceildiv(length * (height + 1), 2*height + 4)
            costs = []
            for p in range(first, length + 1):
                depth = height if 2*p <= length else 1
                separation = ceildiv(p * (k - 2*depth), length) + depth
                if separation <= p:
                    costs.append(palette_cost(length, k+1) + palette_cost(p, separation))
            best, budget = min(costs), capacity(k, tier)
            if (k, tier) in expected:
                check((best, budget) == (2*k + 2, 2*k + 1), "Exceptional palette cost changed")
            else:
                check(best <= budget, "A reported fitting tier exceeds the witness budget")
            print(f"k={k}, L={length}, tier={tier}: minimum palette cost {best}, budget {budget}")


def verify_thresholds():
    for numerator, denominator, certified in ((523, 250, 613566622), (5267, 2500, 662273538),
                                            (423, 200, 687913512)):
        floor = isqrt((numerator**2 - 4*denominator**2) * 10**18) // denominator
        check(floor == certified, "Table 1 square-root floor differs")
    # At R=3/sqrt(2), the period-24 row sum uses q^24=2^-12 for both periodic graphs.
    row_sum = Fraction(2046, 2047) * Fraction(4097, 4095)
    check(row_sum == Fraction(2794154, 2794155) < 1, "Periodic Schur bound differs")
    print(f"Table 1: three exact square-root floors; Remark 1.2 periodic Schur factor {row_sum}")


if __name__ == "__main__":
    verify_figure()
    verify_thresholds()
    verify_exceptional_slots()
