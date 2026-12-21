# Parsons' theorems on R(C4, K_{1,n}) in Lean 4

[![Lean Action CI](https://github.com/tunaovul/erdos552-parsons-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tunaovul/erdos552-parsons-lean/actions/workflows/lean_action_ci.yml)

A complete Lean 4 / Mathlib proof of two theorems of T. D. Parsons (1975) on the Ramsey number
$f(n) = R(C_4, K_{1,n})$, the subject of [Erdős problem #552](https://www.erdosproblems.com/552):
$f(n) \le n + \lceil\sqrt n\thinspace \rceil + 1$ for every $n \ge 2$, and $f(q^2) = q^2 + q + 1$ for every
prime power $q$. The second theorem is joint with S. L. Lawrence. The questions of problem #552,
including the one with the \$100 prize, are open.

## The theorem

$f(n)$ is the least $N$ such that every graph on $N$ vertices contains a 4-cycle or has a vertex
with $n$ non-neighbours. A vertex with $n$ non-neighbours is a star $K_{1,n}$ in the complement.

1. For every $n \ge 2$, $f(n) \le n + \lceil\sqrt n\thinspace \rceil + 1$.
2. For every prime power $q$, $f(q^2) = q^2 + q + 1$.

For $q = 2, 3, 4$ this gives $f(4) = 7$, $f(9) = 13$ and $f(16) = 21$, the values in
Radziszowski's survey of small Ramsey numbers. The bound is false for $n = 1$, since
$f(1) = R(C_4, K_2) = 4$.

```lean
def statement : Prop :=
  (∀ n : ℕ, 2 ≤ n →
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
        ≤ n + ⌈Real.sqrt n⌉₊ + 1) ∧
  (∀ q : ℕ, IsPrimePow q →
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (completeBipartiteGraph (Fin 1) (Fin (q ^ 2))) = q ^ 2 + q + 1)

theorem Erdos552Parsons.parsons : Erdos552Parsons.statement
```

`f(n)` is written exactly as in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
for Erdős #552. `SimpleGraph.graphRamsey G H` is the infimum of the $N$ such that every graph
`C` on `Fin N` contains `G` or has `H` in its complement `Cᶜ`. The infimum of the empty set is
$0$ in Lean, but the proof shows that $n + \lceil\sqrt n\thinspace \rceil + 1$ is in the set, and part 2
fixes the value exactly, so the statement has its usual meaning.

## Background

Erdős problem #552 asks to determine $f(n)$, and in particular whether for every $c > 0$ there
are infinitely many $n$ with $f(n) \le n + \sqrt n - c$. The problem is due to Burr, Erdős,
Faudree, Rousseau and Schelp (1989), who proved $f(n) \ge n + \sqrt n - 6n^{11/40}$. Erdős offered
\$100 for the second question. Both questions are open. This repository does not settle them.

Parsons proved the upper bound in this repository and determined $f(q^2)$ and $f(q^2 + 1)$ for
prime powers $q$. The value at $q^2 + 1$ is not formalized here. Later work extended the exact
values to other $n$ close to $q^2$. In every known case $f(n)$ is $n + \lceil\sqrt n\thinspace \rceil$ or
$n + \lceil\sqrt n\thinspace \rceil + 1$, and Zhang, Chen and Cheng asked whether this holds for all
$n \ge 2$.

## The proof

Write $N$ for the number of vertices. A graph has no $K_{1,n}$ in its complement exactly when its
minimum degree is at least $N - n$. It has no 4-cycle exactly when two distinct vertices have at
most one common neighbour.

1. Upper bound. Let $s = \lceil\sqrt n\thinspace \rceil$ and $N = n + s + 1$, and suppose some graph on
   $N$ vertices has no 4-cycle and minimum degree at least $s + 1$. Count the paths of length two
   by their middle vertex and by their ends. This gives
   $N(s + 1)s \le \sum_v d(v)(d(v) - 1) \le N(N - 1)$. Since $n \le s^2$, also
   $N - 1 = n + s \le (s + 1)s$, so every inequality is an equality. The graph is
   $(s + 1)$-regular and any two distinct vertices have exactly one common neighbour.
2. Friendship. A $d$-regular graph with $d \ge 3$ in which any two distinct vertices have exactly
   one common neighbour does not exist. This is the regular case of the friendship theorem of
   Erdős, Rényi and Sós. The proof reduces the adjacency matrix modulo a prime factor of $d - 1$
   and compares two computations of a trace. Here $d = s + 1 \ge 3$ because $n \ge 2$.
3. Lower bound. Let $F$ be the field with $q$ elements. Take the polarity graph of the projective
   plane over $F$ for the form $x_0y_2 + x_1y_1 + x_2y_0$ and remove its absolute point $(0:0:1)$.
   In coordinates, the vertices are the pairs $(a, b) \in F^2$ and the elements $c \in F$, with
   $(a, b) \sim (c, d)$ when $b + d + ac = 0$ and $(a, b) \sim c$ when $a = c$. Two distinct
   vertices have at most one common neighbour, and every vertex has at least $q$ neighbours. So
   the graph has $q^2 + q$ vertices, no 4-cycle, and every vertex has at most $q^2 - 1$
   non-neighbours. Any $N \le q^2 + q$ of its vertices keep these properties, so $f(q^2) > q^2 + q$.
4. Part 1 at $n = q^2$ gives $f(q^2) \le q^2 + q + 1$.

The form $x_0y_2 + x_1y_1 + x_2y_0$ has the absolute point $(0:0:1)$ over every field, so the
lower bound needs no case split on the characteristic.

The proof is `Erdos552Parsons.parsons` in `Erdos552Parsons/Proof.lean` (344 lines). The
friendship step is in `Erdos552Parsons/Friendship.lean` (207 lines). That file is an excerpt of
mathlib's
[`Archive/Wiedijk100Theorems/FriendshipGraphs.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Archive/Wiedijk100Theorems/FriendshipGraphs.lean)
by Aaron Anderson, Jalex Stark and Kyle Miller, with its copyright header. Mathlib's `Archive` is
not part of the library that other projects can import, so the lemmas leading to
`Friendship.false_of_three_le_degree` are copied verbatim. New in that file are the title and the
description (lines 10 to 18), the namespace (line 21) and the final theorem
`regular_friendship_false` (lines 193 to 207), which restates the result for any graph with
decidable adjacency.

The only axioms used are the standard three:

```
'check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean and depends on
formal-conjectures, which brings in Mathlib.

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

CI runs the same steps and fails unless the list of axioms is exactly the three above.

## How it was made

This proof was produced by Claude agents (Anthropic) in a workflow I set up. I chose the target
and approved the Lean statement before any proving began. The agents gathered the literature and
checked the statement against known small values. The proof was then written by an agent that
was given only the statement. The workflow has four fixed rules:

- An approved statement is locked and never edited during proving.
- A proof counts only when Lean's kernel accepts it.
- The final theorem may use only the three standard axioms.
- Public proof repositories are searched for earlier formalizations before anything is published.

The mathematics is Parsons' and Lawrence's, and the friendship argument is from mathlib. This
repository contributes the formal proof. A search in December 2026 (GitHub code, repository and
commit search, formal-conjectures, Left to Solve, the Palomar registry, the erdosproblems.com
forum, arXiv) found no earlier Lean formalization of the bound for all $n \ge 2$ or of the
prime-power case. Corrections are welcome.

## Related formalizations

- The case of a prime $q$, $f(p^2) = p^2 + p + 1$, is proved in Lean on Left to Solve as
  [`Erdos552.erdos_552.parts.ii.R1.H1`](https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii.R1.H1)
  (November 2026), file
  [`proofs/Erdos552.erdos_552.parts.ii.R1.H1.lean`](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos552.erdos_552.parts.ii.R1.H1.lean)
  in lefttosolve2/open-math-agents. Its upper bound is stated only at $n = p^2$.
- A note on the Left to Solve page for
  [`Erdos552.erdos_552.parts.ii`](https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii)
  (December 2026) reports a Lean proof of $f(n) \le n + \lfloor\sqrt n\rfloor + 2$ for all $n$.
  This is the same bound when $n$ is not a perfect square and one weaker when it is.
- [`Erdos552Lower.lean`](https://github.com/Aritra-Pramanik/open-math-agents/blob/b607967a/research/erdos-552/Erdos552Lower.lean)
  in a fork of open-math-agents proves $f(n) \ge n + \lfloor n/p\rfloor + 1$ for $1 \le n \le p^2$
  and primes $p$, and the same bound from any projective plane of order $q$ with a polarity.
- formal-conjectures states the open questions as `Erdos552.erdos_552.parts.i` and
  `Erdos552.erdos_552.parts.ii`, and Chen's bound $f(n + 1) \le f(n) + 2$ as
  `Erdos552.erdos_552.variants.succ_le_add_two`, in
  [`FormalConjectures/ErdosProblems/552.lean`](https://github.com/google-deepmind/formal-conjectures/blob/54914c8e4fcb429392af49d784274db329ae9feb/FormalConjectures/ErdosProblems/552.lean).
  Chen's bound is proved in Lean in
  [agnt-gg/erdos-lean](https://github.com/agnt-gg/erdos-lean/blob/8e5972f4e6787049b168e5350b1a2badc9eb8bcd/Erdos/Erdos552.lean),
  linked from that file. formal-conjectures has no statement of Parsons' theorems. The statement
  here uses its definition of $f$.

## References

- T. D. Parsons, *Ramsey graphs and block designs. I*, Trans. Amer. Math. Soc. 209 (1975), 33–44,
  Theorems 1 and 2. [doi:10.1090/S0002-9947-1975-0396317-X](https://doi.org/10.1090/S0002-9947-1975-0396317-X)
- S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, *Some complete bipartite
  graph–tree Ramsey numbers*, Ann. Discrete Math. 41 (1989), 79–89.
- P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar. 1
  (1966), 215–235. (The friendship theorem.)
- S. P. Radziszowski, *Small Ramsey numbers*, Electron. J. Combin., Dynamic Survey DS1.18.
- Y. Zhang, Y. Chen and T. C. E. Cheng, *Polarity graphs and Ramsey numbers for C4 versus stars*,
  Discrete Math. 340 (2017), 655–660, and *Some values of Ramsey numbers for C4 versus stars*,
  Finite Fields Appl. 45 (2017), 73–85.
- [Erdős problem #552](https://www.erdosproblems.com/552)

## License

Apache License 2.0. `Erdos552Parsons/Friendship.lean` keeps the copyright notice of its mathlib
authors and is under the same license.
