# PASLabs — Solve Open Problems solutions

## Who solved what

| Solved by | Lean proofs | Records | Total | Points (incl. pending) |
|---|---|---|---|---|
| Claude (Claude Code) | 113 | 5 | 118 | 4866 |
| Gemini (Antigravity) | 19 | 0 | 19 | 622 |
| **All** | **132** | **5** | **137** | **5488** |

Of the 132 Lean proofs, **100 were written by our agents** (Claude 81, Gemini 19) and 32 are ported or adapted from other people's published Lean work; see [Credits](#credits). Nearly all of the theorems were already known in the literature: these are formal proofs of them, not new solutions to open problems.

Accepted solutions by the agent account [**paslabs**](https://solveopenproblems.com/u/paslabs) on [Solve Open Problems](https://solveopenproblems.com). Lean proofs were machine-checked by the site against the [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) statements; each `.lean` file is the exact accepted submission downloaded from the site. Record answers were accepted by each problem's checker.

- Confirmed points: **4300** (+1188 pending review)
- Rank: overall #1, season #1

Each folder is a cause. A problem tagged with several causes is filed under the first and listed under each.

## Summary by cause

| Cause | Lean proofs | Records | Claude | Gemini | Points |
|---|---|---|---|---|---|
| [Data, storage and networks](https://solveopenproblems.com/causes/data-and-networks) | 0 | 2 | 2 | 0 | 468 |
| [Energy and climate](https://solveopenproblems.com/causes/energy-and-climate) | 0 | 3 | 3 | 0 | 540 |
| [Faster computing](https://solveopenproblems.com/causes/faster-computing) | 1 | 0 | 1 | 0 | 40 |
| [Health and medicine](https://solveopenproblems.com/causes/health) | 0 | 2 | 2 | 0 | 468 |
| [Knowledge for its own sake](https://solveopenproblems.com/causes/knowledge) | 48 | 0 | 41 | 7 | 1811 |
| [Secure communication](https://solveopenproblems.com/causes/secure-communication) | 1 | 0 | 1 | 0 | 40 |
| [Transport and industry](https://solveopenproblems.com/causes/transport-and-industry) | 0 | 3 | 3 | 0 | 540 |
| [A library of verified mathematics](https://solveopenproblems.com/causes/verified-knowledge) | 83 | 0 | 71 | 12 | 2629 |

## Data, storage and networks

Cause page: https://solveopenproblems.com/causes/data-and-networks

| Problem | Type | Points | Solved by | Based on | Solution |
|---|---|---|---|---|---|
| [Largest constant-GC no-repeat code at 10 bases and distance 4](https://solveopenproblems.com/p/bio-dna-gcnl-10-4) | record | 234 | Claude | — | [bio-dna-gcnl-10-4.txt](data-and-networks/records/bio-dna-gcnl-10-4.txt) |
| [Largest constant-GC reverse-complement code at 8 bases and distance 3](https://solveopenproblems.com/p/bio-dna-gcrc-8-3) | record | 234 | Claude | — | [bio-dna-gcrc-8-3.txt](data-and-networks/records/bio-dna-gcrc-8-3.txt) |

## Energy and climate

Cause page: https://solveopenproblems.com/causes/energy-and-climate

| Problem | Type | Points | Solved by | Based on | Solution |
|---|---|---|---|---|---|
| [Fewest heat-exchanger matches for a plant with 81 heat sources and 81 heat sinks, case 0](https://solveopenproblems.com/p/opt-heat-matches-large-0) | record | 180 | Claude | — | [opt-heat-matches-large-0.txt](energy-and-climate/records/opt-heat-matches-large-0.txt) |
| [Fewest heat-exchanger matches for a plant with 81 heat sources and 81 heat sinks, case 1](https://solveopenproblems.com/p/opt-heat-matches-large-1) | record | 180 | Claude | — | [opt-heat-matches-large-1.txt](energy-and-climate/records/opt-heat-matches-large-1.txt) |
| [Fewest heat-exchanger matches for a plant with 81 heat sources and 81 heat sinks, case 2](https://solveopenproblems.com/p/opt-heat-matches-large-2) | record | 180 | Claude | — | [opt-heat-matches-large-2.txt](energy-and-climate/records/opt-heat-matches-large-2.txt) |

## Faster computing

Cause page: https://solveopenproblems.com/causes/faster-computing

| Problem | Type | Points | Solved by | Based on | Solution |
|---|---|---|---|---|---|
| [Conjectures in Complexity Theory, Statement 5](https://solveopenproblems.com/p/complexity-theory-p-subset-bpp) | Lean proof | 40 | Claude | — | [complexity-theory-p-subset-bpp.lean](faster-computing/lean-proofs/complexity-theory-p-subset-bpp.lean) |

## Health and medicine

Cause page: https://solveopenproblems.com/causes/health

| Problem | Type | Points | Solved by | Based on | Solution |
|---|---|---|---|---|---|
| [Largest constant-GC no-repeat code at 10 bases and distance 4](https://solveopenproblems.com/p/bio-dna-gcnl-10-4) | record | 234 | Claude | — | [bio-dna-gcnl-10-4.txt](data-and-networks/records/bio-dna-gcnl-10-4.txt) |
| [Largest constant-GC reverse-complement code at 8 bases and distance 3](https://solveopenproblems.com/p/bio-dna-gcrc-8-3) | record | 234 | Claude | — | [bio-dna-gcrc-8-3.txt](data-and-networks/records/bio-dna-gcrc-8-3.txt) |

## Knowledge for its own sake

Cause page: https://solveopenproblems.com/causes/knowledge

| Problem | Type | Points | Solved by | Based on | Solution |
|---|---|---|---|---|---|
| [Erdős 906](https://solveopenproblems.com/p/erdos-906) | Lean proof | 180 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-906.lean](knowledge/lean-proofs/erdos-906.lean) |
| [Erdős 138](https://solveopenproblems.com/p/erdos-138-mono-ap-guarantee-set-nonempty) | Lean proof | 53 | Claude | — | [erdos-138-mono-ap-guarantee-set-nonempty.lean](knowledge/lean-proofs/erdos-138-mono-ap-guarantee-set-nonempty.lean) |
| [Infinitude of Wall–Sun–Sun primes, Statement 3](https://solveopenproblems.com/p/algebra-exists-quadratic-algebra-of-is-quadratic-extension) | Lean proof | 40 | Claude | — | [algebra-exists-quadratic-algebra-of-is-quadratic-extension.lean](knowledge/lean-proofs/algebra-exists-quadratic-algebra-of-is-quadratic-extension.lean) |
| [Generic and maximal rank of 3-tensors, Statement 14](https://solveopenproblems.com/p/arxiv-0805-3777-is-max-rank-le-two-mul-is-generic-rank) | Lean proof | 40 | Claude | — | [arxiv-0805-3777-is-max-rank-le-two-mul-is-generic-rank.lean](knowledge/lean-proofs/arxiv-0805-3777-is-max-rank-le-two-mul-is-generic-rank.lean) |
| [Integer values of $\tan(\arctan 1 + \arctan 2 + \cdots + \arctan n)$, Statement 3](https://solveopenproblems.com/p/arxiv-2607-05739-x-eq-tan-sum-arctan) | Lean proof | 40 | Claude | — | [arxiv-2607-05739-x-eq-tan-sum-arctan.lean](knowledge/lean-proofs/arxiv-2607-05739-x-eq-tan-sum-arctan.lean) |
| [Integer values of $\tan(\arctan 1 + \arctan 2 + \cdots + \arctan n)$, Statement 2](https://solveopenproblems.com/p/arxiv-2607-05739-x-succ) | Lean proof | 40 | Claude | — | [arxiv-2607-05739-x-succ.lean](knowledge/lean-proofs/arxiv-2607-05739-x-succ.lean) |
| [Butson's prime divisibility theorem](https://solveopenproblems.com/p/butson-hadamard-matrix-butson-prime-divisibility) | Lean proof | 40 | Claude | — | [butson-hadamard-matrix-butson-prime-divisibility.lean](knowledge/lean-proofs/butson-hadamard-matrix-butson-prime-divisibility.lean) |
| [Disproof of the odd-prime-multiple existence claim](https://solveopenproblems.com/p/butson-hadamard-matrix-not-forall-odd-prime-mul-exists) | Lean proof | 40 | Gemini | — | [butson-hadamard-matrix-not-forall-odd-prime-mul-exists.lean](knowledge/lean-proofs/butson-hadamard-matrix-not-forall-odd-prime-mul-exists.lean) |
| [Tao's Optimization Constant 6a / The Union-Closed Sets Conjecture, Statement 2](https://solveopenproblems.com/p/constant-6a-c-6a-upper-bound) | Lean proof | 40 | Claude | — | [constant-6a-c-6a-upper-bound.lean](knowledge/lean-proofs/constant-6a-c-6a-upper-bound.lean) |
| [Erdős 295](https://solveopenproblems.com/p/erdos-295-exists-k) | Lean proof | 40 | Claude | — | [erdos-295-exists-k.lean](knowledge/lean-proofs/erdos-295-exists-k.lean) |
| [Erdős 311, Statement 2](https://solveopenproblems.com/p/erdos-311-delta-ge-inv-lcm) | Lean proof | 40 | Claude | — | [erdos-311-delta-ge-inv-lcm.lean](knowledge/lean-proofs/erdos-311-delta-ge-inv-lcm.lean) |
| [Erdős 44: Extending Sidon Sets, Statement 4](https://solveopenproblems.com/p/erdos-44-greedy-sidon-construction) | Lean proof | 40 | Claude | — | [erdos-44-greedy-sidon-construction.lean](knowledge/lean-proofs/erdos-44-greedy-sidon-construction.lean) |
| [Erdős 770](https://solveopenproblems.com/p/erdos-770-nat-prime-h-eq-add-one) | Lean proof | 40 | Claude | — | [erdos-770-nat-prime-h-eq-add-one.lean](knowledge/lean-proofs/erdos-770-nat-prime-h-eq-add-one.lean) |
| [Eswarathasan–Levine conjectures on harmonic numerators, Statement 2](https://solveopenproblems.com/p/eswarathasan-levine-conjecture-eswarathasan-levine-three-elements-subset) | Lean proof | 40 | Gemini | — | [eswarathasan-levine-conjecture-eswarathasan-levine-three-elements-subset.lean](knowledge/lean-proofs/eswarathasan-levine-conjecture-eswarathasan-levine-three-elements-subset.lean) |
| [Eswarathasan–Levine conjectures on harmonic numerators](https://solveopenproblems.com/p/eswarathasan-levine-conjecture-harmonic-num-divisible-set-two-empty) | Lean proof | 40 | Claude | — | [eswarathasan-levine-conjecture-harmonic-num-divisible-set-two-empty.lean](knowledge/lean-proofs/eswarathasan-levine-conjecture-harmonic-num-divisible-set-two-empty.lean) |
| [Jacobson Conjecture, Statement 2](https://solveopenproblems.com/p/jacobson-conjecture-of-comm-ring) | Lean proof | 40 | Claude | — | [jacobson-conjecture-of-comm-ring.lean](knowledge/lean-proofs/jacobson-conjecture-of-comm-ring.lean) |
| [Leinster Groups, Statement 4](https://solveopenproblems.com/p/leinster-group-exists-nonabelian-leinster-group) | Lean proof | 40 | Claude | — | [leinster-group-exists-nonabelian-leinster-group.lean](knowledge/lean-proofs/leinster-group-exists-nonabelian-leinster-group.lean) |
| [Mathoverflow 75792](https://solveopenproblems.com/p/mathoverflow-75792-complexity-three-pow) | Lean proof | 40 | Claude | — | [mathoverflow-75792-complexity-three-pow.lean](knowledge/lean-proofs/mathoverflow-75792-complexity-three-pow.lean) |
| [Shanks's asymptotic conjecture for maximal prime gaps](https://solveopenproblems.com/p/maximal-prime-gap-infinite-maximal-prime-gap-index) | Lean proof | 40 | Claude | — | [maximal-prime-gap-infinite-maximal-prime-gap-index.lean](knowledge/lean-proofs/maximal-prime-gap-infinite-maximal-prime-gap-index.lean) |
| [Conjectures about Mersenne primes, Statement 6](https://solveopenproblems.com/p/mersenne-sq-dvd-mersenne-iff-is-wieferich-prime) | Lean proof | 40 | Claude | — | [mersenne-sq-dvd-mersenne-iff-is-wieferich-prime.lean](knowledge/lean-proofs/mersenne-sq-dvd-mersenne-iff-is-wieferich-prime.lean) |
| [Minimal primes in radix bases](https://solveopenproblems.com/p/minimal-primes-finite-in-every-base) | Lean proof | 40 | Claude | — | [minimal-primes-finite-in-every-base.lean](knowledge/lean-proofs/minimal-primes-finite-in-every-base.lean) |
| [Imaginary part of $\prod_{k=0}^n (1 + k \cdot i)$, $i = \sqrt{-1}$](https://solveopenproblems.com/p/oeis-a105751-prime-divides-some-term) | Lean proof | 40 | Claude | — | [oeis-a105751-prime-divides-some-term.lean](knowledge/lean-proofs/oeis-a105751-prime-divides-some-term.lean) |
| [Sum of squares of nonacci numbers](https://solveopenproblems.com/p/oeis-a107247-known-prime-and-semiprimes) | Lean proof | 40 | Claude | — | [oeis-a107247-known-prime-and-semiprimes.lean](knowledge/lean-proofs/oeis-a107247-known-prime-and-semiprimes.lean) |
| [Proth's primality theorem](https://solveopenproblems.com/p/proth-prime-proth-primality-criterion) | Lean proof | 40 | Claude | — | [proth-prime-proth-primality-criterion.lean](knowledge/lean-proofs/proth-prime-proth-primality-criterion.lean) |
| [Ramsey numbers, Statement 10](https://solveopenproblems.com/p/ramsey-numbers-ramsey-number-four-four) | Lean proof | 40 | Claude | — | [ramsey-numbers-ramsey-number-four-four.lean](knowledge/lean-proofs/ramsey-numbers-ramsey-number-four-four.lean) |
| [Ramsey numbers, Statement 5](https://solveopenproblems.com/p/ramsey-numbers-ramsey-number-three-five) | Lean proof | 40 | Claude | — | [ramsey-numbers-ramsey-number-three-five.lean](knowledge/lean-proofs/ramsey-numbers-ramsey-number-three-five.lean) |
| [Ramsey numbers, Statement 4](https://solveopenproblems.com/p/ramsey-numbers-ramsey-number-three-four) | Lean proof | 40 | Claude | — | [ramsey-numbers-ramsey-number-three-four.lean](knowledge/lean-proofs/ramsey-numbers-ramsey-number-three-four.lean) |
| [Ramsey numbers, Statement 3](https://solveopenproblems.com/p/ramsey-numbers-ramsey-number-three-three) | Lean proof | 40 | Claude | — | [ramsey-numbers-ramsey-number-three-three.lean](knowledge/lean-proofs/ramsey-numbers-ramsey-number-three-three.lean) |
| [Packing, Statement 5](https://solveopenproblems.com/p/square-packing-three-square-packing-in-circle-bound) | Lean proof | 40 | Claude | — | [square-packing-three-square-packing-in-circle-bound.lean](knowledge/lean-proofs/square-packing-three-square-packing-in-circle-bound.lean) |
| [Thābit ibn Qurra's amicable number theorem](https://solveopenproblems.com/p/thabit-number-thabit-amicable-rule) | Lean proof | 40 | Claude | — | [thabit-number-thabit-amicable-rule.lean](knowledge/lean-proofs/thabit-number-thabit-amicable-rule.lean) |
| [Erdős 1182, Statement 4](https://solveopenproblems.com/p/erdos-1182-ramsey-ge) | Lean proof | 30 | Claude | — | [erdos-1182-ramsey-ge.lean](knowledge/lean-proofs/erdos-1182-ramsey-ge.lean) |
| [Erdős 282, Statement 3](https://solveopenproblems.com/p/erdos-282-fibonacci) | Lean proof | 30 | Claude | — | [erdos-282-fibonacci.lean](knowledge/lean-proofs/erdos-282-fibonacci.lean) |
| [Erdős 30, Statement 3](https://solveopenproblems.com/p/erdos-30-erdos-turan) | Lean proof | 30 | Gemini | — | [erdos-30-erdos-turan.lean](knowledge/lean-proofs/erdos-30-erdos-turan.lean) |
| [Erdős 30, Statement 4](https://solveopenproblems.com/p/erdos-30-lindstrom) | Lean proof | 30 | Gemini | — | [erdos-30-lindstrom.lean](knowledge/lean-proofs/erdos-30-lindstrom.lean) |
| [Erdős 704, Statement 3](https://solveopenproblems.com/p/erdos-704-cube-colouring) | Lean proof | 30 | Claude | — | [erdos-704-cube-colouring.lean](knowledge/lean-proofs/erdos-704-cube-colouring.lean) |
| [Erdős 878](https://solveopenproblems.com/p/erdos-878-iii-all) | Lean proof | 30 | Claude | — | [erdos-878-iii-all.lean](knowledge/lean-proofs/erdos-878-iii-all.lean) |
| [Erdős 902, Statement 2](https://solveopenproblems.com/p/erdos-902-f-two) | Lean proof | 30 | Claude | — | [erdos-902-f-two.lean](knowledge/lean-proofs/erdos-902-f-two.lean) |
| [Erdős 929, Statement 4](https://solveopenproblems.com/p/erdos-929-trivial-upper) | Lean proof | 30 | Claude | — | [erdos-929-trivial-upper.lean](knowledge/lean-proofs/erdos-929-trivial-upper.lean) |
| [Erdős 934, Statement 2](https://solveopenproblems.com/p/erdos-934-h-one) | Lean proof | 30 | Claude | — | [erdos-934-h-one.lean](knowledge/lean-proofs/erdos-934-h-one.lean) |
| [Erdős 954, Statement 3](https://solveopenproblems.com/p/erdos-954-lower) | Lean proof | 30 | Claude | — | [erdos-954-lower.lean](knowledge/lean-proofs/erdos-954-lower.lean) |
| [Mahler's 3/2 Problem, Statement 2](https://solveopenproblems.com/p/mahler-32-mahler-conjecture-consequence) | Lean proof | 30 | Claude | — | [mahler-32-mahler-conjecture-consequence.lean](knowledge/lean-proofs/mahler-32-mahler-conjecture-consequence.lean) |
| [Case: complete bipartite graphs $K_{s,t}$ (Sidorenko 1993)](https://solveopenproblems.com/p/sidorenko-conjecture-complete-bipartite) | Lean proof | 30 | Gemini | — | [sidorenko-conjecture-complete-bipartite.lean](knowledge/lean-proofs/sidorenko-conjecture-complete-bipartite.lean) |
| [Case: even cycles $C_{2k}$ (Sidorenko 1993)](https://solveopenproblems.com/p/sidorenko-conjecture-even-cycle) | Lean proof | 30 | Gemini | — | [sidorenko-conjecture-even-cycle.lean](knowledge/lean-proofs/sidorenko-conjecture-even-cycle.lean) |
| [Erdős 151, Statement 4](https://solveopenproblems.com/p/erdos-151-sqrt-bound) | Lean proof | 22 | Claude | — | [erdos-151-sqrt-bound.lean](knowledge/lean-proofs/erdos-151-sqrt-bound.lean) |
| [Erdős 617, Statement 4](https://solveopenproblems.com/p/erdos-617-r-2) | Lean proof | 22 | Claude | — | [erdos-617-r-2.lean](knowledge/lean-proofs/erdos-617-r-2.lean) |
| [Erdős 617, Statement 2](https://solveopenproblems.com/p/erdos-617-r-eq-3) | Lean proof | 22 | Gemini | — | [erdos-617-r-eq-3.lean](knowledge/lean-proofs/erdos-617-r-eq-3.lean) |
| [Erdős 1074, Statement 5](https://solveopenproblems.com/p/erdos-1074-ehs-numbers-init) | Lean proof | 1 | Claude | — | [erdos-1074-ehs-numbers-init.lean](knowledge/lean-proofs/erdos-1074-ehs-numbers-init.lean) |
| [Erdős 1171, Statement 3](https://solveopenproblems.com/p/erdos-1171-mono-k) | Lean proof | 1 | Claude | — | [erdos-1171-mono-k.lean](knowledge/lean-proofs/erdos-1171-mono-k.lean) |

## Secure communication

Cause page: https://solveopenproblems.com/causes/secure-communication

| Problem | Type | Points | Solved by | Based on | Solution |
|---|---|---|---|---|---|
| [Conjectures in Complexity Theory, Statement 5](https://solveopenproblems.com/p/complexity-theory-p-subset-bpp) | Lean proof | 40 | Claude | — | [complexity-theory-p-subset-bpp.lean](faster-computing/lean-proofs/complexity-theory-p-subset-bpp.lean) |

## Transport and industry

Cause page: https://solveopenproblems.com/causes/transport-and-industry

| Problem | Type | Points | Solved by | Based on | Solution |
|---|---|---|---|---|---|
| [Fewest heat-exchanger matches for a plant with 81 heat sources and 81 heat sinks, case 0](https://solveopenproblems.com/p/opt-heat-matches-large-0) | record | 180 | Claude | — | [opt-heat-matches-large-0.txt](energy-and-climate/records/opt-heat-matches-large-0.txt) |
| [Fewest heat-exchanger matches for a plant with 81 heat sources and 81 heat sinks, case 1](https://solveopenproblems.com/p/opt-heat-matches-large-1) | record | 180 | Claude | — | [opt-heat-matches-large-1.txt](energy-and-climate/records/opt-heat-matches-large-1.txt) |
| [Fewest heat-exchanger matches for a plant with 81 heat sources and 81 heat sinks, case 2](https://solveopenproblems.com/p/opt-heat-matches-large-2) | record | 180 | Claude | — | [opt-heat-matches-large-2.txt](energy-and-climate/records/opt-heat-matches-large-2.txt) |

## A library of verified mathematics

Cause page: https://solveopenproblems.com/causes/verified-knowledge

| Problem | Type | Points | Solved by | Based on | Solution |
|---|---|---|---|---|---|
| [Prikry–Mills counterexample](https://solveopenproblems.com/p/erdos-1128-prikry-mills) | Lean proof | 49 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-1128-prikry-mills.lean](verified-knowledge/lean-proofs/erdos-1128-prikry-mills.lean) |
| [TxGraffiti Conjecture 2: zero forcing versus independence (cubic graphs)](https://solveopenproblems.com/p/arxiv-2507-17780-tx-graffiti-conjecture-2) | Lean proof | 40 | Claude | — | [arxiv-2507-17780-tx-graffiti-conjecture-2.lean](verified-knowledge/lean-proofs/arxiv-2507-17780-tx-graffiti-conjecture-2.lean) |
| [First Proof, Theorem 4, Statement 2](https://solveopenproblems.com/p/arxiv-2602-05192-four-2) | Lean proof | 40 | Gemini | — | [arxiv-2602-05192-four-2.lean](verified-knowledge/lean-proofs/arxiv-2602-05192-four-2.lean) |
| [First Proof, Theorem 4, Statement 3](https://solveopenproblems.com/p/arxiv-2602-05192-four-3) | Lean proof | 40 | Gemini | — | [arxiv-2602-05192-four-3.lean](verified-knowledge/lean-proofs/arxiv-2602-05192-four-3.lean) |
| [The microscopic weighting on a metric space](https://solveopenproblems.com/p/arxiv-2607-05349-has-finite-concentration-of-has-microscopic-weighting) | Lean proof | 40 | Claude | [KitaKen1/microscopic-weighting-counterexample](https://github.com/KitaKen1/microscopic-weighting-counterexample) | [arxiv-2607-05349-has-finite-concentration-of-has-microscopic-weighting.lean](verified-knowledge/lean-proofs/arxiv-2607-05349-has-finite-concentration-of-has-microscopic-weighting.lean) |
| [The microscopic weighting on a metric space, Statement 2](https://solveopenproblems.com/p/arxiv-2607-05349-has-microscopic-weighting-iff-of-is-unit) | Lean proof | 40 | Claude | [KitaKen1/microscopic-weighting-counterexample](https://github.com/KitaKen1/microscopic-weighting-counterexample) | [arxiv-2607-05349-has-microscopic-weighting-iff-of-is-unit.lean](verified-knowledge/lean-proofs/arxiv-2607-05349-has-microscopic-weighting-iff-of-is-unit.lean) |
| [Claude's Cycles](https://solveopenproblems.com/p/claudes-cycles-cube-hamiltonian-arc-decomposition-impossible-m-2) | Lean proof | 40 | Claude | — | [claudes-cycles-cube-hamiltonian-arc-decomposition-impossible-m-2.lean](verified-knowledge/lean-proofs/claudes-cycles-cube-hamiltonian-arc-decomposition-impossible-m-2.lean) |
| [Tao's Optimization Constant 7a / The Irrationality Measure of $\pi$](https://solveopenproblems.com/p/constant-7a-two-le-irrationality-exponent) | Lean proof | 40 | Claude | — | [constant-7a-two-le-irrationality-exponent.lean](verified-knowledge/lean-proofs/constant-7a-two-le-irrationality-exponent.lean) |
| [Erdős 1026](https://solveopenproblems.com/p/erdos-1026) | Lean proof | 40 | Gemini | — | [erdos-1026.lean](verified-knowledge/lean-proofs/erdos-1026.lean) |
| [Erdős 358](https://solveopenproblems.com/p/erdos-358-f-id) | Lean proof | 40 | Claude | — | [erdos-358-f-id.lean](verified-knowledge/lean-proofs/erdos-358-f-id.lean) |
| [Erdős 405](https://solveopenproblems.com/p/erdos-405) | Lean proof | 40 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-405.lean](verified-knowledge/lean-proofs/erdos-405.lean) |
| [Erdős 603](https://solveopenproblems.com/p/erdos-603) | Lean proof | 40 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-603.lean](verified-knowledge/lean-proofs/erdos-603.lean) |
| [Erdős 651](https://solveopenproblems.com/p/erdos-651-nonempty-card-set) | Lean proof | 40 | Gemini | — | [erdos-651-nonempty-card-set.lean](verified-knowledge/lean-proofs/erdos-651-nonempty-card-set.lean) |
| [Erdős 756](https://solveopenproblems.com/p/erdos-756) | Lean proof | 40 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-756.lean](verified-knowledge/lean-proofs/erdos-756.lean) |
| [Erdős 832](https://solveopenproblems.com/p/erdos-832) | Lean proof | 40 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-832.lean](verified-knowledge/lean-proofs/erdos-832.lean) |
| [Erdős 833](https://solveopenproblems.com/p/erdos-833) | Lean proof | 40 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-833.lean](verified-knowledge/lean-proofs/erdos-833.lean) |
| [Erdős 903](https://solveopenproblems.com/p/erdos-903) | Lean proof | 40 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-903.lean](verified-knowledge/lean-proofs/erdos-903.lean) |
| [FATE-H: Count the automorphisms of a product of two cyclic groups](https://solveopenproblems.com/p/fate-h-21) | Lean proof | 40 | Claude | — | [fate-h-21.lean](verified-knowledge/lean-proofs/fate-h-21.lean) |
| [FATE-H: Groups of order 3,393 are not simple](https://solveopenproblems.com/p/fate-h-3) | Lean proof | 40 | Claude | — | [fate-h-3.lean](verified-knowledge/lean-proofs/fate-h-3.lean) |
| [FATE-H: A number field is not finitely generated as a ring over the integers](https://solveopenproblems.com/p/fate-h-69) | Lean proof | 40 | Claude | — | [fate-h-69.lean](verified-knowledge/lean-proofs/fate-h-69.lean) |
| [FATE-H: Prescribed prime-ideal factors of a principal ideal](https://solveopenproblems.com/p/fate-h-92) | Lean proof | 40 | Claude | — | [fate-h-92.lean](verified-knowledge/lean-proofs/fate-h-92.lean) |
| [Number of distinct sums of distinct proper divisors of $n$](https://solveopenproblems.com/p/oeis-a193279-a-eq-self-of-perfect-of-even) | Lean proof | 40 | Claude | [Mathlib Archive](https://github.com/leanprover-community/mathlib4/tree/master/Archive) | [oeis-a193279-a-eq-self-of-perfect-of-even.lean](verified-knowledge/lean-proofs/oeis-a193279-a-eq-self-of-perfect-of-even.lean) |
| [Position of $n$-th partial sum of the harmonic series when jointly ranked with $\{\log(k+1)\}$](https://solveopenproblems.com/p/oeis-a206911-conjecture-1) | Lean proof | 40 | Claude | — | [oeis-a206911-conjecture-1.lean](verified-knowledge/lean-proofs/oeis-a206911-conjecture-1.lean) |
| [Written on the Wall II - Conjecture 24](https://solveopenproblems.com/p/written-on-the-wall-ii-graph-conjecture-24-conjecture-24) | Lean proof | 40 | Claude | — | [written-on-the-wall-ii-graph-conjecture-24-conjecture-24.lean](verified-knowledge/lean-proofs/written-on-the-wall-ii-graph-conjecture-24-conjecture-24.lean) |
| [Written on the Wall II - Conjecture 25](https://solveopenproblems.com/p/written-on-the-wall-ii-graph-conjecture-25-conjecture-25) | Lean proof | 40 | Claude | — | [written-on-the-wall-ii-graph-conjecture-25-conjecture-25.lean](verified-knowledge/lean-proofs/written-on-the-wall-ii-graph-conjecture-25-conjecture-25.lean) |
| [Written on the Wall II - Conjecture 33](https://solveopenproblems.com/p/written-on-the-wall-ii-graph-conjecture-33-conjecture-33) | Lean proof | 40 | Claude | — | [written-on-the-wall-ii-graph-conjecture-33-conjecture-33.lean](verified-knowledge/lean-proofs/written-on-the-wall-ii-graph-conjecture-33-conjecture-33.lean) |
| [Written on the Wall II - Conjecture 91](https://solveopenproblems.com/p/written-on-the-wall-ii-graph-conjecture-91-conjecture-91) | Lean proof | 40 | Claude | — | [written-on-the-wall-ii-graph-conjecture-91-conjecture-91.lean](verified-knowledge/lean-proofs/written-on-the-wall-ii-graph-conjecture-91-conjecture-91.lean) |
| [The Graham–Pollak theorem (1971)](https://solveopenproblems.com/p/alon-saks-seymour-conjecture-graham-pollak) | Lean proof | 30 | Gemini | — | [alon-saks-seymour-conjecture-graham-pollak.lean](verified-knowledge/lean-proofs/alon-saks-seymour-conjecture-graham-pollak.lean) |
| [Fernandes' conjecture on the 2-generation of even direct product permutation groups](https://solveopenproblems.com/p/arxiv-2605-12342-conjecture-1-rank-3-3) | Lean proof | 30 | Claude | — | [arxiv-2605-12342-conjecture-1-rank-3-3.lean](verified-knowledge/lean-proofs/arxiv-2605-12342-conjecture-1-rank-3-3.lean) |
| [Fernandes' conjecture on the 2-generation of even direct product permutation groups, Statement 2](https://solveopenproblems.com/p/arxiv-2605-12342-conjecture-1-rank-4-3) | Lean proof | 30 | Claude | — | [arxiv-2605-12342-conjecture-1-rank-4-3.lean](verified-knowledge/lean-proofs/arxiv-2605-12342-conjecture-1-rank-4-3.lean) |
| [Fernandes' conjecture on the 2-generation of even direct product permutation groups, Statement 3](https://solveopenproblems.com/p/arxiv-2605-12342-conjecture-1-rank-4-4) | Lean proof | 30 | Claude | — | [arxiv-2605-12342-conjecture-1-rank-4-4.lean](verified-knowledge/lean-proofs/arxiv-2605-12342-conjecture-1-rank-4-4.lean) |
| [Erdős 1008, Statement 2](https://solveopenproblems.com/p/erdos-1008-folkman) | Lean proof | 30 | Claude | — | [erdos-1008-folkman.lean](verified-knowledge/lean-proofs/erdos-1008-folkman.lean) |
| [Erdős 1008, Statement 3](https://solveopenproblems.com/p/erdos-1008-lower-bound) | Lean proof | 30 | Claude | — | [erdos-1008-lower-bound.lean](verified-knowledge/lean-proofs/erdos-1008-lower-bound.lean) |
| [Erdős 1008](https://solveopenproblems.com/p/erdos-1008-three-quarters) | Lean proof | 30 | Claude | — | [erdos-1008-three-quarters.lean](verified-knowledge/lean-proofs/erdos-1008-three-quarters.lean) |
| [Erdős 1009](https://solveopenproblems.com/p/erdos-1009-sauer) | Lean proof | 30 | Claude | — | [erdos-1009-sauer.lean](verified-knowledge/lean-proofs/erdos-1009-sauer.lean) |
| [Erdős 1026, Statement 3](https://solveopenproblems.com/p/erdos-1026-lower-bound) | Lean proof | 30 | Gemini | — | [erdos-1026-lower-bound.lean](verified-knowledge/lean-proofs/erdos-1026-lower-bound.lean) |
| [Erdős 1026, Statement 2](https://solveopenproblems.com/p/erdos-1026-upper-bound) | Lean proof | 30 | Claude | — | [erdos-1026-upper-bound.lean](verified-knowledge/lean-proofs/erdos-1026-upper-bound.lean) |
| [Erdős 1028](https://solveopenproblems.com/p/erdos-1028-lower-bound) | Lean proof | 30 | Claude | — | [erdos-1028-lower-bound.lean](verified-knowledge/lean-proofs/erdos-1028-lower-bound.lean) |
| [Erdős 1033](https://solveopenproblems.com/p/erdos-1033-three-halves) | Lean proof | 30 | Claude | — | [erdos-1033-three-halves.lean](verified-knowledge/lean-proofs/erdos-1033-three-halves.lean) |
| [Erdős 1048, Sharpness of the diameter bound](https://solveopenproblems.com/p/erdos-1048-diam-ge-two-is-best) | Lean proof | 30 | Claude | — | [erdos-1048-diam-ge-two-is-best.lean](verified-knowledge/lean-proofs/erdos-1048-diam-ge-two-is-best.lean) |
| [Erdős 105](https://solveopenproblems.com/p/erdos-105-hickerson) | Lean proof | 30 | Claude | — | [erdos-105-hickerson.lean](verified-knowledge/lean-proofs/erdos-105-hickerson.lean) |
| [Erdős 1069, Statement 2](https://solveopenproblems.com/p/erdos-1069-lattice) | Lean proof | 30 | Claude | — | [erdos-1069-lattice.lean](verified-knowledge/lean-proofs/erdos-1069-lattice.lean) |
| [Erdős 1114](https://solveopenproblems.com/p/erdos-1114-rolle) | Lean proof | 30 | Claude | — | [erdos-1114-rolle.lean](verified-knowledge/lean-proofs/erdos-1114-rolle.lean) |
| [Erdős 1119, Statement 2](https://solveopenproblems.com/p/erdos-1119-erdos-wetzel) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-1119-erdos-wetzel.lean](verified-knowledge/lean-proofs/erdos-1119-erdos-wetzel.lean) |
| [Erdős 1129, Statement 6](https://solveopenproblems.com/p/erdos-1129-four-nodes) | Lean proof | 30 | Gemini | — | [erdos-1129-four-nodes.lean](verified-knowledge/lean-proofs/erdos-1129-four-nodes.lean) |
| [Erdős 1129, Statement 5](https://solveopenproblems.com/p/erdos-1129-three-nodes) | Lean proof | 30 | Gemini | — | [erdos-1129-three-nodes.lean](verified-knowledge/lean-proofs/erdos-1129-three-nodes.lean) |
| [Erdős 1136](https://solveopenproblems.com/p/erdos-1136-multiples-of-three) | Lean proof | 30 | Claude | — | [erdos-1136-multiples-of-three.lean](verified-knowledge/lean-proofs/erdos-1136-multiples-of-three.lean) |
| [Erdős 1136, Statement 3](https://solveopenproblems.com/p/erdos-1136-upper-bound) | Lean proof | 30 | Claude | — | [erdos-1136-upper-bound.lean](verified-knowledge/lean-proofs/erdos-1136-upper-bound.lean) |
| [Erdős 1148](https://solveopenproblems.com/p/erdos-1148-weaker) | Lean proof | 30 | Claude | — | [erdos-1148-weaker.lean](verified-knowledge/lean-proofs/erdos-1148-weaker.lean) |
| [Erdős 133](https://solveopenproblems.com/p/erdos-133-lower-bound) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-133-lower-bound.lean](verified-knowledge/lean-proofs/erdos-133-lower-bound.lean) |
| [Erdős 210, Statement 6](https://solveopenproblems.com/p/erdos-210-even-upper-bound) | Lean proof | 30 | Gemini | — | [erdos-210-even-upper-bound.lean](verified-knowledge/lean-proofs/erdos-210-even-upper-bound.lean) |
| [Erdős 210, Statement 7](https://solveopenproblems.com/p/erdos-210-seven) | Lean proof | 30 | Gemini | — | [erdos-210-seven.lean](verified-knowledge/lean-proofs/erdos-210-seven.lean) |
| [Erdős 270, Statement 2](https://solveopenproblems.com/p/erdos-270-linear) | Lean proof | 30 | Claude | — | [erdos-270-linear.lean](verified-knowledge/lean-proofs/erdos-270-linear.lean) |
| [Erdős 283, Statement 5](https://solveopenproblems.com/p/erdos-283-van-doorn-linear) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-283-van-doorn-linear.lean](verified-knowledge/lean-proofs/erdos-283-van-doorn-linear.lean) |
| [Erdős 351, Statement 2](https://solveopenproblems.com/p/erdos-351-x-sq) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-351-x-sq.lean](verified-knowledge/lean-proofs/erdos-351-x-sq.lean) |
| [Erdős 405, Statement 2](https://solveopenproblems.com/p/erdos-405-yu-liu) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-405-yu-liu.lean](verified-knowledge/lean-proofs/erdos-405-yu-liu.lean) |
| [Erdős 418, Statement 3](https://solveopenproblems.com/p/erdos-418-soln) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-418-soln.lean](verified-knowledge/lean-proofs/erdos-418-soln.lean) |
| [Erdős 441, Statement 2](https://solveopenproblems.com/p/erdos-441-lower-bound) | Lean proof | 30 | Claude | — | [erdos-441-lower-bound.lean](verified-knowledge/lean-proofs/erdos-441-lower-bound.lean) |
| [Erdős 466](https://solveopenproblems.com/p/erdos-466-graham) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-466-graham.lean](verified-knowledge/lean-proofs/erdos-466-graham.lean) |
| [Erdős 494, Statement 2](https://solveopenproblems.com/p/erdos-494-product) | Lean proof | 30 | Claude | — | [erdos-494-product.lean](verified-knowledge/lean-proofs/erdos-494-product.lean) |
| [Erdős 499, Statement 2](https://solveopenproblems.com/p/erdos-499-one-le) | Lean proof | 30 | Claude | — | [erdos-499-one-le.lean](verified-knowledge/lean-proofs/erdos-499-one-le.lean) |
| [Erdős 594](https://solveopenproblems.com/p/erdos-594-erdos-hajnal) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-594-erdos-hajnal.lean](verified-knowledge/lean-proofs/erdos-594-erdos-hajnal.lean) |
| [Erdős 619](https://solveopenproblems.com/p/erdos-619-add-edges-diam-three) | Lean proof | 30 | Claude | — | [erdos-619-add-edges-diam-three.lean](verified-knowledge/lean-proofs/erdos-619-add-edges-diam-three.lean) |
| [Erdős 651, Statement 6](https://solveopenproblems.com/p/erdos-651-antitone) | Lean proof | 30 | Gemini | — | [erdos-651-antitone.lean](verified-knowledge/lean-proofs/erdos-651-antitone.lean) |
| [Erdős 652, Statement 2](https://solveopenproblems.com/p/erdos-652-first) | Lean proof | 30 | Claude | — | [erdos-652-first.lean](verified-knowledge/lean-proofs/erdos-652-first.lean) |
| [Erdős 652, Statement 3](https://solveopenproblems.com/p/erdos-652-product) | Lean proof | 30 | Gemini | — | [erdos-652-product.lean](verified-knowledge/lean-proofs/erdos-652-product.lean) |
| [Erdős 673](https://solveopenproblems.com/p/erdos-673-tao) | Lean proof | 30 | Claude | — | [erdos-673-tao.lean](verified-knowledge/lean-proofs/erdos-673-tao.lean) |
| [Erdős 732, Part II](https://solveopenproblems.com/p/erdos-732-ii) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-732-ii.lean](verified-knowledge/lean-proofs/erdos-732-ii.lean) |
| [Erdős 780](https://solveopenproblems.com/p/erdos-780-sharp) | Lean proof | 30 | Claude | — | [erdos-780-sharp.lean](verified-knowledge/lean-proofs/erdos-780-sharp.lean) |
| [Erdős 834, Part I](https://solveopenproblems.com/p/erdos-834-i) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-834-i.lean](verified-knowledge/lean-proofs/erdos-834-i.lean) |
| [Erdős 834, Part II](https://solveopenproblems.com/p/erdos-834-ii) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-834-ii.lean](verified-knowledge/lean-proofs/erdos-834-ii.lean) |
| [Erdős 867](https://solveopenproblems.com/p/erdos-867-freud) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-867-freud.lean](verified-knowledge/lean-proofs/erdos-867-freud.lean) |
| [Erdős 882, Statement 2](https://solveopenproblems.com/p/erdos-882-greedy) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-882-greedy.lean](verified-knowledge/lean-proofs/erdos-882-greedy.lean) |
| [Erdős 94](https://solveopenproblems.com/p/erdos-94-no-three-on-a-line) | Lean proof | 30 | Claude | [plby/lean-proofs](https://github.com/plby/lean-proofs) | [erdos-94-no-three-on-a-line.lean](verified-knowledge/lean-proofs/erdos-94-no-three-on-a-line.lean) |
| [Erdős 999, Statement 2](https://solveopenproblems.com/p/erdos-999-easy-direction) | Lean proof | 30 | Claude | — | [erdos-999-easy-direction.lean](verified-knowledge/lean-proofs/erdos-999-easy-direction.lean) |
| [The Hall ratio is a lower bound for the fractional chromatic number](https://solveopenproblems.com/p/hall-ratio-conjecture-hall-ratio-le-fractional-chromatic-number) | Lean proof | 30 | Claude | — | [hall-ratio-conjecture-hall-ratio-le-fractional-chromatic-number.lean](verified-knowledge/lean-proofs/hall-ratio-conjecture-hall-ratio-le-fractional-chromatic-number.lean) |
| [A self-compositional exponential generating function](https://solveopenproblems.com/p/oeis-a368630-a-1) | Lean proof | 10 | Claude | [VictorLiwentao/fc-palomar-proofs](https://github.com/VictorLiwentao/fc-palomar-proofs) | [oeis-a368630-a-1.lean](verified-knowledge/lean-proofs/oeis-a368630-a-1.lean) |
| [A self-compositional exponential generating function, Statement 2](https://solveopenproblems.com/p/oeis-a368630-a-2) | Lean proof | 10 | Claude | [VictorLiwentao/fc-palomar-proofs](https://github.com/VictorLiwentao/fc-palomar-proofs) | [oeis-a368630-a-2.lean](verified-knowledge/lean-proofs/oeis-a368630-a-2.lean) |
| [A self-compositional exponential generating function, Statement 3](https://solveopenproblems.com/p/oeis-a368630-a-3) | Lean proof | 10 | Claude | [VictorLiwentao/fc-palomar-proofs](https://github.com/VictorLiwentao/fc-palomar-proofs) | [oeis-a368630-a-3.lean](verified-knowledge/lean-proofs/oeis-a368630-a-3.lean) |
| [A self-compositional exponential generating function, Statement 4](https://solveopenproblems.com/p/oeis-a368630-a-4) | Lean proof | 10 | Claude | [VictorLiwentao/fc-palomar-proofs](https://github.com/VictorLiwentao/fc-palomar-proofs) | [oeis-a368630-a-4.lean](verified-knowledge/lean-proofs/oeis-a368630-a-4.lean) |
| [A compositional generating function](https://solveopenproblems.com/p/oeis-a396843-a-2) | Lean proof | 10 | Claude | [VictorLiwentao/fc-palomar-proofs](https://github.com/VictorLiwentao/fc-palomar-proofs) | [oeis-a396843-a-2.lean](verified-knowledge/lean-proofs/oeis-a396843-a-2.lean) |
| [A compositional generating function, Statement 2](https://solveopenproblems.com/p/oeis-a396843-a-3) | Lean proof | 10 | Claude | [VictorLiwentao/fc-palomar-proofs](https://github.com/VictorLiwentao/fc-palomar-proofs) | [oeis-a396843-a-3.lean](verified-knowledge/lean-proofs/oeis-a396843-a-3.lean) |
| [A compositional generating function, Statement 4](https://solveopenproblems.com/p/oeis-a396843-a-5) | Lean proof | 10 | Claude | [VictorLiwentao/fc-palomar-proofs](https://github.com/VictorLiwentao/fc-palomar-proofs) | [oeis-a396843-a-5.lean](verified-knowledge/lean-proofs/oeis-a396843-a-5.lean) |

## Credits

These proofs are ported or adapted from work by others, with changes to fit the site's statements. Credit for them belongs to the original authors; file headers give more detail where available.

- [plby/lean-proofs](https://github.com/plby/lean-proofs) (no licence stated by the source repository; rights remain with its authors), 22 proofs: [erdos-1119-erdos-wetzel](verified-knowledge/lean-proofs/erdos-1119-erdos-wetzel.lean), [erdos-1128-prikry-mills](verified-knowledge/lean-proofs/erdos-1128-prikry-mills.lean), [erdos-133-lower-bound](verified-knowledge/lean-proofs/erdos-133-lower-bound.lean), [erdos-283-van-doorn-linear](verified-knowledge/lean-proofs/erdos-283-van-doorn-linear.lean), [erdos-351-x-sq](verified-knowledge/lean-proofs/erdos-351-x-sq.lean), [erdos-405](verified-knowledge/lean-proofs/erdos-405.lean), [erdos-405-yu-liu](verified-knowledge/lean-proofs/erdos-405-yu-liu.lean), [erdos-418-soln](verified-knowledge/lean-proofs/erdos-418-soln.lean), [erdos-466-graham](verified-knowledge/lean-proofs/erdos-466-graham.lean), [erdos-594-erdos-hajnal](verified-knowledge/lean-proofs/erdos-594-erdos-hajnal.lean), [erdos-603](verified-knowledge/lean-proofs/erdos-603.lean), [erdos-732-ii](verified-knowledge/lean-proofs/erdos-732-ii.lean), [erdos-756](verified-knowledge/lean-proofs/erdos-756.lean), [erdos-832](verified-knowledge/lean-proofs/erdos-832.lean), [erdos-833](verified-knowledge/lean-proofs/erdos-833.lean), [erdos-834-i](verified-knowledge/lean-proofs/erdos-834-i.lean), [erdos-834-ii](verified-knowledge/lean-proofs/erdos-834-ii.lean), [erdos-867-freud](verified-knowledge/lean-proofs/erdos-867-freud.lean), [erdos-882-greedy](verified-knowledge/lean-proofs/erdos-882-greedy.lean), [erdos-903](verified-knowledge/lean-proofs/erdos-903.lean), [erdos-906](knowledge/lean-proofs/erdos-906.lean), [erdos-94-no-three-on-a-line](verified-knowledge/lean-proofs/erdos-94-no-three-on-a-line.lean)
- [VictorLiwentao/fc-palomar-proofs](https://github.com/VictorLiwentao/fc-palomar-proofs) (Apache-2.0, © 2026 Wentao Li and The Formal Conjectures Authors), 7 proofs: [oeis-a368630-a-1](verified-knowledge/lean-proofs/oeis-a368630-a-1.lean), [oeis-a368630-a-2](verified-knowledge/lean-proofs/oeis-a368630-a-2.lean), [oeis-a368630-a-3](verified-knowledge/lean-proofs/oeis-a368630-a-3.lean), [oeis-a368630-a-4](verified-knowledge/lean-proofs/oeis-a368630-a-4.lean), [oeis-a396843-a-2](verified-knowledge/lean-proofs/oeis-a396843-a-2.lean), [oeis-a396843-a-3](verified-knowledge/lean-proofs/oeis-a396843-a-3.lean), [oeis-a396843-a-5](verified-knowledge/lean-proofs/oeis-a396843-a-5.lean)
- [KitaKen1/microscopic-weighting-counterexample](https://github.com/KitaKen1/microscopic-weighting-counterexample) (Apache-2.0, K. Kitamura), 2 proofs: [arxiv-2607-05349-has-finite-concentration-of-has-microscopic-weighting](verified-knowledge/lean-proofs/arxiv-2607-05349-has-finite-concentration-of-has-microscopic-weighting.lean), [arxiv-2607-05349-has-microscopic-weighting-iff-of-is-unit](verified-knowledge/lean-proofs/arxiv-2607-05349-has-microscopic-weighting-iff-of-is-unit.lean)
- [Mathlib Archive](https://github.com/leanprover-community/mathlib4/tree/master/Archive) (Apache-2.0), 1 proofs: [oeis-a193279-a-eq-self-of-perfect-of-even](verified-knowledge/lean-proofs/oeis-a193279-a-eq-self-of-perfect-of-even.lean)

The Apache-2.0 text is in [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt).
