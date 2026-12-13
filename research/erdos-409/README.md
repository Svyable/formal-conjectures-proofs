# Erdős 409 — prime-power-budget potential

**Scope:** certified supporting theorem, written asymptotic consequence;
not a resolution of the infinite-basin question or an optimal-order
claim. No novelty or priority claim, no Palomar submission.

## Scan and statement
Source: https://www.erdosproblems.com/409 ;
formal-conjectures exact least-iterate predicate at
https://github.com/Svyable/formal-conjectures/blob/cf60de791cff8b8c2fb55d4d0c1f30359bb52047/FormalConjectures/ErdosProblems/409.lean
(parts.i and parts.i.isBigO). The pinned answer definitions are unresolved;
our theorem uses the actual IsLeast predicate, not their sorry-valued answers.
Known O(sqrt n) bounds and inverse-basin results:
https://erdosproblems.ai/wiki/research/erdos_409 ;
https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0409/claims/2026_07_22_ankit .
These are research notes/claims; not a claim that all listed results are refereed.
Palomar API search (revision 2529) erdos_409, totient iteration, Erdos 409
returned no entries; totient plus one returned four unrelated entries.
This is a scoped duplicate search, not proof of novelty.

## Finite theorem (PURE after acceptance gate)
Let T(n)=phi(n)+1, E(n) be the set of proper prime powers at most n,
and F(n) be the least number of steps to a prime. For n>=2,

    F(n) <= floor(sqrt(n-2))+1 + |E(n)|.

For composite n=ab with coprime a,b>1 and n<=k^2+1,
phi(n) = phi(a)phi(b) <= (a-1)(b-1) <= (k-1)^2.
For the last inequality, if a+b>=2k+1, subtract a+b-1 from ab;
otherwise use AM-GM on a-1,b-1. Thus the integer height drops
by one. A proper prime-power step instead spends its unique exception
slot, removed from the finite set before applying strong induction.
Every nonprime n>=2 is of one of the two types, and its step
is strictly smaller and >=2. No random orbit or density assumption.
The final theorem least_prime_iterate_le connects to the least-iterate
predicate. n=1 is a separate one-step boundary case.

## Written consequence, not yet Lean-certified
Count squares by pi(sqrt n). Count higher powers by at most
floor(log_2 n)*floor(n^(1/3)); overcounting is safe. Classical
Chebyshev's upper bound pi(x)=O(x/log x) gives

    F(n) <= sqrt n + O(sqrt n/log n).

Precisely, there exist C,N0 such that for all n>=N0,
F(n)<=sqrt n+C*sqrt n/log n. This improves the elementary leading
constant but does not prove F(n)=o(sqrt n), nor the optimal order.
No novelty assertion: a literature search located O(sqrt n) but
did not establish priority for this sharper written estimate.

## Verification
Pinned Lean v4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Local exact command: lake env lean -DwarningAsError=true Potential.lean
(equivalent prebuilt LEAN_PATH used locally).
All six printed axioms standard, exit 0; initial omega failures repaired.
Replay python3 replay.py: N=1,000,000; 921,265 mixed-step checks;
236 proper prime powers; max F=28 first at 838307. Exact positive
control n=10; falsifier of exception-free drop n=25; perturbation pair
24/25; boundary 2,3,4. Upper-half observed max ratio about .03361236
is heuristic-null evidence only, not a uniform theorem.
PR acceptance: exact head CI checks six declarations, rejects forbidden
axioms and admissions, and replays all tests. No statement/answer file
or solved status changed.

## Next flip / exact wall
Formalize the exceptional-set counting bridge and Chebyshev estimate.
To obtain little-o of sqrt n, control long chains of balanced,
distinct-prime semiprimes (where mixed height may drop only one);
the finite budget does not establish that control. Infinite basin
requires a compatible unbounded inverse path at one fixed root,
not a density statistic or a family with varying roots.
