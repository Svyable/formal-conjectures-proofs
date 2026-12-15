# Erdős #757: affine rigidity of Pasch configurations

The problem concerns (4,5)-sets and their largest Sidon subsets. The usual
reduction identifies their 3-AP hypergraphs and studies independent sets.
This finite theorem attacks an extra geometric constraint on those
hypergraphs, not the global value of the optimal constant.

Let six distinct real numbers be labeled 0,...,5, and suppose each of
{0,1,2}, {0,3,4}, {5,1,3}, {5,2,4} is a three-term arithmetic progression,
with arbitrary midpoint orientation. Suppose distinct unordered pairs have
distinct sums (weak Sidon). Then the six-point set is exactly an affine
image of {0,4,7,8,9,14}, with nonzero scale. The integer realization
7, 0, 14, 8, 9, 4 in label order witnesses consistency.

This is a complete finite structural statement, not a determination of
the Erdős constant. In a (4,5)-set the weak Sidon hypothesis is automatic:
four distinct elements a,b,c,d with a+b=c+d give |a-c|=|b-d| and
|a-d|=|b-c|, leaving at most four distinct distances. The source theorem
currently states the weaker weak Sidon hypothesis, not the full FC wrapper.

The orientation matrix uses four rows, each with a coefficient 2 on the
midpoint and -1 at its two endpoints. Of 81 systems, 33 force coincident
vertices, 24 force a distinct-pair sum collision, and 24 give the same
affine template. Every linear implication is checked by Lean over real
variables. No numerical rank calculation is trusted by the proof.

Potential next application: classify overlap of two copies of the affine
template, then exploit geometric restrictions beyond the linear 3-graph
and F7-free hypotheses of generic transversal theorems.

Background: Gyárfás–Lehel (1995), Ma–Tang arXiv:2602.23282,
https://arxiv.org/abs/2602.23282. Existing bound work includes Ouahchi's
registered 8/15 lower bound (PALOMAR-2026-12-05-000021).
No mathematical priority or new numerical bound is claimed. Original
formalization under this repository's Apache-2.0 license.
