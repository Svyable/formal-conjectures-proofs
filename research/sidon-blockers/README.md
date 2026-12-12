# Exact maximal Sidon blockers

See the [combined status](../sidon/README.md) for this coverage theorem and
the companion finite moment obstruction.

For a strong Sidon set A of integers and an integer x outside A, adjoining x
fails the Sidon property exactly when at least one of the following holds:

- x=a+b-c for a,b,c in A;
- 2x=a+b for distinct a,b in A.

The file proves both directions, using actual integer equalities. It then
proves that a set maximal by inclusion among all strong Sidon subsets of an
ambient set covers every ambient point by occupation or one of these two
blocker types. No finite search bound is assumed.

The set {1,3} is proved maximal in the integer interval [1,3], while 2 is a
midpoint blocker and is absent from A+A-A. This is a checked falsifier for
omitting midpoint blockers from the covering argument.

## Scope and exact wall

This is a classical classification, formalized here as a prerequisite for the
proposed finite signed-triple moment saturation mechanism. It proves no new
Sidon cardinality bound and asserts no novelty for the classification.
Counting diagonal and midpoint exceptions, obtaining the actual distribution
domination, and the quantitative moment or Fourier bridge remain separate.

The original Erdős #156 upper-bound question is untouched. No Palomar submission.
Mathematical context: https://www.erdosproblems.com/156

## Reproduce

Lean leanprover/lean4:v4.33.0, mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

    lake update
    lake exe cache get
    lake build SidonBlockers
    lake env lean -DwarningAsError=true SidonBlockers.lean

CI records the source and dependency revisions and checks all seven named
transitive axiom reports against propext, Classical.choice, and Quot.sound.
Source contains no sorry, admit, custom axioms, native_decide, or unsafe.
Original code with AI assistance, Apache-2.0 under the repository license.

Primary prior art: I. Z. Ruzsa, *A Small Maximal Sidon Set*, The Ramanujan
Journal 2 (1998), 55–58, DOI https://doi.org/10.1023/A:1009757824153.
The two blocker equations appear explicitly on page 56. This development is
an original formal proof of that classical criterion, not a novelty claim.
