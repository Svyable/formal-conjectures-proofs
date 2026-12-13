# Finite signed-triple moments toward Erdős #156

## Exact theorem

For any finite list of rational pairs (weight, value), with nonnegative
weights adding to 1 and weighted mean zero, sample X, Y, Z independently
from that list. The source proves

    E[(X+Y−Z)^2] = 3 E[X^2]
    E[(X+Y−Z)^4] = 3 E[X^4] + 18 E[X^2]^2
    7 E[(X+Y−Z)^2]^2 ≤ 3 E[(X+Y−Z)^4].

Every expectation is an explicitly defined finite recursive sum. The proof
expands the independent product sum and uses E[(X²−E[X²])²] ≥ 0.
The coefficient 7/3 is sharp, with equality for the symmetric ±1 law.

The rational separation corollary proves that the signed triple cannot
simultaneously have second moment at least 83/1000 and fourth moment at most
2/125. Exact positive, degenerate-boundary, and uncentered-falsifier examples
are kernel-checked declarations in the same file.

## Mathematical scope

This is an unconditional finite moment bridge. It is **not** a Lean proof
of a new lower bound for minimum maximal Sidon sets. In particular, the
original Erdős #156 upper-bound problem is untouched.

The moment identity is standard mathematics. The proposed research
application is a saturation obstruction: maximal Sidon coverage would force
the normalized signed-triple distribution close to uniform, whose fourth
standardized moment is 9/5, below 7/3. Priority for the application is not
asserted.

The companion [blocker project](../sidon-blockers/README.md) now proves the
actual coverage law from inclusion-maximality, retaining midpoint blockers.
The two checked components are indexed in the [combined status](../sidon/README.md).
The remaining finite counting wall is D = sum over t=1,...,N of max(2-c_t,0)
<= 2m(m-1), where c_t counts actual ordered triples from a maximal strong
Sidon set of cardinality m >= 2. This estimate and the quantitative moment
approximation for that same finite set are still unproved in Lean. A theorem
accepting those approximations as hypotheses does not certify them.

The stronger Fourier route and the proposed constant (200/99)^(1/3)
remain written research. No statement of that lower bound is imported into
the checked finite moment theorem.

## Reproduce

Lean: leanprover/lean4:v4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.

    lake update
    lake exe cache get
    lake build SignedTripleMoments
    lake env lean -DwarningAsError=true SignedTripleMoments.lean

The workflow records the exact source SHA, resolves the pinned dependency,
runs the build, checks the eight named transitive axiom reports against
propext / Classical.choice / Quot.sound, and rejects proof escapes. An older
green run never certifies a later commit. See the Actions run for the exact
commit under review.

## Sources and provenance

- Mathematical context: https://www.erdosproblems.com/156
- Howe, Huffman, Kohlmeyer and Kruer, *Small maximal integer Sidon sets by
  finite phase colorings*, November 2026:
  https://hexagonmath.org/pdf/2611.00767v1
- The source is an original finite formalization, with AI assistance.
  No text or code from the Howe et al. manuscript is copied.
- Apache-2.0, under the repository license. No Palomar submission.
