# Erdős #156: two checked finite prerequisites

This change brings two independently checked components together:

- [Signed-triple moments](../sidon-moments/README.md): for an actual finite
  rational probability distribution of mean zero, three independent draws
  satisfy 7 E[(X+Y-Z)^2]^2 <= 3 E[(X+Y-Z)^4]. The source proves the nested
  finite-sum identities and the explicit rational moment obstruction.
- [Maximality blockers](../sidon-blockers/README.md): a strong Sidon set
  maximal by inclusion in an integer ambient set covers every ambient
  point by occupation, x=a+b-c, or 2x=a+b with a != b. Both blocker
  directions and the {1,3} midpoint-only falsifier are proved.

Both Lean source files retain their separately verified contents.
The two scoped workflows build their standalone projects and audit all
15 named declarations on the same source commit, using Lean 4.33.0 and
Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

## Exact remaining wall: UNPROVED in Lean

Let A be a maximal strong Sidon subset of {1,...,N}, and let m=|A| >= 2.
Define the actual ordered representation counts and deficiency by

    c_t = #{(a,b,c) in A^3 : a+b-c=t}
    D = sum over t=1,...,N of max(2-c_t,0).

The next required theorem is

    D <= 2m(m-1).

The classifier alone does not prove this estimate. The remaining count
must charge diagonal triples and midpoint blockers, retain ordered-triple
multiplicity, and then derive quantitative moment or Fourier bounds for
the normalized distribution from the same finite set.

The moment identities and blocker criterion are classical. Priority for
the proposed saturation application is not asserted. No new Sidon
cardinality bound, proposed (200/99)^(1/3) constant, or resolution of the
original Erdős #156 upper-bound question is certified by these files.
No Palomar submission has been made. Original code with AI assistance,
under the repository's Apache-2.0 license.
