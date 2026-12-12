# Independent replay of an exact Erdős #460 source revision

Target repository: https://github.com/Svyable/erdos-460
Target source: c8189d304f267e7622ed9ca3dac3957d5a4b5f1e

This isolated audit branch checks out that exact external commit and verifies
its Git revision before replay. The target source is not edited here.

Two independent jobs run:

1. Lean 4.36.0 core replay of SignedKernelRat, EmpiricalMomentTransfer, and
   KernelRowTransfer, using the target's own axiom-audit scripts. The empirical
   transfer controls and all audit scripts also run under Python -O. The
   signed-variance exact rational controls run normally and with Python -O.
2. Lean 4.33.0 replay of SignedKernel with Mathlib pinned to
   db584cd6d46c92f209a44c0f1c829460d327499d. The workflow explicitly resolves
   the standalone Lake project, fetches its cache, runs Lean with warnings
   as errors, and runs the target's own audit script.

Both jobs record the verifier SHA, actual target SHA, compiler version, and
source hashes. Logs and the real project's resolved manifest are artifacts.
A failure remains a failure even when later independent diagnostic steps run.

A successful run certifies only this exact source replay and the listed
projects. It does not certify the entire external repository or prove the
remaining CRT, density-normalization, or sieve hypotheses. No proof status
is inherited from another commit. No PR or merge is part of this audit.
