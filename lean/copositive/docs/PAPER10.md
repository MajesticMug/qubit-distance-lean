# Paper 10 in Lean

[Manuscript](../../../papers/10-quantum-distance/paper.pdf) ·
[Status and scope](../../../papers/10-quantum-distance/STATUS.md) ·
[Library endpoint](../Copositive/Paper10.lean) ·
[Statement and axiom checks](../VerifyPaper10.lean)

Import `Copositive.Paper10`. Names below are relative to this namespace
unless stated otherwise. The theorem and two useful stronger formulations
are in the library endpoint.

## The two statements to audit

For the explicit cutoff use [TailCode](../Copositive/Paper10/TailCode.lean).

```lean
theorem tail_distance {n L d : ℕ} (hn : 409600000 ≤ n) (hL : 2 ≤ L) (hc : IsCode n L d) :
    (d : ℝ) / n < 3168 / 10000
```

This is the finite-length theorem on page 1. Its proof uses the
frequency window and the final multiplier construction of §7.
The paper obtains the same strict distance bound by stopping at (7.1)
and taking the second multiplier to be zero. The Lean proof keeps both
multipliers for reuse in Theorem 1. Neither argument for the finite
bound needs the contour calculation. The declaration `tail_limsup`
gives the corresponding asymptotic consequence.

The sharper bound in [Theorem 1](../Copositive/Paper10.lean) applies
along every sequence of lengths tending to infinity.

```lean
theorem qubit_distance (N L d : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hL : ∀ k, 2 ≤ L k) (hc : ∀ k, IsCode (N k) (L k) (d k)) :
    limsup (fun k => (d k : ℝ) / N k) atTop ≤ 30157254215770082444752 / 10 ^ 23
```

Here `atTop` and `limsup` are from `Filter`. The hypothesis on length
allows repetitions and nonmonotone sequences tending to infinity. The
denominator is the physical length. For every real $γ>δ$,
`qubit_distance_uniform` gives a length threshold after which $d/N<γ$
for **all** dimensions at least two and all codes. The threshold is
independent of the code sequence. This statement also avoids any reliance
on the value of real limsup for a sequence unbounded above.

[CodePauli](../Copositive/Paper10/CodePauli.lean) defines `IsCode n L d`.
An encoder is a complex matrix indexed by binary strings of length $n$
and `Fin L`, with $V^*V=I$. For every word of weight less than $d$ the
compression is a complex scalar times $I$. The scalar can be nonzero and
depend on the word. Thus $d$ can be any guaranteed distance, including
the minimum distance itself. There is no rate, dimension growth, group,
purity or enumerator hypothesis.

The gate gives two explicit contracts. `Paper10Contracts.physical` writes
out the real Pauli representatives and tensor entries.
`IndependentPaper10.physicalCaller` and `uniformCaller` use the Hermitian
$I,X,Z,Y$ matrices and prove the conversion $XZ=-iY$ at all sites.
`Paper10Contracts.two_columns` constructs two orthonormal columns at every
positive length and verifies detection at distance one. These harness
declarations are separate from the library theorem.

## From a code to one simultaneous exclusion

| Paper | Lean source and declaration | What is proved |
| --- | --- | --- |
| §2, Lemma 2 | [CodeTransform](../Copositive/Paper10/CodeTransform.lean), [Code](../Copositive/Paper10/Code.lean), [Dual](../Copositive/Paper10/Dual.lean) | The ordinary and signed Pauli kernels, `code_enumerators` and `code_shadow` produce the five conditions of (2.1). The shadow transform accounts for the transpose. |
| §2, (2.2) | [Transforms](../Copositive/Paper10/Transforms.lean) and [Dual](../Copositive/Paper10/Dual.lean) | `dual_pairing` and `Shadow.exclude` use nonzero support and nonnegativity of the two dual functions. `shadow_distance` applies directly to any feasible real array for a natural dimension $L≥2$. |
| §3, Propositions 3 and 4 | [GluingProfiles](../Copositive/Paper10/GluingProfiles.lean), [Gluing](../Copositive/Paper10/Gluing.lean) | `LocalProfiles` and `TailProfiles` quantify every exponential loss explicitly. `assemble` chooses the tilt and a finite grid before increasing $N$. The term certifying a sign can vary by word. The weighted sum stays fixed. |
| §1, Theorem 1 | [Paper10](../Copositive/Paper10.lean) | `profiles` supplies both estimates. `dual_tests` puts the pair of functions before the universal word quantifier. The gate expands that order in `Paper10Contracts.simultaneous`. `qubit_distance` applies `distance_of_profiles` with all inputs discharged. `delta_lt_rains` proves the strict numerical comparison. |

The transform in [Basic](../Copositive/Paper10/Basic.lean) divides by
$2^n$. Each word has one entry. The factor $3^i\binom ni$ converts a
radial value into layer mass. The formal profile estimates hold word by
word with the same positive factor, so the final duality argument needs
no symmetrization. The auxiliary profile types do not require a separate
proof of radiality for arbitrary witnesses.

## The local tests

1. **§4, cancellation and padding.**
   [Residue](../Copositive/Paper10/Residue.lean) proves
   `residueH_identity` for an arbitrary entire function and
   `residueExp_identity` for the actual deformation. The manuscript
   changes variables at three isolated singularities. The formal route
   uses [alternating moments](../Copositive/Paper10/ResidueMoments.lean)
   and their [transform](../Copositive/Paper10/ResidueTransform.lean)
   to integrate an exact derivative. Both give $UH+JH=H$ at $6m$.
   [Padding](../Copositive/Paper10/Padding.lean) contracts the test over
   one to six extra coordinates at the next strictly larger multiple of
   six. The physical code remains at $N$. [Short](../Copositive/Paper10/Short.lean)
   proves Corollary 6, $d≤2\lfloor N/6\rfloor+3$.
2. **§5.1, Lemma 7 and Appendix A.**
   [CertificateData](../Copositive/Paper10/CertificateData.lean) contains
   the two lists of signed integers. The proof bounds Laurent series on
   the unit circle with a finite central part and an absolute error.
   [Packing](../Copositive/Paper10/CertificatePacking.lean) justifies
   integer products for convolution. [Inverse](../Copositive/Paper10/CertificateInverse.lean)
   verifies the reciprocal by its defect. [Polar checks](../Copositive/Paper10/CertificatePolar.lean)
   and [deformation checks](../Copositive/Paper10/CertificateChecks.lean)
   discharge eight closed comparisons by `decide +kernel`.
   [CertificateSigns](../Copositive/Paper10/CertificateSigns.lean) and
   [Certificate](../Copositive/Paper10/Certificate.lean) turn the results
   into `Contour.certifiedData`, including the exact endpoint and a primitive.
   No external program or sign oracle is a premise.
3. **§§5.2–5.3, Lemmas 8 and 9.**
   [ContourCertified](../Copositive/Paper10/ContourCertified.lean)
   gives the upper endpoint, angular and derivative bounds, and both
   boundary comparisons for the checked data. The maximum principle acts
   on $X_1(s^2)-10^{-31}/s^2$. [Center](../Copositive/Paper10/Center.lean)
   covers the critical fractions by solving the affine equation in the
   deformation parameter. [Curve](../Copositive/Paper10/Curve.lean)
   interpolates the two boundary comparisons. A continuous inverse choice
   of the deformation as a function of the fraction is unnecessary.
4. **§6.1–6.2, the shared interval and angular switches.**
   [Inverse](../Copositive/Paper10/Inverse.lean) and
   [Graph](../Copositive/Paper10/Graph.lean) give a compact set of triples
   consisting of a critical square root, a deformation and a coefficient
   radius. [PhaseGap](../Copositive/Paper10/PhaseGap.lean) proves strictness
   up to criticality. [SaddleGraph](../Copositive/Paper10/SaddleGraph.lean)
   extends strictness to one positive collar, chosen before the finite set
   of offsets and the error tolerance. [Saddle](../Copositive/Paper10/Saddle.lean)
   rescales the integral and subtracts a Gaussian at the current parameter.
   The [contour estimates](../Copositive/Paper10/ContourFamilyBounds.lean)
   include switches between the circular and polar arcs.
5. **§6.3–6.4, exact products and exterior weights.**
   [MultiplierMonomial](../Copositive/Paper10/MultiplierMonomial.lean)
   gives the normalized identity and the simultaneous estimates
   `SaddleContour.LogSaddle.uniform_monomial` and `uniform_padded`.
   [RateScale](../Copositive/Paper10/RateScale.lean) proves the upper and
   quadratic lower bounds on the real scale. [SelectionCover](../Copositive/Paper10/SelectionCover.lean)
   uses compactness at critical radii to get one exterior gap.
   [MultiplierExterior](../Copositive/Paper10/MultiplierExterior.lean)
   transfers it through the integral, including the last weight.
6. **§6.5, one entire factor for each target.**
   [CriticalCover](../Copositive/Paper10/CriticalCover.lean) supplies the
   actual `Selection.Cover`. In the graph only the coefficient radius
   needs to vary for a fixed target. The entire factor and critical
   normalization stay the same. [SelectionSaddle](../Copositive/Paper10/SelectionSaddle.lean)
   constructs the resulting monomial estimates. [SelectionPolynomial](../Copositive/Paper10/SelectionPolynomial.lean)
   chooses the polynomial on separated intervals.
   [Selection](../Copositive/Paper10/Selection.lean) and
   [LocalProfiles](../Copositive/Paper10/LocalProfiles.lean) contract the
   suffixes, handle both parities and return to the physical length.
   `Contour.Data.local_profiles` joins these results.

## The final tail

[Window](../Copositive/Paper10/TailWindow.lean) and
[Seed](../Copositive/Paper10/TailSeed.lean) give the 4,096-layer construction
of Lemma 10. [Smooth](../Copositive/Paper10/TailSmooth.lean) proves the
middle-layer estimate of Lemma 11. [High](../Copositive/Paper10/TailHigh.lean),
[Margin](../Copositive/Paper10/TailMargin.lean) and
[Fill](../Copositive/Paper10/TailFill.lean) cover the last layers, control
the transform cost and make both multipliers positive there.
[Tail](../Copositive/Paper10/Tail.lean) keeps a common power of $n$ in
both tests so the three desired entries are at least one on the tail.
`Tail.test_exists` proves this for $n≥409600000$, bounding adverse costs by
$n^{16}$. `tailProfiles` passes to the exponential-loss formulation.
[TailCode](../Copositive/Paper10/TailCode.lean) gives the separate
finite inequality $d/n<3168/10000$ at those lengths.

## What the evidence covers

* The formal proof uses a verified Fourier enclosure. The Taylor program
  and the tighter displayed intervals from the second Python program
  cross-check the signs. They are outside the Lean dependency graph.
  At $z=±1$, `Contour.certifiedX` gives bounded pointwise witnesses
  for $X=x+i\operatorname{Im}(z)y$ using the explicit pair model.
  This equation alone would leave $y$ undetermined. The formal conclusion
  needs no separate assertion that the endpoint values of $y$ are limits.
  The chord at $w=0$ likewise has an explicit polynomial representative.
* The theorem uses exact qubit subspaces and Pauli error detection. It
  does not concern approximate correction, subsystem distance or larger
  alphabets. It gives neither a matching construction nor the optimum of
  the linear program. No length-24 integer enumerator enters the proof.
* The literature comparison, attribution, and prose-to-formula
  correspondence require review outside the kernel. An independent agent
  checked the manuscript and the physical caller. Human peer review
  remains open.

## Reproduction

From `lean/copositive`, use the [pinned Lean toolchain](../lean-toolchain)
and [dependency versions](../lake-manifest.json). Git, elan, Python 3.12
and network access for the initial dependency download are sufficient
on a machine with the usual Lean build tools. Build the whole package
so the gate can also import `Copositive.TrustCheck`.

```sh
lake exe cache get
lake build --wfail
lake env lean -j 1 -DwarningAsError=true VerifyPaper10.lean
python -I scripts/replay.py
```

The gate checks theorem kind and the transitive axiom allowlist for 72
declarations, including explicit caller contracts. The final command
[checks the root import closure and replays the full library](REPLAY.md).
The harness is a separate invocation. For a focused replay after building,
use `lake env leanchecker --fresh Copositive.Paper10`. The standalone
release has 105 library sources, counting the root and audit support.
The full collection has additional library sources.
