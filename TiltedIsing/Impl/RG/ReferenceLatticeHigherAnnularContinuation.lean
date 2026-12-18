-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularLimit
import TiltedIsing.Impl.RG.ReferenceDensityAnalyticExtension
import Mathlib.Tactic

/-! # Continuation for the actual adapted-cutoff annular coefficient -/

public section

open Filter Metric
open scoped FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG

/-- The actual finite-cutoff terminal coefficient paired with a list of
annular Schwartz sources, with the full finite-volume normalization. -/
@[expose] noncomputable def referenceLatticeHigherAnnularCutoff
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
    (N : ℕ) (g : ℂ) : ℂ :=
  let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
  let D := referenceLatticeDatum χ B hB N
  let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  let W A := referenceLatticeCarrierInsertionPolynomial D v
    (referenceLatticeCarrierHigherSourceProduct D sources A)
  referenceTorus_terminalCoefficient (fun A => (W A).eval g) ((W ∅).eval g)

/-- On the constructed common small-coupling domain the fixed-period
higher annular UV limit exists locally uniformly. Its outer limit is zero
along every compact-shape exhaustion, in the cutoff order. -/
theorem referenceLatticeHigherAnnularPairing_nested_zero_smallCoupling
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ {ι : Type} (l : Filter ι)
      (S : ι → Matrix (Fin 2) (Fin 2) ℝ) (_hS : ∀ i, S i ∈ K)
      (V : ι → ℝ) (_hV : ∀ i, 1 ≤ V i),
      let B i := Real.sqrt (V i) • S i
      ∀ (hB : ∀ i, (B i).det ≠ 0) (m : ℕ), 3 ≤ m →
        ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
          (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))),
        (∀ i ω, (0 : ReferenceSamplingPlane) ∉
          tsupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))) →
        let F i := referenceLatticeHigherAnnularCutoff P χ (B i) (hB i) J hcompact
        (∀ i, TendstoLocallyUniformlyOn (F i) 0 atTop (ball 0 ε)) ∧
        ∀ g ∈ ball 0 ε, Tendsto
          (fun i => (atTop : Filter ℕ).limUnder (fun N => F i N g)) l (𝓝 0) := by
  obtain ⟨ε, hε, hlim⟩ :=
    referenceLatticeHigherAnnularPairing_tendsto_zero_smallCoupling P hP hδ hw χ K hK hvol
  refine ⟨ε, hε, ?_⟩
  intro ι l S hS V hV B hB m hm J hcompact haway F
  have hfixed (i : ι) : TendstoLocallyUniformlyOn (F i) 0 atTop (ball 0 ε) := by
    have hi : TendstoUniformlyOn (F i) 0 atTop (closedBall 0 ε) :=
      hlim (S i) (hS i) (V i) (hV i) (hB i) m hm J hcompact haway
    exact (hi.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  refine ⟨hfixed, fun g hg => ?_⟩
  have hzero (i : ι) : (atTop : Filter ℕ).limUnder (fun N => F i N g) = 0 :=
    ((hfixed i).tendsto_at hg).limUnder_eq
  simp only [hzero]
  exact tendsto_const_nhds

/-- The identity theorem for the actual adapted finite-carrier pairing.
An analytic construction identified by cutoff removal on its connected
domain has zero higher annular coefficient everywhere on that domain. -/
theorem referenceLatticeHigherAnnularPairing_tendsto_zero_of_construction
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K) (V : ℝ) (hV : 1 ≤ V)
    (hB : (Real.sqrt V • S).det ≠ 0) (m : ℕ) (hm : 3 ≤ m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
    (haway : ∀ i ω, (0 : ReferenceSamplingPlane) ∉
          tsupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
    (U : Set ℂ) (hU : IsOpen U) (hUpre : IsPreconnected U) (hzero : (0 : ℂ) ∈ U)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (hlim : TendstoLocallyUniformlyOn
      (referenceLatticeHigherAnnularCutoff P χ (Real.sqrt V • S) hB J hcompact) f atTop U) :
    Set.EqOn f 0 U ∧ TendstoLocallyUniformlyOn
      (referenceLatticeHigherAnnularCutoff P χ (Real.sqrt V • S) hB J hcompact) 0 atTop U := by
  obtain ⟨ε, hε, hsmall⟩ :=
    referenceLatticeHigherAnnularPairing_tendsto_zero_smallCoupling P hP hδ hw χ K hK hvol
  have hfixed : TendstoUniformlyOn
      (referenceLatticeHigherAnnularCutoff P χ (Real.sqrt V • S) hB J hcompact)
      0 atTop (closedBall 0 ε) :=
    hsmall S hS V hV hB m hm J hcompact haway
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU 0 hzero
  have heq : Set.EqOn f 0 U := by
    apply referenceDensityAnalyticFunction_eq_zero_of_smallBall U hUpre hzero
      (min ρ ε) (lt_min hρ hε) ((ball_subset_ball (min_le_left _ _)).trans hρU) f hf
    intro g hg hnorm
    exact tendsto_nhds_unique (hlim.tendsto_at hg)
      (hfixed.tendsto_at (mem_closedBall_zero_iff.mpr (hnorm.le.trans (min_le_right _ _))))
  exact ⟨heq, hlim.congr_right heq⟩

/-! ### Statement for Lemma 5.55 [`lem:reference-density-gaussian`]

```lean
theorem referenceLatticeHigherAnnularPairing_nested_zero_smallCoupling
 (P: GMT20WardTorusParameters) {w δ : ℝ}
 (hP: ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw: δ ≤ w)
 (χ : ReferenceLatticeProfile) (K: Set (Matrix (Fin 2) (Fin 2) ℝ))
 (hK: IsCompact K) (hvol: ∀ S ∈ K, referenceLatticeVolume S = 1):
 ∃ ε > (0 : ℝ), ∀ {ι : Type} (l: Filter ι)
 (S: ι → Matrix (Fin 2) (Fin 2) ℝ) (_hS: ∀ i, S i ∈ K)
 (V: ι → ℝ) (_hV: ∀ i, 1 ≤ V i),
 let B i := Real.sqrt (V i) • S i
 ∀ (hB: ∀ i, (B i).det ≠ 0) (m: ℕ), 3 ≤ m →
 ∀ (J: Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
 (hcompact: ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))),
 (∀ i ω, (0 : ReferenceSamplingPlane) ∉
 tsupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))) →
 let F i := referenceLatticeHigherAnnularCutoff P χ (B i) (hB i) J hcompact
 (∀ i, TendstoLocallyUniformlyOn (F i) 0 atTop (ball 0 ε)) ∧
 ∀ g ∈ ball 0 ε, Tendsto
 (fun i => (atTop: Filter ℕ).limUnder (fun N => F i N g)) l (𝓝 0)
```

```lean
theorem referenceLatticeHigherAnnularPairing_tendsto_zero_of_construction
 (P: GMT20WardTorusParameters) {w δ : ℝ}
 (hP: ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw: δ ≤ w)
 (χ : ReferenceLatticeProfile) (K: Set (Matrix (Fin 2) (Fin 2) ℝ))
 (hK: IsCompact K) (hvol: ∀ S ∈ K, referenceLatticeVolume S = 1)
 (S: Matrix (Fin 2) (Fin 2) ℝ) (hS: S ∈ K) (V: ℝ) (hV: 1 ≤ V)
 (hB: (Real.sqrt V • S).det ≠ 0) (m: ℕ) (hm: 3 ≤ m)
 (J: Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
 (hcompact: ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
 (haway: ∀ i ω, (0 : ReferenceSamplingPlane) ∉
 tsupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
 (U: Set ℂ) (hU: IsOpen U) (hUpre: IsPreconnected U) (hzero: (0 : ℂ) ∈ U)
 (f: ℂ → ℂ) (hf: AnalyticOnNhd ℂ f U)
 (hlim: TendstoLocallyUniformlyOn
 (referenceLatticeHigherAnnularCutoff P χ (Real.sqrt V • S) hB J hcompact) f atTop U):
 Set.EqOn f 0 U ∧ TendstoLocallyUniformlyOn
 (referenceLatticeHigherAnnularCutoff P χ (Real.sqrt V • S) hB J hcompact) 0 atTop U
```

The two theorem signatures above record the two steps. In the first,
the common radius precedes the exhaustion and the source list. The inner
limit is taken at a fixed period and the outer limit is along the given
filter. The vanishing inner value makes the outer convergence valid
for every such filter. In both signatures, `hm` is the source-order
constraint and the Fourier hypotheses fix the annular test class.
The finite cutoff coefficient uses the full terminal readout, including
coincident positions. In the second step `U`, `hf`, and `hlim` are
the connected construction domain, its analyticity, and its identification
with the same finite-cutoff readout. The identification with the effective
scale sum is a separate comparison.
-/

end TiltedIsing.Impl.RG
