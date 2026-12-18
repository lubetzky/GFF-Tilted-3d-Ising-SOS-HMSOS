-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastGevrey
public import TiltedIsing.Impl.RG.InfraredCovarianceJetProduct

import Mathlib.Tactic

/-!
# Uniform derivative estimates for the moving fast covariance

The source quotient is smooth across the bare zeros because the moving cutoff is one on common
neighborhoods of those zeros. Away from the neighborhoods, reciprocal Gevrey estimates apply to
the fixed bare dispersion. This gives common coordinate-jet constants on the momentum torus
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped ContDiff Topology

private noncomputable def dressedFamilyFastBareSymbol
    (F : DressedDispersionSourceFastFamily) (k : ℝ × ℝ) : ℂ :=
  F.source.chart.D.μ (physicalPlaneToComplex k)

private theorem dressedFamilyFastSetup_mu_eq
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (k : ℝ × ℝ) :
    (sourceFastSetup F y).mu k = dressedFamilyFastBareSymbol F k := rfl

private theorem momentumTorusDistance_le_translate
    (k p : ℝ × ℝ) (m n : ℤ) :
    momentumTorusDistance k p ≤
      momentumNorm (k.1 - p.1 - 2 * Real.pi * (m : ℝ),
        k.2 - p.2 - 2 * Real.pi * (n : ℝ)) := by
  unfold momentumTorusDistance
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro a ⟨m', n', rfl⟩
    exact momentumNorm_nonneg _
  · exact ⟨m, n, rfl⟩

private theorem momentumTorusDistance_lt_has_translate
    {k p : ℝ × ℝ} {r : ℝ} (h : momentumTorusDistance k p < r) :
    ∃ m n : ℤ,
      momentumNorm (k.1 - p.1 - 2 * Real.pi * (m : ℝ),
        k.2 - p.2 - 2 * Real.pi * (n : ℝ)) < r := by
  let S : Set ℝ := {a | ∃ m n : ℤ,
    a = momentumNorm (k.1 - p.1 - 2 * Real.pi * (m : ℝ),
      k.2 - p.2 - 2 * Real.pi * (n : ℝ))}
  have hne : S.Nonempty := by
    refine ⟨momentumNorm (k - p), 0, 0, ?_⟩
    simp [S, momentumNorm]
  have hbl : BddBelow S := ⟨0, by
    intro a ha
    rcases ha with ⟨m, n, rfl⟩
    exact momentumNorm_nonneg _⟩
  have hInf : sInf S < r := by simpa [momentumTorusDistance, S] using h
  obtain ⟨a, ha, har⟩ := (csInf_lt_iff hbl hne).mp hInf
  rcases ha with ⟨m, n, rfl⟩
  exact ⟨m, n, har⟩

end TiltedIsing.Impl.RG

/-!
## Uniform moving-fast coordinate jets

The neighborhood radius is selected by the common plateau theorem below; the auxiliary local-zero
lemma above is stated with an explicit radius to keep the torus-distance argument reusable.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

theorem DressedDispersionSourceFastFamily.movingFastCovariance_eventuallyZero_of_torusNeighborhood
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (k : ℝ × ℝ) (r : ℝ)
    (hneighborhood : ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
      ∀ k : ℝ × ℝ,
        (momentumTorusDistance k (Complex.equivRealProd (F.source.chart.p 0)) < r ∨
          momentumTorusDistance k (Complex.equivRealProd (F.source.chart.p 1)) < r) →
        movingFastCovarianceSymbol (sourceFastSetup F y) k = 0)
    (hk : momentumTorusDistance k (Complex.equivRealProd (F.source.chart.p 0)) < r ∨
      momentumTorusDistance k (Complex.equivRealProd (F.source.chart.p 1)) < r) :
    movingFastCovarianceSymbol (sourceFastSetup F y) =ᶠ[nhds k] fun _ => (0 : ℂ) := by
  rcases hk with hplus | hminus
  · have htranslate := momentumTorusDistance_lt_has_translate hplus
    rcases htranslate with ⟨m, n, htranslate⟩
    have hcont : Continuous fun z : ℝ × ℝ => momentumNorm
        (z.1 - (Complex.equivRealProd (F.source.chart.p 0)).1 - 2 * Real.pi * (m : ℝ),
          z.2 - (Complex.equivRealProd (F.source.chart.p 0)).2 - 2 * Real.pi * (n : ℝ)) := by
      unfold momentumNorm
      fun_prop
    have hopen : IsOpen {z : ℝ × ℝ | momentumNorm
        (z.1 - (Complex.equivRealProd (F.source.chart.p 0)).1 - 2 * Real.pi * (m : ℝ),
          z.2 - (Complex.equivRealProd (F.source.chart.p 0)).2 - 2 * Real.pi * (n : ℝ)) < r} :=
      isOpen_lt hcont continuous_const
    filter_upwards [hopen.mem_nhds htranslate] with z hz
    have hdist := (momentumTorusDistance_le_translate z
      (Complex.equivRealProd (F.source.chart.p 0)) m n).trans_lt hz
    exact hneighborhood y z (Or.inl hdist)
  · have htranslate := momentumTorusDistance_lt_has_translate hminus
    rcases htranslate with ⟨m, n, htranslate⟩
    have hcont : Continuous fun z : ℝ × ℝ => momentumNorm
        (z.1 - (Complex.equivRealProd (F.source.chart.p 1)).1 - 2 * Real.pi * (m : ℝ),
          z.2 - (Complex.equivRealProd (F.source.chart.p 1)).2 - 2 * Real.pi * (n : ℝ)) := by
      unfold momentumNorm
      fun_prop
    have hopen : IsOpen {z : ℝ × ℝ | momentumNorm
        (z.1 - (Complex.equivRealProd (F.source.chart.p 1)).1 - 2 * Real.pi * (m : ℝ),
          z.2 - (Complex.equivRealProd (F.source.chart.p 1)).2 - 2 * Real.pi * (n : ℝ)) < r} :=
      isOpen_lt hcont continuous_const
    filter_upwards [hopen.mem_nhds htranslate] with z hz
    have hdist := (momentumTorusDistance_le_translate z
      (Complex.equivRealProd (F.source.chart.p 1)) m n).trans_lt hz
    exact hneighborhood y z (Or.inr hdist)

open Filter
open scoped ContDiff Topology

private theorem dressedFamilyFastBareSymbol_contDiff
    (F : DressedDispersionSourceFastFamily) :
    ContDiff ℝ ∞ (dressedFamilyFastBareSymbol F) := by
  change ContDiff ℝ ∞ (fun k : ℝ × ℝ =>
    F.source.chart.D.μ (physicalPlaneToComplex k))
  exact F.source.bareMomentumGevreyTwo.1

private theorem dressedFamilyFastBareSymbol_coordinate_jets
    (F : DressedDispersionSourceFastFamily) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ k a b, ‖shellMultiPartial (dressedFamilyFastBareSymbol F) (a, b) k‖ ≤
        A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨_, A, B, hA, hB, hbound⟩ := F.source.bareMomentumGevreyTwo
  refine ⟨A, B, hA, hB, ?_⟩
  intro k a b
  exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
    (dressedFamilyFastBareSymbol_contDiff F).contDiffOn k (Set.mem_univ k) a b).trans
      (hbound (a + b) k)

private theorem movingFastNumerator_uniform_coordinate_jets
    (F : DressedDispersionSourceFastFamily) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (∀ y, ContDiff ℝ ∞ (fun k =>
        (1 - (physicalDispersionCutoff (sourceFastSetup F y) k : ℝ) : ℂ))) ∧
      ∀ y k a b, ‖shellMultiPartial
        (fun q => (1 - (physicalDispersionCutoff (sourceFastSetup F y) q : ℝ) : ℂ))
        (a, b) k‖ ≤ A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨C, R, hC, hR, hsm, hbound⟩ := F.physicalCutoff_uniformGevreyTwo
  let A := C + 1
  let B := max R 1
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; exact lt_of_lt_of_le (by norm_num) (le_max_right R 1)
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · intro y
    exact contDiff_const.sub (hsm y)
  · intro y k a b
    let f : ℝ × ℝ → ℂ := fun q => (1 -
      (physicalDispersionCutoff (sourceFastSetup F y) q : ℝ) : ℂ)
    have hderiv (n : ℕ) : ‖iteratedFDeriv ℝ n f k‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      cases n with
      | zero =>
          simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one,
            one_pow, mul_one]
          have hcut0 : ‖iteratedFDeriv ℝ 0
              (fun q => (physicalDispersionCutoff (sourceFastSetup F y) q : ℂ)) k‖ ≤ C := by
            simpa using hbound y 0 k
          have hnorm : ‖(1 : ℂ) -
              (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)‖ ≤ 1 + C := by
            calc
              _ ≤ ‖(1 : ℂ)‖ +
                ‖(physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)‖ := norm_sub_le _ _
              _ ≤ 1 + C := by simpa [norm_iteratedFDeriv_zero] using add_le_add_left hcut0 1
          have hnorm' : ‖f k‖ ≤ A := by
            dsimp [f, A]
            linarith
          simpa [norm_iteratedFDeriv_zero] using hnorm'
      | succ n =>
          have horder : ((n + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by
            exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)
          have hcutAt : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) (fun q =>
              (physicalDispersionCutoff (sourceFastSetup F y) q : ℂ)) k :=
            (hsm y).contDiffAt.of_le horder
          have hsub : iteratedFDeriv ℝ (n + 1)
                (fun q => (fun _ : ℝ × ℝ => (1 : ℂ)) q -
                  (fun q => (physicalDispersionCutoff (sourceFastSetup F y) q : ℂ)) q) k =
              iteratedFDeriv ℝ (n + 1) (fun _ : ℝ × ℝ => (1 : ℂ)) k -
                iteratedFDeriv ℝ (n + 1)
                  (fun q => (physicalDispersionCutoff (sourceFastSetup F y) q : ℂ)) k :=
            iteratedFDeriv_sub_apply (i := n + 1)
              (contDiff_const.contDiffAt.of_le horder) hcutAt
          have hEq : f = fun q => (fun _ : ℝ × ℝ => (1 : ℂ)) q -
              (fun q => (physicalDispersionCutoff (sourceFastSetup F y) q : ℂ)) q := by
            funext q
            simp [f]
          rw [hEq, hsub]
          simp only [iteratedFDeriv_succ_const, Pi.zero_apply, zero_sub, norm_neg]
          have hcut := hbound y (n + 1) k
          have hpow : R ^ (n + 1) ≤ B ^ (n + 1) := by
            exact pow_le_pow_left₀ hR.le (le_max_left R 1) _
          calc
            _ ≤ C * B ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2 := by
              exact hcut.trans (by gcongr)
            _ ≤ A * B ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2 := by
              gcongr
              dsimp [A]
              linarith
    have hNcont : ContDiff ℝ ∞ f := contDiff_const.sub (hsm y)
    have hcoordinate := shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
      hNcont.contDiffOn k (Set.mem_univ k) a b
    exact hcoordinate.trans (hderiv (a + b))

/-- Every fixed-order coordinate derivative of the moving fast multiplier has one pair of
factorial-square constants on the full source parameter ball and the full momentum square. This is
the derivative estimate from which the uniform spatial decay in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`] follows. -/
theorem DressedDispersionSourceFastFamily.movingFastCovariance_uniform_coordinate_jets
    (F : DressedDispersionSourceFastFamily) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
        ∀ k ∈ physicalMomentumFundamentalSquare, ∀ a b,
          ‖shellMultiPartial
            (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, b) k‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨r, hr, hzero⟩ := F.movingFastCovariance_zero_torusNeighborhoods
  obtain ⟨δ, hδ, hlower⟩ := F.source.bareMomentumOffZeroLowerBound r hr
  obtain ⟨An, Bn, hAn, hBn, hNsmooth, hNjet⟩ := movingFastNumerator_uniform_coordinate_jets F
  obtain ⟨Aμ, Bμ, hAμ, hBμ, hμjet⟩ := dressedFamilyFastBareSymbol_coordinate_jets F
  let S := max Bn (4 * Bμ * (1 + δ⁻¹ * Aμ))
  have hS : 0 < S := by dsimp [S]; positivity
  let A := An * δ⁻¹
  let B := 2 * S
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A, B, hA, hB, ?_⟩
  intro y k hk a b
  rcases lt_or_ge (momentumTorusDistance k
      (Complex.equivRealProd (F.source.chart.p 0))) r with hplus | hplus
  · have hnear := F.movingFastCovariance_eventuallyZero_of_torusNeighborhood
      y k r hzero (Or.inl hplus)
    have hvanish : shellMultiPartial
        (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, b) k = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hnear)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hvanish, norm_zero]
    positivity
  · rcases lt_or_ge (momentumTorusDistance k
        (Complex.equivRealProd (F.source.chart.p 1))) r with hminus | hminus
    · have hnear := F.movingFastCovariance_eventuallyZero_of_torusNeighborhood
        y k r hzero (Or.inr hminus)
      have hvanish : shellMultiPartial
          (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, b) k = 0 := by
        simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
          ← infraredDirectionalJet_eq_partialY]
        rw [(infraredDirectionalJet_congr (1, 0) a
          (infraredDirectionalJet_congr (0, 1) b hnear)).eq_of_nhds]
        simp [infraredDirectionalJet_const]
      rw [hvanish, norm_zero]
      positivity
    · have hlow := hlower k hplus hminus
      change δ ≤ ‖dressedFamilyFastBareSymbol F k‖ at hlow
      have hμnonzero : dressedFamilyFastBareSymbol F k ≠ 0 := by
        intro hz
        have hnorm : ‖dressedFamilyFastBareSymbol F k‖ = 0 := by simp [hz]
        rw [hnorm] at hlow
        linarith [hδ]
      let U := {q : ℝ × ℝ | dressedFamilyFastBareSymbol F q ≠ 0}
      have hU : IsOpen U :=
        isOpen_ne_fun (dressedFamilyFastBareSymbol_contDiff F).continuous continuous_const
      have hmem : k ∈ U := hμnonzero
      have hμlower : δ ≤ ‖dressedFamilyFastBareSymbol F k‖ := by
        simpa [dressedFamilyFastBareSymbol] using hlow
      have hrec := shellMultiPartial_inverse_gevreyTwo hU
        (dressedFamilyFastBareSymbol_contDiff F).contDiffOn (fun _ hx => hx)
        k hmem δ Aμ Bμ hδ hAμ hBμ hμlower (fun i j => hμjet k i j)
      have hdenSmooth : ContDiffOn ℝ ∞ (fun q => (dressedFamilyFastBareSymbol F q)⁻¹) U :=
        (dressedFamilyFastBareSymbol_contDiff F).contDiffOn.inv (fun _ hx => hx)
      let g : ℝ × ℝ → ℂ := fun q =>
        (1 - (physicalDispersionCutoff (sourceFastSetup F y) q : ℝ) : ℂ) *
          (dressedFamilyFastBareSymbol F q)⁻¹
      have hquot : movingFastCovarianceSymbol (sourceFastSetup F y) =ᶠ[nhds k] g := by
        filter_upwards [hU.mem_nhds hmem] with q hq
        rw [movingFastCovariance_sourceFormula (sourceFastSetup F y) q
          (dressedFamilyFastSetup_mu_eq F y q ▸ hq)]
        simp [g, dressedFamilyFastSetup_mu_eq, div_eq_mul_inv]
      have hjetEq (a b : ℕ) :
          shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, b) k =
            shellMultiPartial g (a, b) k := by
        simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
          ← infraredDirectionalJet_eq_partialY]
        rw [(infraredDirectionalJet_congr (1, 0) a
          (infraredDirectionalJet_congr (0, 1) b hquot)).eq_of_nhds]
      rw [hjetEq]
      apply shellMultiPartial_mul_gevreyTwo_bound hU
        (hNsmooth y).contDiffOn hdenSmooth k hmem An δ⁻¹ S
        hAn.le (by positivity) hS.le
      · intro i j
        have hcut := hNjet y k i j
        exact hcut.trans (by gcongr; exact le_max_left Bn _)
      · intro i j
        have hri := hrec i j
        exact hri.trans (by gcongr; exact le_max_right Bn _)

end TiltedIsing.Impl.RG

/-!
## Moving-fast uniform coordinate-jet helper

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFastFamily.movingFastCovariance_uniform_coordinate_jets
    (F : DressedDispersionSourceFastFamily) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
        ∀ k ∈ physicalMomentumFundamentalSquare, ∀ a b,
          ‖shellMultiPartial
            (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, b) k‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2
```

* Source hypotheses on the bare symbol, cutoff, zeros, and off-zero lower bound are exactly those
  fields of `F.source` (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* The parameter quantifier is `y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar`.
* Momentum on the source torus is restricted to `physicalMomentumFundamentalSquare`.
* Every pair of coordinate derivative orders is quantified by `∀ a b`.
* Uniform factorial-square coordinate derivative control is the conclusion, a precursor to the
  uniform spatial decay clause in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`].

This is a conditional helper for the aggregate node, not the aggregate node itself.
-/

