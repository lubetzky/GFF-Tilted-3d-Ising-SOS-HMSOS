-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedCumulantReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # The joint potential on the marked source pair -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Testing the actual two marked sources with a joint potential is
the positionwise two-density cumulant integrated with that potential.
The marked marginal is determined by separated bounded source tests. -/
theorem referenceUV_torusRestoredCoefficient_pair_markedSourcePotential_of_colors
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (colors : Fin 2 → Bool)
    (w : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L → ℂ) (hw : Continuous w) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ colors
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D (colors 0) z.1)) (mark 1) (D (colors 1) z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (w (referenceUV_appendedSourcePositions L x 0, referenceUV_appendedSourcePositions L x 1)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, w z • K z) := by
  classical
  intro T χ' φ₀ C m μ W mark D K Q G
  let A := Fin u.card → Bool × Bool
  let X := (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ
  let B := ContinuousLinearMap.mul ℝ ℂ
  let H (β : A) := referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j
  let read := ((monomialBasis d).coord u).toContinuousLinearMap
  let c := ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹
  let parse (z : Fin 2 → T) : T × T := (z 0,z 1)
  let F (z : Fin 2 → T) := c * read (K (parse z))
  let marks := referenceUV_appendedSourcePositions (f := u.card) (q := q) (k := 2) L
  have hparse : Continuous parse := (continuous_apply _).prodMk (continuous_apply _)
  have hm := referenceUV_appendedSourcePositions_measurable (f := u.card) (q := q) (k := 2) L
  let pot (z : Fin 2 → T) := w (parse z)
  have hPot : Continuous pot := hw.comp hparse
  obtain ⟨K₀,hK₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hbound (z : Fin 2 → T) : ‖pot z‖ ≤ K₀ := hK₀ _ (Set.mem_univ _)
  haveI (β : A) : IsFiniteMeasure (H β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ' β M h n j
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have hG (β : A) : (H β).Integrable (G β) := by
    have h := referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb
    obtain ⟨K,hK⟩ := h.2
    let keep (x : X) (i : Fin u.card ⊕ Fin q) := x (i.map id (Fin.castAdd 2))
    have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
    exact Integrable.of_bound (h.1.comp hkeep).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK (keep x))
  have hD (ω : Bool) : Continuous (D ω) :=
    (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
      (referenceUV_densityOnTorus_continuous L hL M ω)
  have hK : Continuous K := by
    unfold K
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    by_cases h₁ : i = mark 1
    · subst i
      simp only [Function.update_self]
      exact (hD (colors 1)).comp continuous_snd
    · simp only [Function.update_of_ne h₁]
      by_cases h₀ : i = mark 0
      · subst i
        simp only [Function.update_self]
        exact (hD (colors 0)).comp continuous_fst
      · simpa only [Function.update_of_ne h₀] using
          (continuous_const : Continuous fun _ : T × T => W i)
  have hF : Integrable F := ((read.continuous.comp (hK.comp hparse)).const_mul c).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have integrate (U : T × T → ℂ) (hU : Continuous U) :
      (∫ z : Fin 2 → T, U (parse z) * F z) =
        c * read (∫ z : T × T, U z • K z) := by
    have hi : Integrable (fun z : T × T => U z • K z) :=
      (hU.smul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ z : T × T, U z * (c * read (K z)) :=
        (volume_preserving_finTwoArrow (α := T)).integral_comp' _
      _ = c * read (∫ z : T × T, U z • K z) := by
        rw [← read.integral_comp_comm hi, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [Function.comp_def, map_smul, smul_eq_mul]
        ring
  have hprod (φm : Fin 2 → T → ℝ) (hφm : ∀ i, Continuous (φm i))
      (hbm : ∀ i z, 0 ≤ φm i z ∧ φm i z ≤ 1) :
      (∑ a, ∫ᵛ x, ((∏ i, φm i (marks x i) : ℝ) : ℂ) * G a x ∂[B; H a]) =
      ∫ z : Fin 2 → T, ((∏ i, φm i (z i) : ℝ) : ℂ) * F z := by
    let ψ (i : Fin 2) (z : T) := (φm i z : ℂ)
    have hψ (i : Fin 2) : Continuous (ψ i) := Complex.continuous_ofReal.comp (hφm i)
    have hbψ (i : Fin 2) (z : T) : ‖ψ i z‖ ≤ 1 := by
      simp [ψ, Real.norm_eq_abs, abs_of_nonneg (hbm i z).1, (hbm i z).2]
    let U (z : T × T) := ψ 0 z.1 * ψ 1 z.2
    have hU : Continuous U := ((hψ 0).comp continuous_fst).mul ((hψ 1).comp continuous_snd)
    have h := referenceUV_torusRestoredCoefficient_pair_twoMarkedSources_of_colors (r := r) L hL M h n v hv hev
      χ φ hφ hb u j P colors ψ hψ hbψ
    dsimp only at h
    have h' := integrate U hU
    simp only [Fin.prod_univ_two, Complex.ofReal_mul] at h ⊢
    change _ = c * read (∫ z : T × T, U z • K z) at h
    exact h.trans h'.symm
  exact (referenceUV_sum_pair_markedDensity_of_productTests H volume F hF marks hm G hG hprod pot
    hPot.measurable K₀ hbound).trans (integrate w hw)

set_option backward.isDefEq.respectTransparency false in
/-- The joint spatial readout for the opposite chiralities of the interaction. -/
theorem referenceUV_torusRestoredCoefficient_pair_markedSourcePotential
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (w : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L → ℂ) (hw : Continuous w) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D true z.1)) (mark 1) (D false z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (w (referenceUV_appendedSourcePositions L x 0, referenceUV_appendedSourcePositions L x 1)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, w z • K z) :=
  referenceUV_torusRestoredCoefficient_pair_markedSourcePotential_of_colors (r := r) L hL M h n v hv hev χ φ hφ hb u j P
    (fun i => decide (i = 0)) w hw

end TiltedIsing.Impl.RG
