-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSingleMarkedReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceVanishing
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # Vanishing of a single marked source at scalar exterior degree -/

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem continuous_eq_zero_of_boundedComplexTests
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [MeasureSpace T] [BorelSpace T]
    [IsFiniteMeasure (volume : Measure T)] [(volume : Measure T).IsOpenPosMeasure]
    (s : T → ℂ) (hs : Continuous s)
    (h : ∀ ψ : T → ℂ, Continuous ψ → (∀ z, ‖ψ z‖ ≤ 1) → (∫ z, ψ z * s z) = 0) :
    s = 0 := by
  classical
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  let A := max R 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  let ψ (z : T) := conj (s z) / (A : ℂ)
  have hψ : Continuous ψ := (Complex.continuous_conj.comp hs).div_const _
  have hb (z : T) : ‖ψ z‖ ≤ 1 := by
    unfold ψ
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hA.le]
    exact (div_le_one hA).mpr ((hR z (Set.mem_univ _)).trans (le_max_left _ _))
  have hI : Integrable (fun z => ψ z*s z) :=
    (hψ.mul hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ z : T, Complex.normSq (s z)/A) = 0 := by
    have he := congrArg Complex.re (h ψ hψ hb)
    change Complex.reCLM (∫ z : T, ψ z*s z) = 0 at he
    rw [← Complex.reCLM.integral_comp_comm hI] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards [] with z
    change _ = (conj (s z) / (A : ℂ) * s z).re
    rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_div]
    simp
  have hc : Continuous (fun z => Complex.normSq (s z)/A) :=
    (Complex.continuous_normSq.comp hs).div_const _
  have hi : Integrable (fun z => Complex.normSq (s z)/A) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAE := (integral_eq_zero_iff_of_nonneg
    (fun z => div_nonneg (Complex.normSq_nonneg _) hA.le) hi).mp hzero
  apply Measure.eq_of_ae_eq (μ := (volume : Measure T)) _ hs continuous_zero
  filter_upwards [hAE] with z hz
  change Complex.normSq (s z)/A = 0 at hz
  exact Complex.normSq_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hA.ne')

set_option backward.isDefEq.respectTransparency false in
/-- The scalar exterior component of a single pointwise marked
source is zero. This is the (W_{0,1}) cancellation needed before
forming the product part of the coupling derivative. -/
theorem referenceUV_torusMarkedOneSource_scalar_eq_zero
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) :
    let T := ReferenceUVSquareTorus L
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω)
    let φ := Fin.addCases (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(0+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (0+1) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL M v χ φ i x ∂μ i)
    let mark := (finSumFinEquiv (m := r) (n := 0+1)) (.inr (Fin.natAdd 0 (0 : Fin 1)))
    let D := fun z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
    let K := fun z : T => gaussianCovarianceJointCumulant C (Function.update W mark (D z))
    ∀ z : T, (monomialBasis d).coord ∅ (K z) = 0 := by
  classical
  intro T χ φ C m μ W mark D K
  let read := ((monomialBasis d).coord ∅).toContinuousLinearMap
  let s (z : T) := read (K z)
  have hD : Continuous D := (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
    (referenceUV_densityOnTorus_continuous L hL M ω)
  have hK : Continuous K := by
    unfold K
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    by_cases h : i = mark
    · subst i
      simpa using hD
    · simpa only [Function.update_of_ne h] using (continuous_const : Continuous fun _ : T => W i)
  have hs : Continuous s := read.continuous.comp hK
  have h₀ : referenceUV_restoreCoefficient (f := 0) (q := 1) L 0 = 0 := by
    let Z : VectorMeasure ((Fin 0 ⊕ Fin 1) → ℝ × ℝ) ℂ := 0
    haveI : IsFiniteMeasure Z.variation := ⟨by simp [Z]⟩
    have h := referenceUV_restoreCoefficient_add L Z Z
    change referenceUV_restoreCoefficient (f := 0) (q := 1) L (0+0) =
      referenceUV_restoreCoefficient (f := 0) (q := 1) L 0 +
        referenceUV_restoreCoefficient (f := 0) (q := 1) L 0 at h
    rw [zero_add] at h
    exact add_left_cancel (show referenceUV_restoreCoefficient L 0 + 0 =
      referenceUV_restoreCoefficient (f := 0) (q := 1) L 0 +
        referenceUV_restoreCoefficient L 0 from (add_zero _).trans h) |>.symm
  haveI : Nonempty (Fin (r+1)) := ⟨⟨0, by omega⟩⟩
  have hW (β : Fin 0 → Bool × Bool) :
      referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n (.inr 0) = 0 := by
    rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v hv,
      referenceUV_torusCoefficient_oneSourceScalar_eq_zero L hL v hv hev χ β M h n hM]
    exact h₀
  have h (ψ : T → ℂ) (hψ : Continuous ψ) (hb : ∀ z, ‖ψ z‖ ≤ 1) : (∫ z, ψ z*s z) = 0 := by
    have H := referenceUV_torusRestoredCoefficient_pair_oneMarkedSource (r := r) L hL M h n
      v hv hev (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (∅ : Finset (Fin (2*d))) (.inr 0) P ω ψ hψ hb
    dsimp only at H
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    change (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x,
      ψ (referenceUV_appendedSourcePositions L x (0 : Fin 1)) *
        referenceUV_exteriorCoefficientTest (∅ : Finset (Fin (2*d))) β Q
          (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) (fun i : Fin 0 ⊕ Fin 0 => x (i.map id (Fin.castAdd 1)))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n (Sum.inr 0)]) =
      ((r.factorial : ℂ)*((0+1).factorial : ℂ))⁻¹ * read (∫ z : T, ψ z • K z) at H
    simp only [hW, VectorMeasure.integral_zero_vectorMeasure, Finset.sum_const_zero] at H
    have hr : ((r.factorial : ℂ)*((0+1).factorial : ℂ))⁻¹ ≠ 0 := by
      apply inv_ne_zero
      exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
        (by exact_mod_cast Nat.factorial_ne_zero (0+1))
    have hzero := (mul_eq_zero.mp H.symm).resolve_left hr
    have hi : Integrable (fun z : T => ψ z • K z) :=
      (hψ.smul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← read.integral_comp_comm hi] at hzero
    simpa only [Function.comp_def, map_smul, smul_eq_mul, s] using hzero
  exact fun z => congrFun (continuous_eq_zero_of_boundedComplexTests s hs h) z

/-- The product of two even exterior polynomials with zero scalar
components has zero quadratic component. This is applied to the
two opposite-source factors in the quadratic coupling derivative. -/
theorem referenceUV_quadraticCoord_mul_eq_zero_of_even_scalarZero
    {d : ℕ} (A B : Algebra d) (hA : GrassmannEven A) (hB : GrassmannEven B)
    (a : (monomialBasis d).coord ∅ A = 0) (b : (monomialBasis d).coord ∅ B = 0)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) :
    (monomialBasis d).coord u (A*B) = 0 := by
  classical
  let basis := monomialBasis d
  rw [← basis.sum_repr A, ← basis.sum_repr B, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases hs₀ : s.card = 0
  · have hs : s = ∅ := Finset.card_eq_zero.mp hs₀
    subst s
    have ha : basis.repr A ∅ = 0 := a
    rw [ha, zero_smul, zero_mul, map_zero]
  by_cases ht₀ : t.card = 0
  · have ht : t = ∅ := Finset.card_eq_zero.mp ht₀
    subst t
    have hb : basis.repr B ∅ = 0 := b
    rw [hb, zero_smul, mul_zero, map_zero]
  by_cases hs : Even s.card
  swap
  · rw [show basis.repr A s = 0 from hA s hs, zero_smul, zero_mul, map_zero]
  by_cases ht : Even t.card
  swap
  · rw [show basis.repr B t = 0 from hB t ht, zero_smul, mul_zero, map_zero]
  have hs₂ : 2 ≤ s.card := by
    obtain ⟨k,hk⟩ := hs
    omega
  have ht₂ : 2 ≤ t.card := by
    obtain ⟨k,hk⟩ := ht
    omega
  have hm : basis s*basis t ∈ ⋀[ℂ]^(s.card+t.card) (GeneratorSpace d) :=
    SetLike.GradedMul.mul_mem (monomialBasis_mem_exteriorPower s) (monomialBasis_mem_exteriorPower t)
  have hz : basis.coord u (basis s*basis t) = 0 :=
    monomialBasis_repr_eq_zero_of_mem_exteriorPower _ hm u (by omega)
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hz, smul_zero, smul_zero]

end TiltedIsing.Impl.RG
