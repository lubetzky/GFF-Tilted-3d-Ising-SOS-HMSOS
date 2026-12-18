-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedSourceMarginal
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Fixed-degree readout of a product of marked kernels -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem markedWord_mem_exteriorPower {f q d : ℕ}
    (β : Fin f → Bool × Bool) (Q : (Bool × Bool) → (ℝ × ℝ) → GeneratorSpace d)
    (φ : Fin q → ℝ × ℝ → ℂ) (x : (Fin f ⊕ Fin (q+1)) → ℝ × ℝ) :
    referenceUV_exteriorMarkedWord β Q φ x ∈ ⋀[ℂ]^f (GeneratorSpace d) :=
  Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range _ _ ⟨_, rfl⟩)

private theorem homogeneous_eq_sum_basis {f d : ℕ} (A : Algebra d)
    (hA : A ∈ ⋀[ℂ]^f (GeneratorSpace d)) :
    A = ∑ i : {i : Finset (Fin (2*d)) // i.card = f},
      (monomialBasis d).coord i.val A • (monomialBasis d) i.val := by
  classical
  let g (i : Finset (Fin (2*d))) := (monomialBasis d).coord i A • (monomialBasis d) i
  change A = ∑ i : {i : Finset (Fin (2*d)) // i.card = f}, g i.val
  rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter]
  rw [Finset.sum_filter]
  refine ((monomialBasis d).sum_repr A).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.card = f
  · simp [hi, g]
  · simp [hi, g, monomialBasis_repr_eq_zero_of_mem_exteriorPower A hA i (Ne.symm hi)]

/-- Read the product of two homogeneous exterior words in their
own monomial coordinates, before any bounds or projections. -/
theorem referenceUV_exteriorMarkedWord_mul_coord
    {f₁ f₂ q₁ q₂ d : ℕ} (u : Finset (Fin (2*d)))
    (β₁ : Fin f₁ → Bool × Bool) (β₂ : Fin f₂ → Bool × Bool)
    (Q : (Bool × Bool) → (ℝ × ℝ) → GeneratorSpace d)
    (φ₁ : Fin q₁ → ℝ × ℝ → ℂ) (φ₂ : Fin q₂ → ℝ × ℝ → ℂ)
    (x : (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) (y : (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) :
    let a := referenceUV_exteriorMarkedWord β₁ Q φ₁ x
    let b := referenceUV_exteriorMarkedWord β₂ Q φ₂ y
    (monomialBasis d).coord u (a*b) =
      ∑ i : {i : Finset (Fin (2*d)) // i.card = f₁},
      ∑ j : {j : Finset (Fin (2*d)) // j.card = f₂},
        (monomialBasis d).coord u ((monomialBasis d) i.val * (monomialBasis d) j.val) *
          ((monomialBasis d).coord i.val a * (monomialBasis d).coord j.val b) := by
  intro a b
  have ha : a ∈ ⋀[ℂ]^f₁ (GeneratorSpace d) := markedWord_mem_exteriorPower β₁ Q φ₁ x
  have hb : b ∈ ⋀[ℂ]^f₂ (GeneratorSpace d) := markedWord_mem_exteriorPower β₂ Q φ₂ y
  conv_lhs => rw [homogeneous_eq_sum_basis a ha, homogeneous_eq_sum_basis b hb]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-degree exterior pairing of the restored product is
the product of the two marked exterior components, integrated against
the potential. Both independent incoming measures retain their atoms. -/
theorem referenceUV_torusRestoredMarkedProduct_pair_exterior
    {r₁ r₂ q₁ q₂ f₁ f₂ d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ₁ : Fin q₁ → Bool) (χ₂ : Fin q₂ → Bool)
    (φ₁ : Fin q₁ → ℝ × ℝ → ℂ) (φ₂ : Fin q₂ → ℝ × ℝ → ℂ)
    (hφ₁ : ∀ i, Continuous (φ₁ i)) (hφ₂ : ∀ i, Continuous (φ₂ i))
    (hb₁ : ∀ i x, ‖φ₁ i x‖ ≤ 1) (hb₂ : ∀ i x, ‖φ₂ i x‖ ≤ 1)
    (u : Finset (Fin (2*d)))
    (j₁ : Fin f₁ ⊕ Fin (q₁+1)) (j₂ : Fin f₂ ⊕ Fin (q₂+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let S := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ₁' := Fin.addCases χ₁ (fun _ : Fin 1 => true)
    let χ₂' := Fin.addCases χ₂ (fun _ : Fin 1 => false)
    let W₁ := fun β => referenceUV_torusRestoredCoefficient (r := r₁) L hL v χ₁' β M h n j₁
    let W₂ := fun β => referenceUV_torusRestoredCoefficient (r := r₂) L hL v χ₂' β M h n j₂
    let F := referenceUV_torusOneMarkedCumulant (r := r₁) L hL M h n v χ₁ φ₁ P true
    let G := referenceUV_torusOneMarkedCumulant (r := r₂) L hL M h n v χ₂ φ₂ P false
    let E (f : ℕ) (A : Algebra d) :=
      ∑ i : {i : Finset (Fin (2*d)) // i.card = f}, (monomialBasis d).coord i.val A • (monomialBasis d) i.val
    let c₁ := ((r₁.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹
    let c₂ := ((r₂.factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹
    (∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q
      (Fin.append φ₁ φ₂) x ∂[B; referenceUV_restoredSourceProduct L v (W₁ β₁) (W₂ β₂)]) =
      c₁*c₂ * (monomialBasis d).coord u (∫ z : S × S, v (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2))) := by
  classical
  intro S B Q χ₁' χ₂' W₁ W₂ F G E c₁ c₂
  let A := Fin f₁ → Bool × Bool
  let D := Fin f₂ → Bool × Bool
  let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
  let I := {i : Finset (Fin (2*d)) // i.card = f₁}
  let J := {j : Finset (Fin (2*d)) // j.card = f₂}
  let p (x : X) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₁)))
  let q (x : Y) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₂)))
  let V (z : X × Y) := v (p z.1-q z.2)
  let b := monomialBasis d
  let e (i : I) (j : J) := b.coord u (b i.val * b j.val)
  let a₁ (i : I) (β : A) (x : X) := b.coord i.val (referenceUV_exteriorMarkedWord β Q φ₁ x)
  let a₂ (j : J) (β : D) (x : Y) := b.coord j.val (referenceUV_exteriorMarkedWord β Q φ₂ x)
  let test (i : I) (j : J) (β₁ : A) (β₂ : D) (z : X × Y) :=
    V z * (a₁ i β₁ z.1 * a₂ j β₂ z.2)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let T := P.toContinuousLinearMap
    exact ⟨‖T‖*K, fun x => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  haveI (β : A) : IsFiniteMeasure (W₁ β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ₁' β M h n j₁
  haveI (β : D) : IsFiniteMeasure (W₂ β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ₂' β M h n j₂
  have h₁ (i : I) (β : A) : (W₁ β).Integrable (a₁ i β) := by
    obtain ⟨i, hi⟩ := i
    subst f₁
    exact referenceUV_exteriorMarkedWord_coord_integrable i β Q hQ hQB φ₁
      (fun k => (hφ₁ k).measurable) hb₁ _
  have h₂ (j : J) (β : D) : (W₂ β).Integrable (a₂ j β) := by
    obtain ⟨j, hj⟩ := j
    subst f₂
    exact referenceUV_exteriorMarkedWord_coord_integrable j β Q hQ hQB φ₂
      (fun k => (hφ₂ k).measurable) hb₂ _
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hp : Measurable p := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hq : Measurable q := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hV : Measurable V := hv.measurable.comp ((hp.comp measurable_fst).sub (hq.comp measurable_snd))
  have hi (i : I) (j : J) (β₁ : A) (β₂ : D) : ((W₁ β₁).prod (W₂ β₂) B).Integrable (test i j β₁ β₂) := by
    apply (((h₁ i β₁).mul_prod (h₂ j β₂)).bdd_mul hV.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => hK (p z.1-q z.2) (Set.mem_univ _)))).prod_vectorMeasure
  have hpair (β₁ : A) (β₂ : D) :
      (∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q
        (Fin.append φ₁ φ₂) x ∂[B; referenceUV_restoredSourceProduct L v (W₁ β₁) (W₂ β₂)]) =
      ∑ i : I, ∑ j : J, e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := by
    rw [referenceUV_restoredSourceProduct_pair_exterior L v hv _ _ u β₁ β₂ Q hQ hQB φ₁ φ₂
      (fun k => (hφ₁ k).measurable) (fun k => (hφ₂ k).measurable) hb₁ hb₂]
    have hEq (z : X × Y) :
        b.coord u (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
         v (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂)))) =
         ∑ i : I, ∑ j : J, e i j * test i j β₁ β₂ z := by
      rw [referenceUV_exteriorMarkedWord_mul_coord, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv' (x y : ℝ × ℝ) : referenceUV_toSquareTorus L (x-y) =
          referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L y :=
        Prod.ext (AddCircle.coe_sub L x.1 y.1) (AddCircle.coe_sub L x.2 y.2)
      rw [hv']
      dsimp only [e, test, V, p, q, a₁, a₂, b]
      ring
    change (∫ᵛ z : X × Y, b.coord u
        (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
        v (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂))))
        ∂[B; (W₁ β₁).prod (W₂ β₂) B]) = _
    rw [show (fun z : X × Y => b.coord u
        (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
        v (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂))))) =
      (fun z => ∑ i : I, ∑ j : J, e i j * test i j β₁ β₂ z) from funext hEq]
    rw [VectorMeasure.integral_finsetSum (B := B) (f := fun i z =>
      ∑ j : J, e i j * test i j β₁ β₂ z) Finset.univ (fun i _ =>
      VectorMeasure.Integrable.fun_finsetSum _ (fun j _ => (hi i j β₁ β₂).const_mul _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [VectorMeasure.integral_finsetSum (B := B) (f := fun j z =>
      e i j * test i j β₁ β₂ z) Finset.univ (fun j _ => (hi i j β₁ β₂).const_mul _)]
    exact Finset.sum_congr rfl fun j _ => referenceUV_pair_const_mul _ _ (hi i j β₁ β₂) _
  have hcoord (i : I) (j : J) :
      (∑ β₁ : A, ∑ β₂ : D, ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B]) =
      ∫ z : S × S, v (z.1-z.2) * ((c₁ * b.coord i.val (F z.1)) * (c₂ * b.coord j.val (G z.2))) := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    subst f₁
    subst f₂
    exact referenceUV_torusMarkedSourceProduct_pair_coords (r₁ := r₁) (r₂ := r₂)
      L hL M h n v hv hev χ₁ χ₂ φ₁ φ₂ hφ₁ hφ₂ hb₁ hb₂ i j j₁ j₂ P
  simp_rw [hpair]
  calc
    _ = ∑ i : I, ∑ j : J, e i j *
        ∑ β₁ : A, ∑ β₂ : D, ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := by
      simp only [Finset.mul_sum]
      calc
        _ = ∑ β₁ : A, ∑ i : I, ∑ β₂ : D, ∑ j : J,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] :=
          Finset.sum_congr rfl fun β₁ _ => Finset.sum_comm
        _ = ∑ i : I, ∑ β₁ : A, ∑ β₂ : D, ∑ j : J,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := Finset.sum_comm
        _ = ∑ i : I, ∑ β₁ : A, ∑ j : J, ∑ β₂ : D,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β₁ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp_rw [hcoord]
      have hF : Continuous F := referenceUV_torusOneMarkedCumulant_continuous L hL M h n v χ₁ φ₁ P true
      have hG : Continuous G := referenceUV_torusOneMarkedCumulant_continuous L hL M h n v χ₂ φ₂ P false
      let zterm (i : I) (j : J) (z : S × S) :=
        e i j * (v (z.1-z.2) * ((c₁ * b.coord i.val (F z.1)) * (c₂ * b.coord j.val (G z.2))))
      have hz (i : I) (j : J) : Continuous (zterm i j) := by
        exact continuous_const.mul (((hv.comp (continuous_fst.sub continuous_snd))).mul
          ((continuous_const.mul ((b.coord i.val).continuous_of_finiteDimensional.comp (hF.comp continuous_fst))).mul
            (continuous_const.mul ((b.coord j.val).continuous_of_finiteDimensional.comp (hG.comp continuous_snd)))))
      have hzi (i : I) (j : J) : Integrable (zterm i j) :=
        (hz i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [← integral_const_mul]
      change (∑ i : I, ∑ j : J, ∫ z, zterm i j z) = _
      have hxi (i : I) : (∑ j : J, ∫ z, zterm i j z) = ∫ z, ∑ j : J, zterm i j z :=
        (integral_finsetSum _ (fun j _ => hzi i j)).symm
      simp_rw [hxi]
      rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hzi i j))]
      let T := (b.coord u).toContinuousLinearMap
      have hE (f : ℕ) : Continuous (E f) :=
        continuous_finset_sum _ (fun i _ => (b.coord i.val).continuous_of_finiteDimensional.smul continuous_const)
      have hT : Integrable (fun z : S × S => v (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2))) := by
        exact ((hv.comp (continuous_fst.sub continuous_snd)).smul
          (((hE f₁).comp (hF.comp continuous_fst)).mul ((hE f₂).comp (hG.comp continuous_snd)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change _ = c₁*c₂ * T (∫ z : S × S, v (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2)))
      rw [← T.integral_comp_comm hT, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp only [Function.comp_def, T, E, zterm, e]
      simp only [map_smul, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc,
        mul_smul_comm, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [LinearMap.coe_toContinuousLinearMap', b]
      ring

end TiltedIsing.Impl.RG
