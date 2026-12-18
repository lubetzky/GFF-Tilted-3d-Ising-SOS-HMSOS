-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPositionIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
import all TiltedIsing.Impl.RG.ReferenceUVTorusSelectedWedge
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
import all TiltedIsing.Impl.RG.ReferenceUVTorusFourierTestMap
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientChart
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Fourier phase of a selected two-chirality word -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann TiltedIsing.Impl.Reference

/-- The phase for an ordered black and white probe with the same
antiperiodic mode index. The source coordinates are spectators. -/
@[expose] noncomputable def referenceUV_bilinearPhase {q : ℕ} (L : ℝ)
    (k : ℤ × ℤ) (i j : Fin 2) (y : (Fin 2 ⊕ Fin q) → ℝ × ℝ) : ℂ :=
  Complex.exp (referenceDensityTorusRawFourierPhase L k (y (.inl i) - y (.inl j)))

theorem referenceUV_bilinearPhase_continuous {q : ℕ} (L : ℝ)
    (k : ℤ × ℤ) (i j : Fin 2) : Continuous (referenceUV_bilinearPhase (q := q) L k i j) := by
  unfold referenceUV_bilinearPhase referenceDensityTorusRawFourierPhase
  fun_prop

theorem referenceUV_bilinearPhase_norm {q : ℕ} (L : ℝ)
    (k : ℤ × ℤ) (i j : Fin 2) (y : (Fin 2 ⊕ Fin q) → ℝ × ℝ) :
    ‖referenceUV_bilinearPhase L k i j y‖ = 1 := by
  simp [referenceUV_bilinearPhase, referenceDensityTorusRawFourierPhase,
    Complex.norm_exp, Complex.mul_re]

private theorem bilinearRawPhase_sub (L : ℝ) (k : ℤ × ℤ) (x y : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase L k (x-y) =
      referenceDensityTorusRawFourierPhase L k x + referenceDensityTorusRawFourierPhase L k (-y) := by
  unfold referenceDensityTorusRawFourierPhase
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-- Equal momentum makes the two-leg test invariant under common
translation, and each leg contributes one image sign. -/
theorem referenceUV_bilinearPhase_add_images {q : ℕ} (L : ℝ) (hL : 0 < L)
    (k : ℤ × ℤ) (i j : Fin 2) (hij : i ≠ j)
    (y : (Fin 2 ⊕ Fin q) → ℝ × ℝ) (t : ℝ × ℝ) (a : Fin 2 ⊕ Fin q → ℤ × ℤ) :
    referenceUV_bilinearPhase L k i j
      (fun l => y l + t + referenceUV_imageDisplacement L (a l)) =
        referenceUV_liftSign a * referenceUV_bilinearPhase L k i j y := by
  unfold referenceUV_bilinearPhase
  rw [show y (.inl i) + t + referenceUV_imageDisplacement L (a (.inl i)) -
      (y (.inl j) + t + referenceUV_imageDisplacement L (a (.inl j))) =
      (y (.inl i) - y (.inl j)) + referenceUV_imageDisplacement L (a (.inl i) - a (.inl j)) by
    ext <;> simp [referenceUV_imageDisplacement, Prod.fst_sub, Prod.snd_sub] <;> ring]
  rw [referenceUV_imageDisplacement, referenceTorus_rawPhase_add_image L hL, referenceUV_imageSign_sub]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp_all [referenceUV_liftSign, Fin.prod_univ_two, mul_comm]

/-- Changing the retained probes leaves the scalar spatial logarithm
and multiplies it by the retained exterior coordinate. -/
theorem referenceUV_bilinearSelectedLog_withProbes
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bilinearSelectedCoefficient L v χ s j
    let B := referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j
    B.logDensity L hL M h n x = A.logDensity L hL M h n x *
      (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x)) := by
  intro A B
  have hA : (monomialBasis A.probeSize).coord A.monomial
      (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 :=
    coord_castBlackWedge (Finset.mem_filter.mp s.property).2.2
  rw [A.logDensity_eq_markedSum, B.logDensity_eq_markedSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [ReferenceUVSelectedCoefficient.markedDensity, referenceUV_markedDensity, map_smul,
    smul_eq_mul, hA, mul_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At two retained legs, use the original Fourier vectors in the
retained wedge in the order of the selected word. -/
theorem referenceUV_bilinearSelectedWedge_fourier
    {r q : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q)
    (u : Finset (Fin (2 * Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    (hu : u.card = 2) (s : {s // s ∈ referenceUV_bareSelections r q u.card})
    (j : Fin u.card ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let E := referenceUV_bilinearFourierField L hL M χ
    let B := referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j
    let A := referenceUV_bilinearSelectedCoefficient L v χ s j
    let α := referenceUV_bilinearRetainedWord χ s
    ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x) =
      ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
        let l := Fin.cast hu.symm i
        referenceUV_positionFieldVector L hL M (α l).1 (α l).2 (A.positions x (.inl l))) := by
  intro E B A α
  let hs := (Finset.mem_filter.mp s.property).2.2
  have he (i : Fin B.retainedSlots) : B.retainedProbes x i =
      let l := Fin.cast hs i
      referenceUV_positionFieldVector L hL M (α l).1 (α l).2 (A.positions x (.inl l)) := by
    change referenceUV_positionFieldVector L hL M _ _ _ =
      referenceUV_positionFieldVector L hL M _ _ _
    unfold α referenceUV_bilinearRetainedWord referenceUV_bareRetainedSlot
    rfl
  change ExteriorAlgebra.ιMulti ℂ _ (M := GeneratorSpace
    (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) (B.retainedProbes x) = _
  let F (l : Fin u.card) := referenceUV_positionFieldVector L hL M
    (α l).1 (α l).2 (A.positions x (.inl l))
  exact (congrArg (ExteriorAlgebra.ιMulti ℂ B.retainedSlots) (funext he)).trans
    ((wedge_cast hs F).trans (wedge_cast hu.symm F).symm)

private theorem positionFieldVector_read (L : ℝ) (hL : 0 < L) (M : ℕ)
    (ω c τ b : Bool) (k : ReferenceDensityRetainedMode L hL M) (x : ℝ × ℝ) :
    referenceUV_positionFieldVector L hL M ω c x
      (referenceUV_fieldGeneratorIndex b (referenceDensityTorusFieldModeEquiv L hL M (τ,k))) =
      if (ω,c) = (τ,b) then ((L : ℂ)^2)⁻¹ *
        Complex.exp (referenceDensityTorusRawFourierPhase L k.val (if b then x else -x))
      else 0 := by
  rw [referenceUV_positionFieldVector, referenceUV_colourCombination_read]
  simp only [referenceUV_positionProbe, referenceDensityTorusDecode, Equiv.symm_apply_apply]
  by_cases hb : c = b <;> by_cases hτ : ω = τ
  · subst b
    subst τ
    simp
  · subst b
    simp [hτ, Ne.symm hτ]
  · simp [hb, Ne.symm hb]
  · simp [hb, Ne.symm hb]

/-- A pair of matched mode coordinates reads the black-white word
with its Fourier phase. The white-black order contributes the
exterior sign and reverses the positional phase. -/
theorem referenceUV_bilinearModeWedge_coord (L : ℝ) (hL : 0 < L) (M : ℕ)
    (ω ω' : Bool) (k : ReferenceDensityRetainedMode L hL M)
    {q : ℕ} (α : Fin 2 → Bool × Bool) (y : (Fin 2 ⊕ Fin q) → ℝ × ℝ) :
    let p := referenceUV_fieldGeneratorIndex true (referenceDensityTorusFieldModeEquiv L hL M (ω,k))
    let t := referenceUV_fieldGeneratorIndex false (referenceDensityTorusFieldModeEquiv L hL M (ω',k))
    let V := fun i : Fin 2 => referenceUV_positionFieldVector L hL M (α i).1 (α i).2 (y (.inl i))
    (L : ℂ)^4 * (monomialBasis _).coord {p,t} (ExteriorAlgebra.ιMulti ℂ 2 V) =
      (if α 0 = (ω,true) ∧ α 1 = (ω',false) then referenceUV_bilinearPhase L k.val 0 1 y else 0) -
      (if α 1 = (ω,true) ∧ α 0 = (ω',false) then referenceUV_bilinearPhase L k.val 1 0 y else 0) := by
  intro p t V
  have hpt : p < t := by
    change (referenceDensityTorusFieldModeEquiv L hL M (ω,k)).val <
      Fintype.card (ReferenceDensityTorusFieldMode L hL M) +
        (referenceDensityTorusFieldModeEquiv L hL M (ω',k)).val
    omega
  rw [ιMulti_two]
  rw [coord_pair_ι_mul_ι hpt]
  have hterm (i j : Fin 2) : (L : ℂ)^4 * (V i p * V j t) =
      if α i = (ω,true) ∧ α j = (ω',false)
      then referenceUV_bilinearPhase L k.val i j y else 0 := by
    simp only [V, p, t, positionFieldVector_read, Prod.mk.eta, Bool.false_eq_true,
      ite_false, ite_true]
    by_cases hi : α i = (ω,true) <;> by_cases hj : α j = (ω',false)
    all_goals simp only [hi, hj, ite_true, ite_false, true_and, false_and, and_false,
      mul_zero, zero_mul]
    unfold referenceUV_bilinearPhase
    rw [bilinearRawPhase_sub, Complex.exp_add]
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp
  rw [mul_sub, hterm, mul_comm (V 0 t), hterm]

/-- Test the two possible orders of a black-white mode pair against
a retained word. Words with different field labels give zero. -/
@[expose] noncomputable def referenceUV_bilinearWordPhase {q : ℕ} (L : ℝ)
    (k : ℤ × ℤ) (ω ω' : Bool) (α : Fin 2 → Bool × Bool) (y : (Fin 2 ⊕ Fin q) → ℝ × ℝ) : ℂ :=
  (if α 0 = (ω,true) ∧ α 1 = (ω',false) then referenceUV_bilinearPhase L k 0 1 y else 0) -
  (if α 1 = (ω,true) ∧ α 0 = (ω',false) then referenceUV_bilinearPhase L k 1 0 y else 0)

theorem referenceUV_bilinearWordPhase_continuous {q : ℕ} (L : ℝ)
    (k : ℤ × ℤ) (ω ω' : Bool) (α : Fin 2 → Bool × Bool) :
    Continuous (referenceUV_bilinearWordPhase (q := q) L k ω ω' α) := by
  unfold referenceUV_bilinearWordPhase
  split_ifs <;>
    first
    | exact (referenceUV_bilinearPhase_continuous _ _ _ _).sub
        (referenceUV_bilinearPhase_continuous _ _ _ _)
    | exact (referenceUV_bilinearPhase_continuous _ _ _ _).sub continuous_const
    | exact continuous_const.sub (referenceUV_bilinearPhase_continuous _ _ _ _)
    | exact continuous_const

theorem referenceUV_bilinearWordPhase_norm_le {q : ℕ} (L : ℝ)
    (k : ℤ × ℤ) (ω ω' : Bool) (α : Fin 2 → Bool × Bool) (y : (Fin 2 ⊕ Fin q) → ℝ × ℝ) :
    ‖referenceUV_bilinearWordPhase L k ω ω' α y‖ ≤ 1 := by
  unfold referenceUV_bilinearWordPhase
  split_ifs with h h'
  · have he := congrArg Prod.snd (h.1.symm.trans h'.2)
    simp at he
  all_goals simp [referenceUV_bilinearPhase_norm]

theorem referenceUV_bilinearWordPhase_add_images {q : ℕ} (L : ℝ) (hL : 0 < L)
    (k : ℤ × ℤ) (ω ω' : Bool) (α : Fin 2 → Bool × Bool)
    (y : (Fin 2 ⊕ Fin q) → ℝ × ℝ) (t : ℝ × ℝ) (a : Fin 2 ⊕ Fin q → ℤ × ℤ) :
    referenceUV_bilinearWordPhase L k ω ω' α
      (fun l => y l + t + referenceUV_imageDisplacement L (a l)) =
        referenceUV_liftSign a * referenceUV_bilinearWordPhase L k ω ω' α y := by
  unfold referenceUV_bilinearWordPhase
  rw [referenceUV_bilinearPhase_add_images L hL k 0 1 (by decide),
    referenceUV_bilinearPhase_add_images L hL k 1 0 (by decide), mul_sub]
  split_ifs <;> simp

end TiltedIsing.Impl.RG
