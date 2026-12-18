-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryWhite
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceResidualDisplacement
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # The signed line entry at a displaced selected source occurrence -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem markedDensity_eq_of_interpolation_eq
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (C D : Matrix (Fin q) (Fin q) ℂ)
    (heq : ∀ t, contractionCovarianceProduct D H *
        (wickResidualMatrix S A.blackVertex A.whiteVertex D t H).det =
      contractionCovarianceProduct C H *
        (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det) :
    referenceUV_markedDensity A id id e D u S H =
      referenceUV_markedDensity A id id e C u S H := by
  have h := norm_sourceHistory_integral_sub_le_of_pointwise S A.blackVertex A.whiteVertex C D H
    (wickSpanningTrees_isTree hS).isAcyclic 0 (fun t => by rw [heq, sub_self, norm_zero])
  have hi := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, mul_assoc, hi]

/-- Moving a selected black occurrence in the signed planar history changes
only its original selected entry. The full-row update, the Wick signs,
and the original residual determinant are included in this identity
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem markedDensity_updateRow_selected_eq_entry
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (C : Matrix (Fin q) (Fin q) ℂ)
    (k : Fin S.toList.length) (row : Fin q → ℂ) :
    let i := jetKernelOneStepHistoryBlackEmbedding H k
    let j := jetKernelOneStepHistoryWhiteEmbedding H k
    referenceUV_markedDensity A id id e (C.updateRow i row) u S H =
      referenceUV_markedDensity A id id e
        (C.updateRow i (fun l => if l = j then row j else C i l)) u S H := by
  intro i j
  apply markedDensity_eq_of_interpolation_eq A e u S hS H
  intro t
  have hr := sourceHistory_sub_updateRow_selected S A.blackVertex A.whiteVertex C t H k row
  have hs := sourceHistory_sub_updateRow_selected S A.blackVertex A.whiteVertex C t H k
    (fun l => if l = j then row j else C i l)
  dsimp only [i, j] at hr hs
  simp only [ite_true] at hs
  exact sub_left_inj.mp (hr.trans hs.symm)

/-- Moving the original white occurrence on a selected line has the same
signed single-entry representation, expressed in the black row of that
line (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem markedDensity_updateCol_selected_eq_entry
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (C : Matrix (Fin q) (Fin q) ℂ)
    (k : Fin S.toList.length) (col : Fin q → ℂ) :
    let i := jetKernelOneStepHistoryBlackEmbedding H k
    let j := jetKernelOneStepHistoryWhiteEmbedding H k
    referenceUV_markedDensity A id id e (C.updateCol j col) u S H =
      referenceUV_markedDensity A id id e
        (C.updateRow i (fun l => if l = j then col i else C i l)) u S H := by
  intro i j
  apply markedDensity_eq_of_interpolation_eq A e u S hS H
  intro t
  have hc := sourceHistory_sub_updateCol_selected S A.blackVertex A.whiteVertex C t H k col
  have hs := sourceHistory_sub_updateRow_selected S A.blackVertex A.whiteVertex C t H k
    (fun l => if l = j then col i else C i l)
  dsimp only [i, j] at hc hs
  simp only [ite_true] at hs
  exact sub_left_inj.mp (hc.trans hs.symm)

private theorem markedDensity_updateEntry_eq_mul
    {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length) (C : Matrix (Fin q) (Fin q) ℂ)
    (k : Fin S.toList.length) (γ : ℂ) :
    let i := jetKernelOneStepHistoryBlackEmbedding H k
    let j := jetKernelOneStepHistoryWhiteEmbedding H k
    let F (a : ℂ) := referenceUV_markedDensity A id id e
          (C.updateRow i (fun l => if l = j then a else C i l)) u S H
    F γ = γ * F 1 := by
  classical
  intro i j F
  let D (a : ℂ) := C.updateRow i (fun l => if l = j then a else C i l)
  let G := ∏ t ∈ Finset.univ.erase k,
    C (jetKernelOneStepHistoryBlackEmbedding H t) (jetKernelOneStepHistoryWhiteEmbedding H t)
  have hprod (a : ℂ) : contractionCovarianceProduct (D a) H = a * G := by
    rw [jetKernelOneStep_history_covariance_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    change D a i j * _ = _
    rw [show D a i j = a by simp [D]]
    congr 1
    apply Finset.prod_congr rfl
    intro t ht
    have hne : jetKernelOneStepHistoryBlackEmbedding H t ≠ i := fun h =>
      Finset.ne_of_mem_erase ht ((jetKernelOneStepHistoryBlackEmbedding H).injective h)
    simp [D, Matrix.updateRow_apply, hne]
  have hres (a : ℂ) (t : S → ℝ) :
      wickResidualMatrix S A.blackVertex A.whiteVertex (D a) t H =
        wickResidualMatrix S A.blackVertex A.whiteVertex C t H := by
    ext l m
    have hl : contractionResidualBlack H l ≠ i := fun he =>
      contractionResidualBlack_not_mem H l (he ▸ List.get_mem _ _)
    simp [wickResidualMatrix, D, Matrix.updateRow_apply, hl]
  change referenceUV_markedDensity A id id e (D γ) u S H =
    γ * referenceUV_markedDensity A id id e (D 1) u S H
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, hprod, hres,
    map_smul, smul_eq_mul]
  ring

/-- The derivative of a moving selected entry is the signed history with
the corresponding tangent in that single entry. This keeps the residual
determinant and the other selected lines at the original covariance
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem markedDensity_hasDerivAt_selectedEntry
    {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length) (C : Matrix (Fin q) (Fin q) ℂ)
    (k : Fin S.toList.length) {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    let i := jetKernelOneStepHistoryBlackEmbedding H k
    let j := jetKernelOneStepHistoryWhiteEmbedding H k
    let F (a : ℂ) := referenceUV_markedDensity A id id e
          (C.updateRow i (fun l => if l = j then a else C i l)) u S H
    HasDerivAt (fun a => F (f a))
      (F (C i j + f') - referenceUV_markedDensity A id id e C u S H) 0 := by
  classical
  intro i j F
  have hm (a : ℂ) : F a = a * F 1 := markedDensity_updateEntry_eq_mul A e u S H C k a
  have hC : F (C i j) = referenceUV_markedDensity A id id e C u S H := by
    change referenceUV_markedDensity A id id e (C.updateRow i (fun l =>
      if l = j then C i j else C i l)) u S H = _
    have hrow : C.updateRow i (fun l => if l = j then C i j else C i l) = C := by
      ext m l
      by_cases hm : m = i
      · subst m
        by_cases hl : l = j
        · simp [hl]
        · simp [Matrix.updateRow_apply, hl]
      · simp [Matrix.updateRow_apply, hm]
    rw [hrow]
  rw [show (fun a => F (f a)) = fun a => f a * F 1 by funext a; exact hm _,
    ← hC, hm (C i j + f'), hm (C i j), add_mul, add_sub_cancel_left]
  exact hf.mul_const _

end TiltedIsing.Impl.Reference.Packet7R1
