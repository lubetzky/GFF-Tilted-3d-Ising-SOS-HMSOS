-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootProductPair
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- Moving the ordinary translations to absolute positions preserves the
signed readout of a tuple with two fixed marks. The translation signs
cancel against the image characters of the exterior word. -/
theorem wardCoefficientProduct_pair_of_twoRootHaar_of_images
    {n : ℕ} (T : ℝ) [Fact (0 < T)] {f src : Fin (n+2) → ℕ}
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (word : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) → ℂ) (hw : Measurable word)
    (B : ℝ) (hB : ∀ x, ‖word x‖ ≤ B)
    (hImages : ∀ y (k : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℤ × ℤ),
      word (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l))) * word y) :
    let fixed (i : Fin (n+2)) := i.val < 2
    let V i := if fixed i then U i else referenceUV_restoreCoefficient T (U i)
    let G := ReferenceUVSquareTorus T
    let tr (z : Fin n → G) := Fin.cons (α := fun _ => G) 0 (Fin.cons (α := fun _ => G) 0 z)
    (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      ∫ᵛ y, (∫ z, word (fun i l => y i l + referenceUV_squareCellLift T (tr z i))
        ∂Measure.pi (fun _ : Fin n => (volume : Measure G)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  classical
  intro fixed V G tr
  have hPair := wardCoefficientProduct_pair_of_twoRootHaar T U word hw B hB
  dsimp only at hPair
  refine (show _ = _ from hPair).trans ?_
  congr 1
  funext y
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  let K (i : Fin (n+2)) := if fixed i then (fun _ => (0 : ℤ × ℤ))
    else referenceUV_restoreLiftImages T (tr z i,y i)
  have h₀ : fixed 0 := by norm_num [fixed]
  have h₁ : fixed (0 : Fin (n+1)).succ := by norm_num [fixed]
  have h₂ (i : Fin n) : ¬fixed i.succ.succ := by
    dsimp only [fixed, Fin.val_succ]
    omega
  have hLift :
      (fun i => if fixed i then y i else referenceUV_restoreLift T (tr z i,y i)) =
        fun i l => y i l + referenceUV_squareCellLift T (tr z i) + referenceUV_imageDisplacement T (K i l) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      simp [h₀, tr, K, referenceUV_squareCellLift_zero, referenceUV_imageDisplacement]
    · refine Fin.cases ?_ (fun j => ?_) j
      · funext l
        have hFix : fixed (1 : Fin (n+2)) := h₁
        simp [hFix, h₁, tr, K, referenceUV_squareCellLift_zero, referenceUV_imageDisplacement]
      · funext l
        simpa only [K, h₂, ite_false] using
          referenceUV_restoreLift_apply_eq_add_image T (tr z j.succ.succ,y j.succ.succ) l
  let A : ℂ := ∏ i, ∏ l, referenceDensityTorusImageSign (K i (.inl l))
  have hSign : A = ∏ i : Fin n, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i.succ.succ)) := by
    dsimp only [A]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hSign0 : referenceDensityTorusImageSign 0 = 1 := by simp [referenceDensityTorusImageSign]
    simp only [K, h₀, h₁, h₂, ite_true, ite_false, hSign0, Finset.prod_const_one, one_mul,
      tr, Fin.cons_succ, referenceUV_liftSign]
  have hA : A^2 = 1 := by
    simp only [A, ← Finset.prod_pow, referenceUV_imageSign_sq, Finset.prod_const_one]
  have hWord := hImages (fun i l => y i l + referenceUV_squareCellLift T (tr z i)) K
  change word _ = A * _ at hWord
  change word (fun i => if fixed i then y i else referenceUV_restoreLift T (tr z i,y i)) *
      (∏ i : Fin n, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i.succ.succ))) = _
  rw [hLift, hWord, ← hSign, mul_right_comm, ← pow_two, hA, one_mul]

end TiltedIsing.Impl.RG.Weak51.WardMerger
