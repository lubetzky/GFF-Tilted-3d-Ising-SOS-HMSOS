-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryHaarPair
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- A test transforming by the original occurrence signs absorbs the
signed ordinary Haar lifts. Only the lattice-cell translations of the
ordinary children remain, and the root positions are unchanged. -/
theorem wardCoefficientProduct_pair_of_ordinaryHaar_of_images
    {r : ℕ} (T : ℝ) [Fact (0 < T)] (root : Fin (r+1)) {f src : Fin (r+1) → ℕ}
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (word : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) → ℂ) (hw : Measurable word)
    (C : ℝ) (hC : ∀ x, ‖word x‖ ≤ C)
    (hImages : ∀ y (k : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℤ × ℤ),
      word (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l))) * word y) :
    let V i := if i = root then U i else referenceUV_restoreCoefficient T (U i)
    let G := ReferenceUVSquareTorus T
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → G) (i : Fin (r+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i,hi⟩ else 0)
    (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      ∫ᵛ y, (∫ z, word (fun i l => y i l + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure G)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  classical
  intro V G I Z
  have hPair := wardCoefficientProduct_pair_of_ordinaryHaar T root U word hw C hC
  dsimp only at hPair
  refine (show _ = _ from hPair).trans ?_
  congr 1
  funext y
  have hLift (z : I → G) :
      let k i := if hi : i ≠ root then referenceUV_restoreLiftImages T (z ⟨i,hi⟩,y i)
        else (fun _ => (0 : ℤ × ℤ))
      (fun i => if hi : i ≠ root then referenceUV_restoreLift T (z ⟨i,hi⟩,y i) else y i) =
        fun i l => y i l + Z z i + referenceUV_imageDisplacement T (k i l) := by
    intro k
    funext i l
    by_cases hi : i ≠ root
    · simpa only [k, Z, dite_eq_left hi] using
        referenceUV_restoreLift_apply_eq_add_image T (z ⟨i,hi⟩,y i) l
    · simp only [k, Z, dite_eq_right hi, referenceUV_squareCellLift_zero, add_zero]
      simp [referenceUV_imageDisplacement]
  have hImage (z : I → G) :
      word (fun i => if hi : i ≠ root then referenceUV_restoreLift T (z ⟨i,hi⟩,y i) else y i) *
        (∏ i : I, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i.val))) =
      word (fun i l => y i l + Z z i) := by
    let k i := if hi : i ≠ root then referenceUV_restoreLiftImages T (z ⟨i,hi⟩,y i)
      else (fun _ => (0 : ℤ × ℤ))
    let E : ℂ := ∏ i, ∏ l, referenceDensityTorusImageSign (k i (.inl l))
    have hE : E = ∏ i : I, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i.val)) := by
      unfold E
      rw [← Finset.insert_erase (Finset.mem_univ root), Finset.prod_insert (Finset.notMem_erase _ _)]
      have hk : k root = (fun _ => (0 : ℤ × ℤ)) := dite_eq_right (not_not_intro rfl)
      have hSign : referenceDensityTorusImageSign 0 = 1 := by simp [referenceDensityTorusImageSign]
      simp only [hk, hSign, Finset.prod_const_one, one_mul]
      have hProd : (∏ i ∈ Finset.univ.erase root, ∏ l, referenceDensityTorusImageSign (k i (.inl l))) =
          ∏ i : I, ∏ l, referenceDensityTorusImageSign (k i.val (.inl l)) :=
        Finset.prod_subtype (Finset.univ.erase root) (fun i => by simp) _
      rw [hProd]
      apply Finset.prod_congr rfl
      intro i _
      simp only [k, dite_eq_left i.property, referenceUV_liftSign]
      rfl
    have hE₂ : E^2 = 1 := by
      simp only [E, ← Finset.prod_pow, referenceUV_imageSign_sq, Finset.prod_const_one]
    have hWord := hImages (fun i l => y i l + Z z i) k
    change word (fun i l => y i l + Z z i + referenceUV_imageDisplacement T (k i l)) =
      E * word (fun i l => y i l + Z z i) at hWord
    rw [hLift z, hWord, ← hE, mul_right_comm, ← pow_two, hE₂, one_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hImage)

end TiltedIsing.Impl.RG.Weak51.WardMerger
