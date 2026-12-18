-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
import Mathlib.Tactic

/-! # Attachment of a scalar displacement to a fermion coefficient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Implement the phase correction in a test on a lifted tuple. -/
@[expose] noncomputable def referenceUV_wrappedTest {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) :
    ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ := by
  classical
  exact (referenceUV_positiveWrap L j).piecewise (g ∘ referenceUV_wrapReanchor L j)
    (-(g ∘ referenceUV_wrapReanchor L j))

theorem referenceUV_wrappedTest_measurable {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hg : Measurable g) :
    Measurable (referenceUV_wrappedTest L j g) :=
  (hg.comp (referenceUV_wrapReanchor_measurable L j)).piecewise
    (referenceUV_positiveWrap_measurable L j) (hg.comp (referenceUV_wrapReanchor_measurable L j)).neg

theorem referenceUV_wrappedTest_norm_le {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (K : ℝ) (hK : ∀ x, ‖g x‖ ≤ K)
    (x : (Fin f ⊕ Fin q) → ℝ × ℝ) :
    ‖referenceUV_wrappedTest L j g x‖ ≤ K := by
  classical
  by_cases hx : x ∈ referenceUV_positiveWrap L j <;>
    simpa [referenceUV_wrappedTest, hx] using hK (referenceUV_wrapReanchor L j x)

/-- A corrected test depends on the relative fermion lifts and the
relative source quotients. This keeps the antiperiodic factors in
the fermion slots through the scalar displacement integral. -/
theorem referenceUV_wrappedTest_eq_of_relativeSlots {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (x y : (Fin f ⊕ Fin q) → ℝ × ℝ)
    (hf : ∀ i : Fin f, x (.inl i)-x j = y (.inl i)-y j)
    (hs : ∀ i : Fin q, referenceUV_toSquareTorus L (x (.inr i)-x j) =
      referenceUV_toSquareTorus L (y (.inr i)-y j)) :
    referenceUV_wrappedTest L j g x = referenceUV_wrappedTest L j g y := by
  classical
  have hQ (i : Fin f ⊕ Fin q) : referenceUV_relativeTorusPositions L j x i =
      referenceUV_relativeTorusPositions L j y i := by
    change referenceUV_toSquareTorus L (x i - x j) = referenceUV_toSquareTorus L (y i - y j)
    rcases i with i | i
    · rw [hf i]
    · exact hs i
  have hw : referenceUV_wrapReanchor L j x = referenceUV_wrapReanchor L j y :=
    funext fun i => congrArg (referenceUV_squareCellLift L) (hQ i)
  have hi (i : Fin f) : referenceUV_wrapImages L j x (.inl i) =
      referenceUV_wrapImages L j y (.inl i) := by
    unfold referenceUV_wrapImages
    rw [hf i, hw]
  have he : x ∈ referenceUV_positiveWrap L j ↔ y ∈ referenceUV_positiveWrap L j := by
    unfold referenceUV_positiveWrap referenceUV_liftSign
    change (∏ i : Fin f, referenceDensityTorusImageSign (referenceUV_wrapImages L j x (.inl i))) = 1 ↔
      (∏ i : Fin f, referenceDensityTorusImageSign (referenceUV_wrapImages L j y (.inl i))) = 1
    simp_rw [hi]
  by_cases e : x ∈ referenceUV_positiveWrap L j
  · have e' := he.mp e
    simp only [referenceUV_wrappedTest, Set.piecewise_eq_of_mem _ _ _ e,
      Set.piecewise_eq_of_mem _ _ _ e', Function.comp_apply, hw]
  · have e' := mt he.mpr e
    simp only [referenceUV_wrappedTest, Set.piecewise_eq_of_notMem _ _ _ e,
      Set.piecewise_eq_of_notMem _ _ _ e', Pi.neg_apply, Function.comp_apply, hw]

/-- Append one periodic source position to the surviving fermion
positions, expressed initially in the incoming marked-source frame. -/
@[expose] noncomputable def referenceUV_appendScalarSource {f : ℕ}
    (L : ℝ) [Fact (0 < L)]
    (z : ((Fin f ⊕ Fin 1) → ℝ × ℝ) × ReferenceUVSquareTorus L) :
    (Fin f ⊕ Fin 1) → ℝ × ℝ :=
  Sum.elim (fun i => z.1 (.inl i)) (fun _ => referenceUV_squareCellLift L z.2)

theorem referenceUV_appendScalarSource_measurable {f : ℕ} (L : ℝ) [Fact (0 < L)] :
    Measurable (referenceUV_appendScalarSource (f := f) L) := by
  apply Measurable.of_eval
  intro i
  rcases i with i | i
  · change Measurable (fun z : ((Fin f ⊕ Fin 1) → ℝ × ℝ) × ReferenceUVSquareTorus L =>
      z.1 (Sum.inl i))
    exact (measurable_pi_apply (Sum.inl i : Fin f ⊕ Fin 1)).comp measurable_fst
  · exact (referenceUV_squareCellLift_measurable L).comp measurable_snd

/-- If the scalar factor is on the right, its surviving position
enters the corrected test as the sum of its position and the edge. -/
theorem referenceUV_wrappedTest_sourceProduct_scalarRight
    (L : ℝ) [Fact (0 < L)] (j : Fin 2)
    (g : ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) → ℂ)
    (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (y : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) (d : ℝ × ℝ) :
    referenceUV_wrappedTest L (.inl j) g
      (referenceUV_restoreSourceProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) (.inl j) (x,y,d)) =
      referenceUV_wrappedTest L (.inl j) g (referenceUV_appendScalarSource L
        (x, referenceUV_toSquareTorus L (y (.inr 0)+d))) := by
  let Z := referenceUV_restoreSourceProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) (.inl j) (x,y,d)
  have hf (i : Fin 2) : Z (.inl i) = x (.inl i)-x (.inl j) := by
    fin_cases i <;> fin_cases j <;> rfl
  have hs (i : Fin 1) : Z (.inr i) = y (.inr 0)+d-x (.inl j) := by
    fin_cases i <;> fin_cases j <;> rfl
  have h0 : Z (.inl j) = 0 := (hf j).trans (sub_self _)
  apply referenceUV_wrappedTest_eq_of_relativeSlots
  · intro i
    change Z (.inl i)-Z (.inl j) = x (.inl i)-x (.inl j)
    rw [h0, sub_zero, hf]
  · intro i
    change referenceUV_toSquareTorus L (Z (.inr i)-Z (.inl j)) =
      referenceUV_toSquareTorus L (referenceUV_squareCellLift L (referenceUV_toSquareTorus L (y (.inr 0)+d))) -
        referenceUV_toSquareTorus L (x (.inl j))
    rw [hs,h0,sub_zero,referenceUV_squareCellLift_quotient]
    rfl

/-- If the scalar factor is on the left, translating back to the
fermion block's marked frame subtracts the edge from the scalar position. -/
theorem referenceUV_wrappedTest_sourceProduct_scalarLeft
    (L : ℝ) [Fact (0 < L)] (j : Fin 2)
    (g : ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) → ℂ)
    (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) (y : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (d : ℝ × ℝ) :
    referenceUV_wrappedTest L (.inl j) g
      (referenceUV_restoreSourceProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) (.inl j) (x,y,d)) =
      referenceUV_wrappedTest L (.inl j) g (referenceUV_appendScalarSource L
        (y, referenceUV_toSquareTorus L (x (.inr 0)-d))) := by
  let Z := referenceUV_restoreSourceProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) (.inl j) (x,y,d)
  have hf (i : Fin 2) : Z (.inl i) = (y (.inl i)+d)-(y (.inl j)+d) := by
    fin_cases i <;> fin_cases j <;> rfl
  have hs (i : Fin 1) : Z (.inr i) = x (.inr 0)-(y (.inl j)+d) := by
    fin_cases i <;> fin_cases j <;> rfl
  have h0 : Z (.inl j) = 0 := (hf j).trans (sub_self _)
  apply referenceUV_wrappedTest_eq_of_relativeSlots
  · intro i
    change Z (.inl i)-Z (.inl j) = y (.inl i)-y (.inl j)
    rw [h0, sub_zero, hf]
    abel
  · intro i
    change referenceUV_toSquareTorus L (Z (.inr i)-Z (.inl j)) =
      referenceUV_toSquareTorus L (referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x (.inr 0)-d))) -
        referenceUV_toSquareTorus L (y (.inl j))
    rw [hs,h0,sub_zero,referenceUV_squareCellLift_quotient]
    change referenceUV_toSquareTorus L (x (.inr 0)-(y (.inl j)+d)) =
      referenceUV_toSquareTorus L ((x (.inr 0)-d)-y (.inl j))
    congr 1
    abel

end TiltedIsing.Impl.RG
