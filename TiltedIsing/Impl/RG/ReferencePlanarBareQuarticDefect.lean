-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarBareQuarticWrap
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import TiltedIsing.Impl.RG.ReferencePlanarFirstOrderQuadratic
import Mathlib.Tactic

/-! # Zero order-one quartic defect on the signed quotient chart -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The bare quartic coefficient agrees as a vector measure after
periodizing the plane with the same signed chart as the square torus.
Consequently the bare quartic contributes zero to the weighted defect
even at the upper end of the finite band. -/
theorem referencePlanar_p115_bareQuartic_eq_wrapped
    (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (M : ℕ) (h : ℤ) (N : ℕ) (hM : h+(N : ℤ) ≤ M)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    referenceUV_torusCoefficient (r := 1) L hL v Fin.elim0 α M h N j =
      referenceUV_wrappedCoefficientReanchor L j
        (referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α h N j) := by
  classical
  intro L hL v
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hv : Continuous v := (hpot R hR hR₁).continuous
  rw [referenceUV_torusCoefficient_wrapReanchor (r := 1) L hL v hv Fin.elim0 α M h N j j]
  unfold referenceUV_torusCoefficient referencePlanar_widthCoefficient referenceUV_symmetrizeCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  apply congrArg (fun X : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ =>
    (((4 : ℕ).factorial : ℂ) * ((0 : ℕ).factorial : ℂ))⁻¹ • X)
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro t _
  simp only [referenceUV_wrappedMeasure_map_permutations]
  apply congrArg (fun X : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ =>
    (p.sign : ℂ) • X.map (fun x => x ∘ p.sumCongr t))
  have hχ : (Fin.elim0 : Fin 0 → Bool) ∘ t.symm = Fin.elim0 := Subsingleton.elim _ _
  rw [hχ]
  unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
    referencePlanar_widthOrderedCoefficient
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_smul, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact referencePlanar_p115_bareQuartic_selected_wrap_eq w R hw hR hR₁ M h N hM s _

/-- Every retained source-free coefficient of order one has zero wrapped
defect. The quadratic insertion vanishes, the quartic insertion folds
exactly, and exterior degree excludes all other coefficients. -/
theorem referencePlanar_p115_sourceFree_firstOrder_eq_wrapped
    {f : ℕ} (w R : ℝ) (hw : 0 < w) (hR : 0 < R) (hR₁ : 1 ≤ R)
    (M : ℕ) (h : ℤ) (N : ℕ) (hM : h+(N : ℤ) ≤ M)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    referenceUV_torusCoefficient (r := 1) L hL v Fin.elim0 α M h N j =
      referenceUV_wrappedCoefficientReanchor L j
        (referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α h N j) := by
  intro L hL v
  letI : Fact (0 < L) := ⟨hL⟩
  by_cases h₂ : f = 2
  · subst f
    rw [referencePlanar_p115_torusFirstOrderQuadratic_eq_zero L hL v M h N hM α j,
      referencePlanar_p115_planarFirstOrderQuadratic_eq_zero w h N α j, map_zero]
  by_cases h₄ : f = 4
  · subst f
    exact referencePlanar_p115_bareQuartic_eq_wrapped w R hw hR hR₁ M h N hM α j
  have hf : 0 < f := by
    rcases j with i | i
    · exact (Nat.zero_le i.val).trans_lt i.isLt
    · exact Fin.elim0 i
  have : IsEmpty ↥(referenceUV_bareSelections 1 0 f) := ⟨fun s => by
    have hs := referenceUV_bareSelectedCoefficient_count L v Fin.elim0 s j
    omega⟩
  simp [referenceUV_torusCoefficient, referencePlanar_widthCoefficient,
    referenceUV_symmetrizeCoefficient, referenceUV_torusOrderedCoefficient,
    referenceUV_anchoredCoefficient, referencePlanar_widthOrderedCoefficient]

end TiltedIsing.Impl.RG
