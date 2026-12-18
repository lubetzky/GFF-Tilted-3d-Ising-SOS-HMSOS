-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSourceFreeSingleArity
public import TiltedIsing.Impl.RG.ReferencePlanarSummedNonlinear
import Mathlib.Tactic

/-! # Splitting the source-free shell budget by the incoming family size -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The sum of all actual full incoming blocks is the one-block sum
plus the sum over nonlinear arities. Every block keeps its original
weight through the reindexing. -/
theorem referencePlanar_p115_incomingBudget_eq_single_add_nonlinear
    {r q : ℕ} [Nonempty (Fin (r+q))]
    (Z : ∀ S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))),
      referenceUV_fullIncomingFamily S → ℝ≥0∞) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    letI : DecidablePred (fun S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))) =>
      referenceUV_fullIncomingFamily S) := Classical.decPred _
    let F := {S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))) //
      referenceUV_fullIncomingFamily S}
    (∑ S : A, Z S.val (referenceUV_incomingFamily_full S)) =
      (∑ S : {S : A // S.val.card = 1}, Z S.val.val (referenceUV_incomingFamily_full S.val)) +
      ∑' b : ℕ, ∑ S : F, if S.val.card = b+2 then Z S.val S.property else 0 := by
  classical
  intro A F
  let e : A ≃ F := (Equiv.refl _).subtypeEquiv (fun S => by
    change S ∈ A ↔ referenceUV_fullIncomingFamily S
    unfold A referenceUV_incomingFamilies referenceUV_fullIncomingFamily
    simp)
  let W (b : ℕ) := ∑ S : A, if S.val.card = b then Z S.val (referenceUV_incomingFamily_full S) else 0
  have hW (b : ℕ) : W b = ∑ S : F, if S.val.card = b then Z S.val S.property else 0 := by
    unfold W
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hW₁ : W 1 = ∑ S : {S : A // S.val.card = 1}, Z S.val.val (referenceUV_incomingFamily_full S.val) := by
    unfold W
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter
      (p := fun S : A => S.val.card = 1) (fun S => Z S.val (referenceUV_incomingFamily_full S)),
      Finset.subtype_univ]
  have hW₀ : W 0 = 0 := by
    have hp (S : A) : S.val.card ≠ 0 :=
      (Finset.card_pos.mpr (referencePlanar_p115_fullIncomingFamily_nonempty
        (referenceUV_incomingFamily_full S))).ne'
    simp only [W, ite_eq_right (hp _), Finset.sum_const_zero]
  have total : (∑' b, W b) = ∑ S : A, Z S.val (referenceUV_incomingFamily_full S) := by
    dsimp only [W]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_congr rfl
    intro S _
    rw [tsum_eq_single S.val.card]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  calc
    _ = ∑' b, W b := total.symm
    _ = W 1 + ∑' b : ℕ, W (b+2) := by
      rw [tsum_eq_zero_add' ENNReal.summable, hW₀, zero_add, tsum_eq_zero_add' ENNReal.summable]
    _ = _ := by rw [hW₁]; simp_rw [hW]

end TiltedIsing.Impl.RG
