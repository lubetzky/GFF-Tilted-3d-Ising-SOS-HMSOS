-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacement
import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
import TiltedIsing.Impl.Reference.GMT17PrintedTopTestSum
import Mathlib.Tactic

/-! # Finite field mass and the conserving probe -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Absolute mass of the finitely supported field occurrence. The
polynomial placement weights will be applied to the monomial weights. -/
noncomputable def fieldMass (F : PlaneField) : ℝ :=
  F.sum fun _ c => ‖c‖

theorem fieldMass_nonneg (F : PlaneField) : 0 ≤ fieldMass F :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

@[simp] theorem fieldMass_planeFieldAt (x : Leg) : fieldMass (planeFieldAt x) = 1 := by
  simp [fieldMass, planeFieldAt]

private theorem norm_linearCombination_le (F : PlaneField) (g : Leg → ℂ) (B : ℝ)
    (h : ∀ x ∈ F.support, ‖g x‖ ≤ B) :
    ‖Finsupp.linearCombination ℂ g F‖ ≤ fieldMass F * B := by
  rw [Finsupp.linearCombination_apply, fieldMass]
  unfold Finsupp.sum
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    change ‖F i • g i‖ ≤ ‖F i‖ * B
    rw [smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)

/-- The bilinear covariance pays one finite field mass at each end.
Only entries in the two supports need to be estimated. -/
theorem norm_planeFieldCovariance_le (G : Leg → Leg → ℂ) (F H : PlaneField)
    (B : ℝ) (h : ∀ x ∈ F.support, ∀ y ∈ H.support, ‖G x y‖ ≤ B) :
    ‖planeFieldCovariance G F H‖ ≤ fieldMass F * fieldMass H * B := by
  have he : planeFieldCovariance G F H =
      Finsupp.linearCombination ℂ (fun x => Finsupp.linearCombination ℂ (G x) H) F := by
    simp only [planeFieldCovariance, Finsupp.linearCombination_apply, Finsupp.sum,
      LinearMap.sum_apply, LinearMap.smul_apply]
  rw [he, mul_assoc]
  exact norm_linearCombination_le F _ _ (fun x hx => norm_linearCombination_le H _ _ (h x hx))

private theorem norm_fieldSymbol_le (F : PlaneField) (c : Fin 4) (k : Momentum) :
    ‖fieldSymbol c k F‖ ≤ fieldMass F := by
  dsimp only [fieldSymbol]
  rw [← mul_one (fieldMass F)]
  apply norm_linearCombination_le
  intro x _
  split
  · simp [positionCharacter, Complex.norm_exp, Complex.mul_re]
  · simp

/-- The external determinant in (6.65), p. 61, is bounded by the
product of the field masses and the finite assignment count. -/
theorem norm_wordSymbol_le {n : ℕ} (F : Fin n → PlaneField)
    (c : Fin n → Fin 4) (k : Fin n → Momentum) :
    ‖wordSymbol F c k‖ ≤ (n.factorial : ℝ) * ∏ i, fieldMass (F i) := by
  classical
  unfold wordSymbol
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, fieldMass (F i) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, norm_prod]
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul, ← Equiv.prod_comp σ (fun i => fieldMass (F i))]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_fieldSymbol_le _ _ _
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- Uniform majorant of a finite tree polynomial tested in external
degree `2(d+1)`. All slow momenta have the same bound. -/
noncomputable def TreeWords.symbolMass (P : TreeWords) (d : ℕ) : ℝ :=
  (P.map fun M =>
    if M.1 = d then ‖M.2.weight‖ *
      ((2 * (M.1 + 1)).factorial : ℝ) * ∏ i, fieldMass (M.2.field i) else 0).sum

theorem norm_treeWords_symbol_le (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    ‖P.symbol d c k‖ ≤ P.symbolMass d := by
  classical
  induction P with
  | nil => simp [TreeWords.symbol, TreeWords.symbolMass]
  | cons M P ih =>
    unfold TreeWords.symbol TreeWords.symbolMass at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    obtain ⟨i, M⟩ := M
    by_cases hi : i = d
    · subst i
      simpa only [Sigma.fst, Sigma.snd, dite_true, ite_true, norm_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left (norm_wordSymbol_le M.field c k) (norm_nonneg M.weight)
    · simp [hi]

/-- An absolutely summable bound on finite word symbols passes through
the conserving test of (6.17), p. 49. The sum also commutes with that test. -/
theorem treeWords_hasSum_torusPairing_of_symbolMass {I : Type*} [Countable I]
    (P : I → TreeWords) {j d : ℕ} (q : Probe j (2 * (d + 1)))
    (h : Summable fun i => (P i).symbolMass d) :
    HasSum (fun i => torusPairing q ((P i).symbol d q.color))
      (torusPairing q fun k => ∑' i, (P i).symbol d q.color k) :=
  torusPairing_hasSum_of_norm_bound q (fun i => (P i).symbol d q.color)
    (fun i => (P i).continuous_symbol d q.color) h (fun i k => norm_treeWords_symbol_le (P i) d q.color k)

/-- The already established top-shell interval gives absolute
summability for the same placement family as at deeper scales,
at the initialized ratio `z₀ = 0` of (6.50), p. 54. -/
theorem top_summable_placedTreeTest_norm :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ (w : ℝ) (d : ℕ)
      (τ : GN 0 d) (q : Probe 1 (2 * (d + 1))),
      Summable (fun p => ‖placedTreeTest a 0 (fun _ => (w, 0)) d τ q p‖) := by
  obtain ⟨r, hr, h⟩ := topTreeValue_exists
  refine ⟨r, hr, fun a ha w d τ q => ?_⟩
  obtain ⟨u, hu⟩ := h a ha w d τ q
  exact (treeValue_iff_hasSum_placedTreeTest.mp hu).2.summable.norm

end TiltedIsing.Impl.Reference.GMT17Printed
