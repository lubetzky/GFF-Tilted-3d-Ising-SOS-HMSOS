-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedOneStep
import Mathlib.Tactic

/-! # A common set of source positions for the signed UV chart series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Enlarging a nonempty word to the full source support costs one copy
of the support diameter. The charge is independent of the word length. -/
theorem quotientTupleDiameter_fullSource_le
    (Γ : AddSubgroup (ℤ × ℤ)) {m d : ℕ} {E : Type*} [Fintype E]
    (src : E → Q[Γ]) (e : Fin (m+1) → E) (x : Fin d → Q[Γ]) :
    quotientTupleDiameter Γ (Sum.elim src x) ≤
      quotientTupleDiameter Γ src + quotientTupleDiameter Γ (Sum.elim (src ∘ e) x) := by
  letI := finiteVolumeJetPseudoMetric Γ
  let w := Sum.elim (src ∘ e) x
  let A := Metric.diam (Set.range src)
  let B := Metric.diam (Set.range w)
  have hA (i j : E) : dist (src i) (src j) ≤ A :=
    Metric.dist_le_diam_of_mem (Set.finite_range src).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  have hB (i j : Fin (m+1) ⊕ Fin d) : dist (w i) (w j) ≤ B :=
    Metric.dist_le_diam_of_mem (Set.finite_range w).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  have hmix (i : E) (j : Fin d) : dist (src i) (x j) ≤ A+B :=
    (dist_triangle (src i) (src (e 0)) (x j)).trans
      (add_le_add (hA i (e 0)) (hB (.inl 0) (.inr j)))
  simp only [quotientTupleDiameter_eq_diam]
  change Metric.diam (Set.range (Sum.elim src x)) ≤ A + B
  apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg Metric.diam_nonneg)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (hA i j).trans (le_add_of_nonneg_right Metric.diam_nonneg)
    | inr j => exact hmix i j
  | inr i =>
    cases j with
    | inl j => exact (dist_comm (x i) (src j)).trans_le (hmix j i)
    | inr j => exact (hB (.inr i) (.inr j)).trans (le_add_of_nonneg_left Metric.diam_nonneg)

end TiltedIsing.Impl.RG.Packet3
