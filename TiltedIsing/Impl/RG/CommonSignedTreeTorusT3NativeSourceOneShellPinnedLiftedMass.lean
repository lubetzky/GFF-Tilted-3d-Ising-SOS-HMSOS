-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellLiftedDatum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedSpatial

/-! # Area factors in the absolute lifted history mass -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- At one planar weight, sum the lifted history mass with one anchor summed
for the root and a point bound on the parent line of each pinned nonroot
child. The other parent lines use their integrated bounds. -/
theorem sourcedLiftedHistoryMass_sum_le_of_pinnedProfiles
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (κ s P B : ℝ) (hs : 0 < s) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hpoint : ∀ l m, ‖g l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤ P)
    (pins : Finset {i : Fin (r + 1) // i ≠ root})
    (hsum : ∀ l m, Summable (fun z =>
      ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z))
    (hline : ∀ l m, (∑' z, ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ B / s ^ 2)
    (Ahat : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0} → ℝ) (Nm : Fin (r + 1) → ℝ)
    (hdom : ∀ (i : {i : Fin (r + 1) // i ≠ root}), i ∉ pins → ∀ y t,
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i.val) (fun j => (y.val j).2 + t)))) *
      ‖K i.val (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤ Ahat i.val y)
    (hAs : ∀ (i : {i : Fin (r + 1) // i ≠ root}), i ∉ pins → Summable (Ahat i.val))
    (hN : ∀ (i : {i : Fin (r + 1) // i ≠ root}), i ∉ pins → ∑' y, Ahat i.val y ≤ Nm i.val)
    (hAbs : ∀ i, (i = root ∨ ∃ j : pins, j.val.val = i) →
        Summable (fun p : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0} × (ℤ × ℤ) =>
          (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
            (Sum.elim (e i) (fun j => (p.1.val j).2 + p.2)))) *
          ‖K i (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖))
    (hMass : ∀ i, (i = root ∨ ∃ j : pins, j.val.val = i) →
      (∑' p : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} × (ℤ × ℤ),
        (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (e i) (fun j => (p.1.val j).2 + p.2)))) *
        ‖K i (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖) ≤ Nm i) :
    Summable (fun z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
      ∑ h, sourcedLiftedHistoryMass a h g K e κ s z) ∧
    (∑' z : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
      ∑ h, sourcedLiftedHistoryMass a h g K e κ s z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((∏ i, Nm i) * ((∏ _ ∈ pins, s ^ 2 * P) *
          ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, B)) := by
  let eq := sourcedSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot
  let A : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0} → ℤ × ℤ → ℝ := fun i y t =>
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
  have hA : ∀ i y t, 0 ≤ A i y t := fun i y t => by dsimp only [A]; positivity
  let row := fun h y i t => jetKernelOneStepParentRow a g κ s root pivot h y i t
  have hrow h y i t : 0 ≤ row h y i t := by
    dsimp [row, jetKernelOneStepParentRow, jetKernelOneStepLineWeight]
    positivity
  have hrows h y i := jetKernelOneStepParentRow_summable a g hg κ s
    (B / s ^ 2) hsum hline root pivot h y i
  have hrowB h y i : (∑' t, row h y i t) ≤ B := by
    refine (hrows h y i).2.trans_eq ?_
    field_simp
  let F := fun (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) u =>
    sourcedLiftedHistoryMass a h g K e κ s (eq.symm u)
  have hF : ∀ h y x t,
      F h ((y, x), t) = (∏ i, A i (y i) (x.val i + t)) *
        ∏ i, row h y i (x.val i.val - x.val (renormalizedAnchorParent
          (forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
            (fun e => e.val.2) h.1.val)
          (wickSpanningTrees_isTree h.1.property).connected root i)) := by
    intro h y x t
    let z0 := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, x)).val
    have hz : eq.symm ((y, x), t) = fun j => ((z0 j).1, (z0 j).2 + t) := by
      funext j
      exact sourcedSpatialEquiv_symm_eq_translate a root pivot y x t j
    have hcov : jetKernelOneStepCovariance g (fun j => (eq.symm ((y, x), t)) (Fin.castAdd n j)) =
        jetKernelOneStepCovariance g (fun j => z0 (Fin.castAdd n j)) := by
      rw [hz]
      exact sourcedJetBBF_covariance_translate g hg z0 t
    have hlw : jetKernelOneStepHistoryLineWeight a κ s h (eq.symm ((y, x), t)) =
        jetKernelOneStepHistoryLineWeight a κ s h z0 := by
      rw [hz]
      simp only [jetKernelOneStepHistoryLineWeight, add_sub_add_right_eq_sub]
    have hpr := jetKernelOneStep_parent_rows_product a g hg κ s root pivot h y x
    have hchild (i : Fin (r + 1)) :
        (fun j => ((eq.symm ((y, x), t)) ((a.words i).get j)).2) =
          fun j => ((y i).val j).2 + (x.val i + t) := by
      funext j
      simp only [eq, sourcedSpatialEquiv_symm_apply]
    have hin := sourcedInputProduct_relative a root pivot K ((y, x), t)
    dsimp only [F, sourcedLiftedHistoryMass]
    rw [hcov, hlw, hpr, hin]
    simp_rw [hchild]
    simp only [A, row, Finset.prod_mul_distrib]
    ring
  let W := (∏ _ ∈ pins, s ^ 2 * P) *
    ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, B
  have hW : 0 ≤ W := mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_nonneg fun _ _ => hB)
  have hsp (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      Summable (F h) ∧ (∑' u, F h u) ≤ (∏ i, Nm i) * W := by
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e => e.val.2) h.1.val
    let hc := (wickSpanningTrees_isTree h.1.property).connected
    have hp y i t : row h y i t ≤ s ^ 2 * P := by
      unfold row jetKernelOneStepParentRow
      exact mul_le_mul_of_nonneg_left (hpoint _ _) (sq_nonneg s)
    have hh := sourcedGraphSpatialTsum_of_mixedProfiles G hc root pins A hA Ahat Nm
      hdom hAs (fun i => hAbs i.val.val (Or.inr ⟨i, rfl⟩)) (hAbs root (Or.inl rfl))
      hN (fun i => hMass i.val.val (Or.inr ⟨i, rfl⟩)) (hMass root (Or.inl rfl))
      (row h) (fun _ => s ^ 2 * P) (fun _ => B) (fun _ => by positivity) (fun _ => hB)
      (hrow h) (fun y i _ => hp y i) (fun y i _ => (hrows h y i).1) (fun y i _ => hrowB h y i)
    let Y := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot
    let Z := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    let X := ℤ × ℤ
    let reindex : (Y × Z) × X ≃ (Y × X) × Z :=
      { toFun := fun ((y, x), t) => ((y, t), x)
        invFun := fun ((y, t), x) => ((y, x), t)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let f (u : (Y × X) × Z) :=
      (∏ i, A i (u.1.1 i) (u.2.val i + u.1.2)) *
        ∏ i, row h u.1.1 i (u.2.val i.val - u.2.val (renormalizedAnchorParent G hc root i))
    change Summable f ∧ (∑' u, f u) ≤ (∏ i, Nm i) * W at hh
    have heq : F h = f ∘ reindex := by
      funext u
      exact hF h u.1.1 u.1.2 u.2
    rw [heq]
    exact ⟨(reindex.summable_iff (f := f)).mpr hh.1, (reindex.tsum_eq f).le.trans hh.2⟩
  have hNn (i : Fin (r + 1)) : 0 ≤ Nm i := by
    by_cases hi : i = root
    · exact (tsum_nonneg (fun (p : _ × (ℤ × ℤ)) => hA i p.1 p.2)).trans (hMass i (Or.inl hi))
    · by_cases hp : (⟨i, hi⟩ : {i : Fin (r + 1) // i ≠ root}) ∈ pins
      · exact (tsum_nonneg (fun (p : _ × (ℤ × ℤ)) => hA i p.1 p.2)).trans
          (hMass i (Or.inr ⟨⟨⟨i, hi⟩, hp⟩, rfl⟩))
      · exact (tsum_nonneg (fun y => (hA i y 0).trans (hdom ⟨i, hi⟩ hp y 0))).trans
          (hN ⟨i, hi⟩ hp)
  have hcount := jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex F
    _ (mul_nonneg (Finset.prod_nonneg (fun i _ => hNn i)) hW)
    (fun h => (hsp h).1) (fun h => (hsp h).2)
  have he : (fun u => ∑ h, F h u) =
      (fun z => ∑ h, sourcedLiftedHistoryMass a h g K e κ s z) ∘ eq.symm := rfl
  rw [he] at hcount
  refine ⟨eq.symm.summable_iff.mp hcount.1, ?_⟩
  rw [← eq.symm.tsum_eq]
  exact hcount.2

end TiltedIsing.Impl.RG
