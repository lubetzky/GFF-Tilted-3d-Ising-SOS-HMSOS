-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryGluing
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryShiftedSum
import Mathlib.Tactic

/-! # Absolute spatial sum of the retained sampling difference -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- At a fixed Wick history, sum the sampled output site together with the
child configurations and their anchors. The retained difference charges
only the marked child's first moment. In the term where a contracted
leg has already moved on a selected line, its row is translated before
taking the anchor sum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_spatialSum_of_moment (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ → κ ≤ κ₀ →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (moved : Option {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ) (slot : Fin n),
        (hslot : a.owner (Fin.natAdd (q + q) slot) = root) →
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let b i := jetKernelOneStepParentBlackSlot a h root i
        let w i := jetKernelOneStepParentWhiteSlot a h root i
        let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
          (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
        let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
        let childBlack i := a.owner (b i) = i.val
        let K (z : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement z)
        (∀ i, moved = some i → P i = root) →
        ∀ (M : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (Fin.natAdd (q + q) slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (M i y * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else M i y * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i y, 0 ≤ M i y) →
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1).val
            let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
            let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
            let m i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
            (jetPositionWeight κ s (Fin.cons source (Function.update y slot u.2)) *
              ‖K (y slot - u.2) - K (source - u.2)‖) *
              (∏ i, s ^ 2 * ‖g.value (l i) (m i)‖) * ∏ i, M i (u.1.1 i)
          Summable F ∧ (∑' u, F u) ≤ C * (∏ i, N i) *
            ∏ _i : {i : Fin (r + 1) // i ≠ root}, (c₁ * s) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hcutoff⟩ := sourceRGMarkedChildSites_retainedDifference_sum D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ g s S hκ r q n a h root pivot moved source slot hslot Y X b w G P childBlack K
    hm M N charge A hM hMass F
  let parent i := if childBlack i then w i else b i
  let shift (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) :=
    if moved = some i then source - (jetKernelOneStepRelativeOccurrence a pivot y (parent i)).2 else 0
  have hc (y : Y root) : 0 ≤ charge y := mul_nonneg S.scale_pos.le (norm_nonneg _)
  have hA (i : Fin (r + 1)) (y : Y i) : 0 ≤ A i y := by
    unfold A
    split
    · exact mul_nonneg (mul_nonneg (hM i y) (Real.exp_nonneg _)) (hc _)
    · exact mul_nonneg (hM i y) (Real.exp_nonneg _)
  have hF (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) : 0 ≤ F u := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)))
      (Finset.prod_nonneg fun i _ => hM i (u.1.1 i))
  let B (v : ((i : Fin (r + 1)) → Y i) × X) := ∑' t, F (v, t)
  have hB (v) : 0 ≤ B v := tsum_nonneg fun t => hF (v, t)
  have hfiber (y : (i : Fin (r + 1)) → Y i) (x : X) :
      Summable (fun t => F ((y, x), t)) ∧
        B (y, x) ≤ C * (∏ i, A i (y i)) *
          ∏ i, jetKernelOneStepParentRow a g.value κ s root pivot h y i
            (x.val i.val - x.val (P i) - shift y i) := by
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, x)).val
    let U := Real.exp (κ * Real.sqrt (s * Metric.diam
      (⋃ i, sourceRGMarkedChildSites a z root source i)))
    let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
    let v i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
    let L := ∏ i, s ^ 2 * ‖g.value (l i) (v i)‖
    let m := ∏ i, M i (y i)
    have hL : 0 ≤ L := Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hm₀ : 0 ≤ m := Finset.prod_nonneg fun i _ => hM i (y i)
    have hcut := hcutoff κ S.kappa_nonneg hκ j a z root source slot hslot
    have hcharge : s * ‖rgIntegerDisplacement ((z (Fin.natAdd (q + q) slot)).2 - source)‖ =
        charge (y root) := by
      rw [sourceRGRetainedDisplacement_eq_markedChild a root pivot y x source slot hslot]
      unfold charge jetKernelOneStepRelativeOccurrence
      have transport (k l : Fin (r + 1)) (hkl : k = l) (i : Fin (a.words k).length) :
          (y k).val i = (y l).val (Fin.cast (congrArg (fun v => (a.words v).length) hkl) i) := by
        cases hkl
        rfl
      rw [transport _ _ hslot]
    dsimp only at hcut
    rw [hcharge] at hcut
    refine ⟨(hcut.1.mul_right L).mul_right m, ?_⟩
    change (∑' t, _ * L * m) ≤ _
    rw [tsum_mul_right, tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcut.2 hL) hm₀).trans ?_
    have hrow := sourceRGOrdinaryHistory_afterSelectedMove_unionWeight_le
      g a h root pivot y x moved source κ s S.kappa_nonneg S.scale_pos.le hm
    let W (i : Fin (r + 1)) := if i = root then jetPositionWeight κ s
      (Fin.cons source (fun k => ((y i).val k).2)) else jetPositionWeight κ s (fun k => ((y i).val k).2)
    have hchild (i : Fin (r + 1)) :
        A i (y i) = (M i (y i) * W i) * (if i = root then charge (y root) else 1) := by
      by_cases hi : i = root
      · subst i
        simp [A, W]
      · simp [A, W, hi]
    have hprod : (∏ i, A i (y i)) = m * (∏ i, W i) * charge (y root) := by
      simp only [hchild, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, m]
    change U * (C * charge (y root)) * L * m ≤ _
    calc
      _ = (C * charge (y root) * m) * (U * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrow (mul_nonneg (mul_nonneg hC.le (hc _)) hm₀)
      _ = _ := by rw [hprod]; dsimp only [W, shift]; ring
  obtain ⟨hBs, hBsum⟩ := sourceRGOrdinaryHistory_spatialSum_of_markedMass
    S a h root pivot shift A N B C hC.le hA hMass hB (fun y x => (hfiber y x).2)
  have hFs : Summable F := (summable_prod_of_nonneg hF).mpr
    ⟨fun v => (hfiber v.1 v.2).1, hBs⟩
  exact ⟨hFs, hFs.tsum_prod.trans_le hBsum⟩

end TiltedIsing.Impl.RG
