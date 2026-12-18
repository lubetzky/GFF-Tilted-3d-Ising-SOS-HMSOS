-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedHistory

/-! # Complete selected majorant with separate bulk and sourced line costs -/

public section

namespace TiltedIsing.Impl.RG

open Classical
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The complete sourced selected majorant retains the scale area for each
additional sourced child. The output weight joins the fixed sources and the
retained fields before the norm. -/
theorem sourcedJetBBF_completeMass_le_of_mixedProfiles
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s lam P : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hlam : 0 ≤ lam) (hP : 0 ≤ P)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (hpoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → Q[Γ])
    {ι : Type*} [Fintype ι] (eOut : ι → Q[Γ]) (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (pins : Finset {i : Fin (r + 1) // i ≠ root}) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0}
    let A (i : Fin (r + 1)) (y : Y i) (t : Q[Γ]) :=
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
    ∀ (bulk : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
      (∀ i, 0 ≤ N i) →
      (∀ i : {i : Fin (r + 1) // i ≠ root}, i ∉ pins → ∀ y t, A i.val y t ≤ bulk i.val y) →
      (∀ i : {i : Fin (r + 1) // i ≠ root}, i ∉ pins → (∑ y, bulk i.val y) ≤ N i.val) →
      (∀ i : pins, (∑ y, ∑ t, A i.val.val y t) ≤ N i.val.val) →
      (∑ y, ∑ t, A root y t) ≤ N root →
    let weight (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim eOut x)))
    (∑' y : Fin (q + q + n) → JetLeg × Q[Γ],
      jetKernelOneStepCompleteMajorant a g K 1 weight y) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q //
          Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((∏ i, N i) * ((s ^ 2 * P) ^ pins.card * lam ^ (r - pins.card))) := by
  intro Y A bulk N hN hdom hBulk hPins hRoot weight
  letI : DecidablePred (fun x : Fin (r + 1) → Q[Γ] => x root = 0) :=
    fun _ => Classical.propDecidable _
  let E := sourcedSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot
  let U := (JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot ×
    {x : Fin (r + 1) → Q[Γ] // x root = 0}) × Q[Γ]
  let F (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (u : U) :=
    let z := E.symm u
    weight (fun i => (z (Fin.natAdd (q + q) i)).1)
      (fun i => (z (Fin.natAdd (q + q) i)).2) *
      ‖jetKernelOneStepInputProduct a K z‖ *
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖
  have hA (i : Fin (r + 1)) (y : Y i) (t : Q[Γ]) : 0 ≤ A i y t := by
    dsimp only [A]
    positivity
  have hF (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      (∑' u, F h u) ≤ (∏ i, N i) * ((s ^ 2 * P) ^ pins.card * lam ^ (r - pins.card)) := by
    rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hComm (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot) :
        (∑ x : {x : Fin (r + 1) → Q[Γ] // x root = 0}, ∑ t : Q[Γ], F h ((y, x), t)) =
          ∑ t : Q[Γ], ∑ x : {x : Fin (r + 1) → Q[Γ] // x root = 0}, F h ((y, x), t) :=
      Finset.sum_comm
    simp_rw [hComm]
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e => e.val.2) h.1.val
    let line := jetBBFParentRow a g (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot h
    let L (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot)
        (x : {x : Fin (r + 1) → Q[Γ] // x root = 0}) :=
      ∏ i, line y i (x.val i.val - x.val
        (renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root i))
    calc
      _ ≤ ∑ y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot,
          ∑ t : Q[Γ], ∑ x : {x : Fin (r + 1) → Q[Γ] // x root = 0},
            (∏ i, A i (y i) (x.val i + t)) * L y x := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun t _ =>
          Finset.sum_le_sum fun x _ => ?_
        dsimp only [F]
        rw [show E.symm ((y, x), t) = (sourcedSpatialEquiv
          (L := JetLeg) (X := Q[Γ]) a root pivot).symm ((y, x), t) from rfl,
          sourcedInputProduct_relative a root pivot K ((y, x), t)]
        let z := (sourcedSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm ((y, x), t)
        let w := weight (fun i => (z (Fin.natAdd (q + q) i)).1)
          (fun i => (z (Fin.natAdd (q + q) i)).2)
        let cov := ‖contractionCovarianceProduct
          (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖
        let rowWeight (i : Fin (r + 1)) :=
          (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
            (Sum.elim (e i) (fun j => ((y i).val j).2 + (x.val i + t)))))
        let child (i : Fin (r + 1)) := ‖K i (fun j => ((y i).val j).1)
          (fun j => ((y i).val j).2 + (x.val i + t))‖
        have hg : w * cov ≤ (∏ i, rowWeight i) * L y x :=
          sourcedJetBBF_glue Γ a g ht κ s hκ hs root pivot e eOut hOut h y x t
        change w * (∏ i, child i) * cov ≤ (∏ i, rowWeight i * child i) * L y x
        calc
          _ = (w * cov) * ∏ i, child i := mul_right_comm _ _ _
          _ ≤ ((∏ i, rowWeight i) * L y x) * ∏ i, child i :=
            mul_le_mul_of_nonneg_right hg (Finset.prod_nonneg fun i _ => norm_nonneg _)
          _ = _ := by
            rw [show (∏ i, rowWeight i * child i) = (∏ i, rowWeight i) * ∏ i, child i
              from Finset.prod_mul_distrib]
            exact mul_right_comm _ _ _
      _ ≤ _ := sourcedJetBBF_historyMass_le_of_mixedProfiles Γ a g ht κ s lam P hs hlam hP
        hline hpoint root pivot h pins A bulk N hA hdom hBulk hPins hRoot
  have hbound : 0 ≤ (∏ i, N i) * ((s ^ 2 * P) ^ pins.card * lam ^ (r - pins.card)) := by
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hN i) (by positivity)
  have hc := jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex F
    _ hbound (fun _ => Summable.of_finite) hF
  rw [← E.symm.tsum_eq]
  refine (tsum_congr fun u => ?_).trans_le hc.2
  unfold jetKernelOneStepCompleteMajorant
  rw [jetKernelOneStep_majorant_eq_history_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [one_pow, mul_one, F, mul_assoc]

end TiltedIsing.Impl.RG
