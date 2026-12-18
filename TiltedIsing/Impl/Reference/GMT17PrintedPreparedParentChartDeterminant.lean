-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDeterminant
public import TiltedIsing.Impl.Reference.GMT17NativeChartGroupedTransport
import Mathlib.Tactic

/-! # A fixed prepared parent in the checkerboard forest coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann

private theorem chartPoint_pairing (D : InfraredShellData) {j : ℕ}
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (l m : Fin 4 × Position) :
    planeFieldCovariance (planeCovariance j (KernelChart.z h))
        (chartGroupedFieldLift (Finsupp.single l 1))
        (chartGroupedFieldLift (Finsupp.single m 1)) =
      chartGroupedPointPairing D h l m := by
  rw [← chartGroupedPairing_eq_plane_of_norm_lt_one D h hz]
  simp [chartGroupedPairing]

private theorem chartPoint_pairing_zero_of_not_black_white (D : InfraredShellData)
    {j : ℕ} (h : Hist j) (l m : Fin 4 × Position)
    (hcolor : ¬ (l.1.val % 2 = 0 ∧ m.1.val % 2 = 1)) :
    ((chartCellCandidate D).pair h).value (chartZeroJetSite l.1 l.2) (chartZeroJetSite m.1 m.2) =
      0 := by
  change jetKernelOneStepShellPairing _ (chartZeroJetSite l.1 l.2)
    (chartZeroJetSite m.1 m.2) = 0
  exact ite_eq_right (fun hc => hcolor ⟨hc.1, hc.2.1⟩)

/-- For a fixed balanced assignment of cell labels, the signed fast part of a
prepared parent uses the actual chart line on the same original black and
white occurrences. The retained fields and their shuffle stay outside the
forest integral, in the original order. -/
theorem preparedParent_chartSelected_eq_signedTrees_of_reorder
    (D : InfraredShellData) {j s m n : ℕ}
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (A : PlaneWickDatum (s + 1) m) (l : PlaneSlot A.degree → Fin 4 × Position)
    (b w : Fin n → PlaneSlot A.degree)
    (σ : Equiv.Perm (Fin (planeInternalSlots A).length))
    (hσ : List.ofFn ((planeInternalSlots A).get ∘ σ) = List.ofFn b ++ List.ofFn w)
    (hb : ∀ i, (l (b i)).1.val % 2 = 0) (hw : ∀ i, (l (w i)).1.val % 2 = 1)
    (output : Fin (2 * (m + 1)) → Leg) :
    let F := fun i => chartGroupedFieldLift (Finsupp.single (l i) 1)
    let g := ((chartCellCandidate D).pair h).value
    let B := fun i => (b i).1
    let W := fun i => (w i).1
    let M := Matrix.of fun i k =>
      g (chartZeroJetSite (l (b i)).1 (l (b i)).2) (chartZeroJetSite (l (w k)).1 (l (w k)).2)
    planeExternalSign A *
        planeGroupedSelectedCoefficient (planeCovariance j (KernelChart.z h))
          Sigma.fst (planeInternalSlots A) A.external F output =
      (planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization n) *
        (∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
          ∑ c ∈ compatibleContractionHistories S.toList B W,
            (contractionHistorySign c : ℂ) * contractionCovarianceProduct M c *
              ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
                (wickResidualMatrix S B W M t c).det) *
        planeFieldWordCoefficient (F ∘ A.external) output := by
  classical
  intro F g B W M
  let C := planeCovariance j (KernelChart.z h)
  have hpair (u v : PlaneSlot A.degree) :
      planeFieldCovariance C (F u) (F v) = chartGroupedPointPairing D h (l u) (l v) :=
    chartPoint_pairing D h hz (l u) (l v)
  have hskew (u v : PlaneSlot A.degree) :
      planeFieldCovariance C (F u) (F v) = -planeFieldCovariance C (F v) (F u) := by
    rw [hpair, hpair, chartGroupedPointPairing, chartGroupedPointPairing, neg_sub]
  have hblack (i k : Fin n) : planeFieldCovariance C (F (b i)) (F (b k)) = 0 := by
    rw [hpair, chartGroupedPointPairing,
      chartPoint_pairing_zero_of_not_black_white D h (l (b i)) (l (b k)) (by simp [hb]),
      chartPoint_pairing_zero_of_not_black_white D h (l (b k)) (l (b i)) (by simp [hb]),
      sub_self]
  have hM :
      (Matrix.of fun i k => planeFieldCovariance C (F (b i)) (F (w k))) = M := by
    ext i k
    simp only [Matrix.of_apply, M, hpair, chartGroupedPointPairing, g]
    rw [chartPoint_pairing_zero_of_not_black_white D h (l (w k)) (l (b i)) (by simp [hw]),
      sub_zero]
  rw [planeGroupedSelectedCoefficient,
    preparedParent_groupedPfaffian_eq_replica_of_reorder C Sigma.fst (planeInternalSlots A)
      F b w σ hσ hskew hblack, hM]
  change planeExternalSign A * ((((σ.sign : ℤ) : ℂ) * pairNormalization n *
    gaussianReplicaConnectedMoment B W M) * planeFieldWordCoefficient (F ∘ A.external) output) = _
  rw [gaussianReplicaConnectedMoment_signed_tree_expansion]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
