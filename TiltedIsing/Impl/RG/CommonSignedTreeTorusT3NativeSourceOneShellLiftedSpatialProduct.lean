-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellLiftedDatum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedSpatial

/-! # Lifted history mass in absolute and relative anchors -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The lifted history majorant is the product of child profiles and parent
rows in the same relative coordinates used by the quotient fold. -/
theorem sourcedLiftedHistoryMass_eq_spatialProduct
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (κ s : ℝ) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) (t : ℤ × ℤ) :
    let A (i : Fin (r + 1)) (t : ℤ × ℤ) :=
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => ((y i).val j).2 + t)))) *
        ‖K i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2 + t)‖
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e => e.val.2) h.1.val
    let hc := (wickSpanningTrees_isTree h.1.property).connected
    sourcedLiftedHistoryMass a h g K e κ s ((sourcedSpatialEquiv a root pivot).symm ((y, x), t)) =
      (∏ i, A i (x.val i + t)) * ∏ i, jetKernelOneStepParentRow a g κ s root pivot h y i
        (x.val i.val - x.val (renormalizedAnchorParent G hc root i)) := by
  intro A G hc
  let eq := sourcedSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot
  change sourcedLiftedHistoryMass a h g K e κ s (eq.symm ((y, x), t)) = _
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
  dsimp only [sourcedLiftedHistoryMass]
  rw [hcov, hlw, hpr, hin]
  simp_rw [hchild]
  simp only [A, Finset.prod_mul_distrib]
  ring

end TiltedIsing.Impl.RG
