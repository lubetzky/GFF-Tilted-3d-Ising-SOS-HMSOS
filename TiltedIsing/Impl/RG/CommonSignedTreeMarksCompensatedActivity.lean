-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksCompensatorActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBareActivity
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import Mathlib.Tactic

/-! # The complete ordinary child at a physical root -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3 Weak51
open scoped BigOperators ENNReal

local instance compensatedActivityFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The actual compensated empty word has linear rooted activity. The
bare endpoint spends a factor two for the Fermi lift and one exponential
per field for the support weight. The local contribution is paid by the
size of the selected counterterm. -/
theorem rootedOuterInputMass_le_of_reserve
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos)
    (ha : a.val ≤ T.spatialWeight.val) {u : ℝ} (hu : 0 ≤ u)
    (hc : 2 * c.val * Real.exp u ≤ T.fieldWeight.val) (root : FieldOccurrence) :
    (∑' (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt),
      let S := Finset.univ.image fun j => (correctionSite (l j, x j)).1
      if root ∈ S then
        ENNReal.ofReal (‖T.outerInput.value n l x‖ * (c.val^n / n.factorial) *
          Real.exp (a.val * anchoredTreeLength S)) * rootedTreeExpWeight (ENNReal.ofReal u) S
      else 0) ≤ ENNReal.ofReal d +
      ENNReal.ofReal (((∑ n ∈ Finset.range 5,
        ((Fintype.card JetLeg : ℝ) * c.val)^n) * Real.exp (4 * (a.val + u)) *
        (2 * T.outer.shell.dStar.val + 4)) * ‖T.parameter.val‖) := by
  classical
  have hc₀ : 0 < c.val := c.property
  let seed := movingFirstStepSignedKernel T.split (T.packetOne.K T.weight)
    T.packetOne.packingSize (T.packetOne.packing T.weight) 1 T.sites T.parameter
  have hseed : anchoredKernelNorm seed T.spatialWeight T.fieldWeight ≤ ENNReal.ofReal d := by
    have h := T.marked
    change firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight 0 ≤ _ at h
    rw [firstBulkSourceMarkedNorm_zero] at h
    simp only [Packet8NativeTrajectoryAt.bulk, movingFirstStepBulkKernel_zero_index] at h
    exact h
  let W := movingFirstStepPhysicalInteraction T.split T.packetOne.packingSize
    (T.packetOne.packing T.weight) (T.packetOne.K T.weight) T.parameter T.sites T.spatialWeight
    T.fieldWeight (movingNativeScale T.outer.shell.dStar) T.outer.shell.p
    (physicalT2_nativeSeparated T.outer) (hseed.trans_lt ENNReal.ofReal_lt_top).ne
  let J := JetKernel.localize T.outer.shell.p T.outer.shell.dStar.val
    (coefficientRgCompensatingJet T.parameter.val)
  let term (K : JetKernel T.outer.shell.p) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) : ℝ≥0∞ :=
    let S := Finset.univ.image fun j => (correctionSite (l j, x j)).1
    if root ∈ S then
      ENNReal.ofReal (‖K.value n l x‖ * (c.val^n / n.factorial) *
        Real.exp (a.val * anchoredTreeLength S)) * rootedTreeExpWeight (ENNReal.ofReal u) S
    else 0
  have hbare : (∑' n, ∑' l, ∑' x, term W.toJetKernel n l x) ≤ ENNReal.ofReal d :=
    (rootedBareInputMass_le_of_reserve W seed a c T.spatialWeight T.fieldWeight hu ha hc
      (fun _ _ _ => rfl) root).trans hseed
  have hlocal := rootedCompensatorMass_le T.outer.shell.p T.outer.shell.dStar.property.le
    T.parameter.val a c u hu root
  change (∑' n, ∑' l, ∑' x, term (W.toJetKernel.add J) n l x) ≤ _
  refine le_trans ?_ (add_le_add hbare hlocal)
  simp only [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun l =>
    ENNReal.tsum_le_tsum fun x => ?_
  simp only [term]
  split_ifs
  · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply ENNReal.ofReal_le_ofReal
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)) (Real.exp_nonneg _)
  · exact bot_le

end TiltedIsing.Impl.RG.P188
