-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelOriginReadoutBound
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # The quartic budget of the actual native prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- The quartic stored in the native history is exactly the
quartic of the normalized input prepared for that shell. The initial
shell reads the corrected endpoint, and at positive shells the 
trim contributes zero to the quartic readout. -/
theorem PhysicalT3ReferenceHistory.quartic_eq_preparedReadout
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (j : ℕ) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell j
    let I := PhysicalT2BulkHistory.input A V j
    I.FiniteAt κ ρ s →
    ((u j).1 (Fin.last j)).1.2.2 = (I.localReadout s).quartic := by
  intro D s I hI
  rw [h.eq_state j]
  cases j with
  | zero =>
    let v := jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0))
    have hInput : I = V := physicalT2_firstInput A V v
    rw [hInput]
    rfl
  | succ k =>
    let L := (PhysicalT2BulkHistory.prescription A V).localCoefficients (k + 1)
    let g : JetSamplingKernel := jetF54SamplingKernel D
    let R := @JetKernel.trim g _ (PhysicalT2BulkHistory.normalized A V (k+1)) D.shell (k+1)
    have hSplit : I = (JetKernel.localize A.shell.p s L).add R :=
      PhysicalT2BulkHistory.input_succ A V k
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hR : R.FiniteAt κ ρ s :=
      PhysicalT2BulkHistory.finite_trim_of_input s hs.le L R (hSplit ▸ hI)
    have hIrr : R.IsIrrelevant :=
      @JetKernel.trim_isIrrelevant g _ (PhysicalT2BulkHistory.normalized A V (k+1)) D.shell (k+1)
    have hRead := JetKernel.localReadout_localize_add_irrelevant hIrr hR hκ hρ hs L
    have hRead' : I.localReadout s = L :=
      (congrArg (fun X : JetKernel A.shell.p => X.localReadout s) hSplit).trans hRead
    exact congrArg JetLocalCoefficients.quartic hRead'.symm

/-- A common bound for the actual prepared bulk norms fixes a common
quartic activity for the kinetic and terminal estimates, at all
depths of the same prefix. -/
theorem PhysicalT3ReferenceHistory.quartic_le_of_inputNorm
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) {κ ρ M δ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell
    let I := PhysicalT2BulkHistory.input A V
    (∀ j, (I j).FiniteAt κ ρ (s j)) →
    (∀ j, ((I j).normAt κ ρ (s j)).toReal ≤ M * δ) →
    let e := (24 * M / ρ ^ 4) * δ
    0 ≤ e ∧ ∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e := by
  intro D s I hFinite hMass e
  refine ⟨by dsimp only [e]; positivity, fun j => ?_⟩
  rw [h.quartic_eq_preparedReadout j hκ hρ (hFinite j)]
  have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hBound := (hFinite j).localReadout_quartic_bound hκ.le hρ hs
  have hNorm := hBound.trans (mul_le_mul_of_nonneg_left (hMass j) (by norm_num : (0 : ℝ) ≤ 24))
  have hPower : 0 < ρ ^ 4 := pow_pos hρ _
  calc
    _ ≤ (24 * (M * δ)) / ρ ^ 4 := (le_div_iff₀' hPower).mpr hNorm
    _ = e := by dsimp only [e]; ring

end TiltedIsing.Impl.RG.Packet3
