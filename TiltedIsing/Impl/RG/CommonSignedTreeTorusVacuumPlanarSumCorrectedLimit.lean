-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumMarkedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusNativeBulkVacuumTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionVacuumBudget
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Joint corrected-row convergence from a coefficient envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer
open scoped Topology

/-- A fixed corrected vacuum history depends continuously on all of its
complete vertex coefficients. This applies also to the unary order
and to two marks assigned to one vertex. -/
theorem bulkVacuumBBFRow_tendsto_of_coefficients
    {ι : Type*} {p : Fin 2 → ℝ × ℝ} {L : Filter ι}
    (g : JetKernelOneStepPairingData p) (U : ι → SourceWord → Raw)
    (V : SourceWord → Raw) (e : SourceWord) (i : BulkVacuumRowIndex e.length)
    (h : ∀ w n a x, Tendsto (fun t => U t w n a x) L (𝓝 (V w n a x))) :
    Tendsto (fun t => bulkVacuumBBFRow g (U t) e i) L (𝓝 (bulkVacuumBBFRow g V e i)) := by
  classical
  rcases i with ⟨r,d,a,z,k⟩
  unfold bulkVacuumBBFRow
  dsimp only
  apply Tendsto.const_mul
  apply Tendsto.mul_const
  unfold jetKernelOneStepInputProduct sourceRGRawMaskedInput
  apply tendsto_finsetProd Finset.univ
  intro i _
  split
  · exact h _ _ _ _
  · exact tendsto_const_nhds

/-- A coefficientwise absolute envelope on the corrected vertices
bounds each actual BBF row. Its tree, masks, allocation and contact
coefficient are already present in the row. -/
theorem bulkVacuumBBFRow_norm_le_of_coefficients
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U V : SourceWord → Raw)
    (e : SourceWord) (i : BulkVacuumRowIndex e.length)
    (h : ∀ w n a x, ‖U w n a x‖ ≤ ‖V w n a x‖) :
    ‖bulkVacuumBBFRow g U e i‖ ≤ ‖bulkVacuumBBFRow g V e i‖ := by
  classical
  rcases i with ⟨r,d,a,z,k⟩
  unfold bulkVacuumBBFRow
  dsimp only
  simp only [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold jetKernelOneStepInputProduct sourceRGRawMaskedInput
  rw [norm_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  split
  · exact h _ _ _ _
  · exact le_rfl

/-- A common envelope at the coefficient level suffices to identify
the corrected row limit jointly over the relative source image,
connected order, allocation, colour, positions and BBF history.
The infinite endpoint is the actual periodized bulk scalar supplied
by the signed bulk HasSum. -/
theorem vacuumPlanar_correctedRows_tendsto_of_coefficientEnvelope
    {ι : Type*} {p : Fin 2 → ℝ × ℝ} {L : Filter ι} (T : RGTorusShape)
    (g : JetKernelOneStepPairingData p) (U : ι → SourceWord → Raw)
    (V E : SourceWord → Raw) (e : CoefficientRgEdge)
    (hlim : ∀ w n a x, Tendsto (fun t => U t w n a x) L (𝓝 (V w n a x)))
    (henv : ∀ᶠ t in L, ∀ w n a x, ‖U t w n a x‖ ≤ ‖E w n a x‖) :
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    let J := Γ × BulkVacuumRowIndex 2
    Summable (fun j : J => ‖bulkVacuumBBFRow g E (word j.1) j.2‖) →
    HasSum (fun j : J => bulkVacuumBBFRow g V (word j.1) j.2)
      (∑' γ, connectedScalar g V (word γ)) →
    Tendsto (fun t => ∑' j : J, bulkVacuumBBFRow g (U t) (word j.1) j.2) L
      (𝓝 (∑' γ, connectedScalar g V (word γ))) := by
  intro Γ word J hsum hexact
  rw [← hexact.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro j
    exact bulkVacuumBBFRow_tendsto_of_coefficients g U V (word j.1) j.2 hlim
  · filter_upwards [henv] with t ht j
    exact bulkVacuumBBFRow_norm_le_of_coefficients g (U t) E (word j.1) j.2 ht

end TiltedIsing.Impl.RG.Packet3

