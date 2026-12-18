-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectedLimit
import Mathlib.Tactic

/-! # The joint corrected limit from the expanded correction envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer
open scoped Topology

/-- A corrected coefficient uses the sum of absolute outer correction
roots, whose summands retain the original allocations and histories. -/
@[expose] noncomputable def vacuumPlanarCorrectedCoefficientEnvelope
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p)
    (E : SourceWord → Raw) : SourceWord → Raw :=
  fun e n α x => (∑' i, vacuumPlanarCorrectionRootEnvelope gc E e n α x i : ℝ)

private theorem vacuumPlanarCorrectionRootEnvelope_nonneg
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p)
    (E : SourceWord → Raw) (e : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (i : OrderedFieldRoot) : 0 ≤ vacuumPlanarCorrectionRootEnvelope gc E e n α x i := by
  rcases i with u | (d | ⟨r,d⟩)
  · exact norm_nonneg _
  · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
    positivity
  · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
    positivity

/-- The cutoff-corrected window row sum converges to the signed bulk
HasSum once the expanded coefficient envelope has joint native mass.
The row carrier includes empty children, unary contractions and
allocations of both source labels to a single child. -/
theorem vacuumPlanar_correctedRows_tendsto_of_expandedRootMass
    {I : Type*} {l : Filter I} {p : Fin 2 → ℝ × ℝ} (T : RGTorusShape)
    (gc g : JetKernelOneStepPairingData p) (K : I → SourceWord → Raw) (V E : SourceWord → Raw)
    (e : CoefficientRgEdge)
    (hlim : ∀ u n a z, Tendsto (fun t => K t u n a z) l (𝓝 (V u n a z)))
    (hK : ∀ t u n a z, ‖K t u n a z‖ ≤ ‖E u n a z‖)
    (hV : ∀ u n a z, ‖V u n a z‖ ≤ ‖E u n a z‖)
    (hHistory : ∀ (u : SourceWord) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin u.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family gc.value (sourceRGRawMaskedInput d.family d.mask
          (fun j => E (subword u owner j))) (a ∘ σ) (z ∘ σ) i‖))
    (hRoot : ∀ u n a z, Summable (vacuumPlanarCorrectionRootEnvelope gc E u n a z)) :
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    let J := Γ × BulkVacuumRowIndex 2
    let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
    Summable (fun j : J => ‖bulkVacuumBBFRow g B (word j.1) j.2‖) →
    HasSum (fun j : J => bulkVacuumBBFRow g (orderedField gc V) (word j.1) j.2)
      (∑' γ, connectedScalar g (orderedField gc V) (word γ)) →
    Tendsto (fun t => ∑' j : J, bulkVacuumBBFRow g (orderedField gc (K t)) (word j.1) j.2) l
      (𝓝 (∑' γ, connectedScalar g (orderedField gc V) (word γ))) := by
  intro Γ word J B hMass hsum
  have hPoint (u : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt) :=
    vacuumPlanar_orderedField_limit_of_expandedEnvelope gc K V E u n a z hlim hK hV
      (hHistory u) (hRoot u n a z)
  have hNorm u n a z : ‖B u n a z‖ = ∑' i, vacuumPlanarCorrectionRootEnvelope gc E u n a z i := by
    unfold B vacuumPlanarCorrectedCoefficientEnvelope
    rw [Complex.norm_real, Real.norm_of_nonneg]
    exact tsum_nonneg (vacuumPlanarCorrectionRootEnvelope_nonneg gc E u n a z)
  exact vacuumPlanar_correctedRows_tendsto_of_coefficientEnvelope T g
    (fun t => orderedField gc (K t)) (orderedField gc V) B e
    (fun u n a z => (hPoint u n a z).2)
    (Eventually.of_forall (fun t u n a z => hNorm u n a z ▸ (hPoint u n a z).1 t)) hMass hsum

end TiltedIsing.Impl.RG.Packet3

