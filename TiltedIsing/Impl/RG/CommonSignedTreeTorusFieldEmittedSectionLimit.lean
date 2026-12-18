-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedSectionTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Exhaustion of the joint emitted-field, root and image sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

/-- A pointwise dominated corrected input remains dominated after the
spatial cutoff is applied to its outgoing word. -/
theorem emittedSection_correctedInput_of_expandedHistories
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (U E : SourceWord → Raw)
    (hU : ∀ w n a z, ‖U w n a z‖ ≤ ‖E w n a z‖)
    (hHistory : ∀ (w : SourceWord) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin w.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (π : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family gc.value (sourceRGRawMaskedInput d.family d.mask
          (fun j => E (subword w owner j))) (a ∘ π) (z ∘ π) i‖))
    (hRoot : ∀ w n a z, w.length ≤ 2 → 2 ≤ n →
      Summable (vacuumPlanarCorrectionRootEnvelope gc E w n a z)) :
    let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
    let UV (V : Finset Pt) :=
      vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U))
    ∀ w n a z, w.length ≤ 2 → 2 ≤ n →
      (∀ V, ‖UV V w n a z‖ ≤ ‖B w n a z‖) ∧
      Tendsto (fun V => UV V w n a z) atTop (𝓝 (orderedField gc U w n a z)) := by
  intro B UV w n a z hw hn
  have hSection (k : ℕ) (x : Fin k → Pt) :
      ∀ᶠ V : Finset Pt in atTop, ∀ j, x j ∈ V :=
    (eventually_ge_atTop (Finset.univ.image x)).mono
      (fun _ hV j => hV (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hlim (w' : SourceWord) (k : ℕ) (l : Fin k → JetLeg) (x : Fin k → Pt) :
      Tendsto (fun V => vacuumPlanarSpatialRestrict V U w' k l x) atTop (𝓝 (U w' k l x)) := by
    apply tendsto_const_nhds.congr'
    exact (hSection k x).mono (fun V hV => (ite_eq_left hV).symm)
  have hDom (V : Finset Pt) (w' : SourceWord) (k : ℕ) (l : Fin k → JetLeg) (x : Fin k → Pt) :
      ‖vacuumPlanarSpatialRestrict V U w' k l x‖ ≤ ‖E w' k l x‖ := by
    unfold vacuumPlanarSpatialRestrict
    split
    · exact hU _ _ _ _
    · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
  obtain ⟨hBound, hLimit⟩ := vacuumPlanar_orderedField_limit_of_expandedEnvelope
    gc (fun V => vacuumPlanarSpatialRestrict V U) U E w n a z hlim hDom hU
    (hHistory w) (hRoot w n a z hw hn)
  constructor
  · intro V
    unfold UV vacuumPlanarSpatialRestrict
    split
    · refine (hBound V).trans ?_
      simpa only [B, vacuumPlanarCorrectedCoefficientEnvelope, Complex.norm_real] using
        (Real.le_norm_self (∑' i, vacuumPlanarCorrectionRootEnvelope gc E w n a z i))
    · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
  · exact hLimit.congr' ((hSection n z).mono (fun V hV => (ite_eq_left hV).symm))

/-- The native section limit in a fixed emitted word uses one majorant
on the joint carrier. The summand may include any bounded multiplier
independent of the section, such as the evaluation of a fixed jet
word in a retained grid coordinate. -/
theorem emittedSection_tsum_tendsto_of_rootMajorant
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (UV : Finset Pt → SourceWord → Raw) (U : SourceWord → Raw)
    (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) (n : ℕ) (a : Fin n → JetLeg) :
    let Y := {f : CoefficientRgEdge // f.2 = e.2 ∧ anchor f - anchor e ∈ Γ}
    let J := (OrderedFieldRoot × Y) × (Fin n → Pt)
    let row (K : SourceWord → Raw) (u : J) :=
      orderedFieldRoot g K [e,u.1.2.val] u.1.1 n a u.2
    ∀ (B : J → ℝ), Summable B →
      (∀ V u, ‖row (UV V) u‖ ≤ B u) →
      (∀ u, Tendsto (fun V => row (UV V) u) atTop (𝓝 (row U u))) →
      ∀ (f : J → ℂ) (C : ℝ), (∀ u, ‖f u‖ ≤ C) →
        Tendsto (fun V => ∑' u, f u * row (UV V) u) atTop (𝓝 (∑' u, f u * row U u)) := by
  intro Y J row B hB hDom hPoint f C hC
  apply tendsto_tsum_of_dominated_convergence (hB.mul_left C)
  · intro u
    exact (hPoint u).const_mul _
  · apply Eventually.of_forall
    intro V u
    rw [norm_mul]
    exact mul_le_mul (hC u) (hDom V u) (norm_nonneg _) ((norm_nonneg _).trans (hC u))

end TiltedIsing.Impl.RG.Packet3

