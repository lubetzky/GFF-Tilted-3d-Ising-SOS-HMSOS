-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedSectionLimit
import Mathlib.Tactic

/-! # The joint section majorant from the relative native root budget -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

/-- Take the absolute envelope before any native contraction is summed.
Once the relative native mass is available, this gives one majorant
for every section and pointwise convergence on the same root carrier.
The original allocated formula handles the self root as well. -/
theorem emittedSection_rootMajorant_of_relativeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (UV : Finset Pt → SourceWord → Raw) (U B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hUV : ∀ V w n a x, ‖UV V w n a x‖ ≤ ‖B w n a x‖)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (hlim : ∀ w n a x, Tendsto (fun V => UV V w n a x) atTop (𝓝 (U w n a x)))
    (hHistory : ∀ (w : SourceWord) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin w.length → Fin (r+1)) (a : Fin d.external → JetLeg)
      (z : Fin d.external → Pt) (π : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value (sourceRGRawMaskedInput d.family d.mask
          (fun j => B (subword w owner j))) (a ∘ π) (z ∘ π) i‖))
    {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) :
    let Y := {f : CoefficientRgEdge // f.2 = e.2 ∧ anchor f - anchor e ∈ Γ}
    Summable (fun z : CorrectionRetainedWord pin 2 × OrderedFieldRoot =>
      correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j), e.2)) n
        (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2) →
    let J := (OrderedFieldRoot × Y) × (Fin n → Pt)
    let row (K : SourceWord → Raw) (u : J) := orderedFieldRoot g K [e,u.1.2.val] u.1.1 n a u.2
    let M (u : J) := vacuumPlanarCorrectionRootEnvelope g B [e,u.1.2.val] n a u.2 u.1.1
    (∀ u, 0 ≤ M u) ∧ Summable M ∧
      (∀ V u, ‖row (UV V) u‖ ≤ M u) ∧
      ∀ u, Tendsto (fun V => row (UV V) u) atTop (𝓝 (row U u)) := by
  intro Y hRoots J row M
  obtain ⟨hNonneg, hSummable, _, _⟩ :=
    emittedSection_relativeRoots_mass_le g B hB pin a Γ e hκ hs hRoots
  refine ⟨hNonneg, hSummable, ?_⟩
  have hRow (u : J) : (∀ V, ‖row (UV V) u‖ ≤ M u) ∧
      Tendsto (fun V => row (UV V) u) atTop (𝓝 (row U u)) := by
    let word := [e,u.1.2.val]
    have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :=
      vacuumPlanarAllocatedCorrection_limit_of_histories g d UV U B word hlim hUV hU n a u.2
        (hHistory word r d)
    rcases u with ⟨⟨_ | (d | ⟨r,d⟩),f⟩,x⟩
    · exact ⟨fun V => hUV V _ _ _ _, hlim _ _ _ _⟩
    · simpa only [M, row, vacuumPlanarCorrectionRootEnvelope,
        vacuumPlanar_orderedFieldRoot_unary_eq_allocated] using hDatum d.datum
    · exact hDatum d
  exact ⟨fun V u => (hRow u).1 V, fun u => (hRow u).2⟩

end TiltedIsing.Impl.RG.Packet3

