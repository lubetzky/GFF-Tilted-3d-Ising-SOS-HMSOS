-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldEnvelope
import Mathlib.Tactic

/-! # Absolute corrected root control at each finite output coordinate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

/-- A relative root envelope controls every fixed emitted coordinate
and every finite source word, including a subword of any lifted word.
The fixed coordinate determines the pin and the translated sources. -/
theorem allWord_correctionRoots_summable_of_relativeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    {κ s : ℝ} (hs : 0 < s) {k m : ℕ} (w : Fin m → CoefficientRgEdge)
    (a : Fin (k+2) → JetLeg) (z : Fin (k+2) → Pt) :
    let pin : Fin (k+2) := 0
    let row (i : CorrectionRetainedWord pin m × OrderedFieldRoot) :=
      correctionRetainedWordWeight κ s i.1 * vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord (i.1.2 j),(w j).2))
        (k+2) (Prod.fst ∘ i.1.1.val) (Prod.snd ∘ i.1.1.val) i.2
    Summable row →
      Summable (vacuumPlanarCorrectionRootEnvelope g B (List.ofFn w) (k+2) a z) := by
  intro pin row hRow
  let t := -z pin
  let q : CorrectionRetainedWord pin m :=
    (⟨fun j => (a j,z j+t), add_neg_cancel _⟩,
      fun j => selectedPatchFourierCoord ((w j).1 + selectedPatchFourierCoord t))
  let f (e : CoefficientRgEdge) : CoefficientRgEdge :=
    (e.1 + selectedPatchFourierCoord t,e.2)
  have hWord : (List.ofFn fun j => (selectedPatchFourierCoord (q.2 j),(w j).2)) =
      (List.ofFn w).map f := by
    rw [List.map_ofFn]
    congr 1
    funext j
    refine Prod.ext ?_ rfl
    change selectedPatchFourierCoord (selectedPatchFourierCoord ((w j).1 + selectedPatchFourierCoord t)) =
      (w j).1 + selectedPatchFourierCoord t
    ext <;> simp [selectedPatchFourierCoord]
  let c := correctionRetainedWordWeight κ s q
  have hc : 0 < c := by unfold c correctionRetainedWordWeight; positivity
  have hInj : Function.Injective (fun u : OrderedFieldRoot => (q,u)) :=
    fun _ _ he => congrArg Prod.snd he
  have h := hRow.comp_injective hInj
  have he (u : OrderedFieldRoot) :
      row (q,u) = c * vacuumPlanarCorrectionRootEnvelope g B (List.ofFn w) (k+2) a z u := by
    unfold row
    rw [hWord,show Prod.snd ∘ q.1.val = (fun j => z j+t) from rfl]
    rw [vacuumPlanarCorrectionRootEnvelope_translate_of_input g B t f (hB t)]
    rfl
  have ht := h.congr (fun u => he u)
  simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using ht.mul_left c⁻¹

/-- On a restricted section of the corrected input, pointwise
summability of the expanded envelope gives the original signed
correction root sum. The same envelope bounds the termwise exhaustion. -/
theorem allWord_correctionRoots_hasSum_of_relativeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp) (hρ : 0 < ρ)
    (B U : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ s))
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (w : SourceWord) (k : ℕ) (a : Fin (k+2) → JetLeg) (z : Fin (k+2) → Pt)
    (hMass : Summable (vacuumPlanarCorrectionRootEnvelope g B w (k+2) a z)) :
    let row (i : OrderedFieldRoot) := orderedFieldRoot g U w i (k+2) a z
    Summable (fun i => ‖row i‖) ∧ HasSum row (orderedField g U w (k+2) a z) := by
  intro row
  have hDom (i : OrderedFieldRoot) : ‖row i‖ ≤
      vacuumPlanarCorrectionRootEnvelope g B w (k+2) a z i :=
    (allWord_orderedFieldRoot_limit_of_relativeSectors (l := pure ()) G hρ
      (fun _ : Unit => U) U B hB hSector (fun _ => hU) hU
      (fun _ _ _ _ => tendsto_const_nhds) w (k+2) a z i).1 ()
  have h := hMass.of_nonneg_of_le (fun _ => norm_nonneg _) hDom
  exact ⟨h, (orderedField_eq_tsum_roots_of_summable g U w (k+2) a z h).symm ▸ h.of_norm.hasSum⟩

end TiltedIsing.Impl.RG.Packet3

