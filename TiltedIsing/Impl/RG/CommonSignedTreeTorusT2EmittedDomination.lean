-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedMass
import Mathlib.Tactic

/-! # Absolute domination on the signed native root carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Filter
open scoped Topology

/-- With finite relative child sectors, the emitted positive
envelope dominates the actual signed contraction at each ordered root. -/
theorem physicalT2_orderedRoot_norm_le_of_sectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp) (hρ : 0 < ρ)
    (U B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hSector : ∀ {m : ℕ}, ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (i : OrderedFieldRoot) :
    ‖orderedFieldRoot g U e i n a x‖ ≤ vacuumPlanarCorrectionRootEnvelope g B e n a x i := by
  have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :=
    (vacuumPlanarAllocatedCorrection_limit_of_histories (l := pure ()) g d (fun _ : Unit => U)
      U B e (fun _ _ _ _ => tendsto_const_nhds) (fun _ => hU) hU n a x
      (fun owner a z π => emittedNative_history_summable_of_relativeSectors G hρ
        B hB hSector e d owner (a ∘ π) (z ∘ π))).1 ()
  rcases i with _ | (d | ⟨r,d⟩)
  · exact hU _ _ _ _
  · rw [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]
    exact hDatum d.datum
  · exact hDatum d

/-- Summability of the dominant envelope transfers to the actual signed
roots and bounds the summable outgoing coefficient on every sector. -/
theorem physicalT2_orderedField_mass_of_envelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ ρ' : ℝ} {m : ℕ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (U B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hSector : ∀ {l : ℕ}, ∀ typ : Fin l → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (typ : Fin m → Fin 3) :
    let J := (Σ k, CorrectionPositiveWord k m) × OrderedFieldRoot
    let M (u : J) := vacuumPlanarCorrectionSectorRoot g B typ κ ρ' s u.1 u.2
    let row (u : J) := correctionSectorRow (fun e => orderedFieldRoot g U e u.2) typ κ ρ' s u.1
    Summable M →
      Summable row ∧ Summable (correctionSectorRow (orderedField g U) typ κ ρ' s) ∧
      (∑' z, correctionSectorRow (orderedField g U) typ κ ρ' s z) ≤ ∑' u, M u := by
  intro J M row hM
  have hs := G.scale_pos
  have h₀ (u : J) : 0 ≤ row u := by
    unfold row correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hle (u : J) : row u ≤ M u := by
    unfold row M correctionSectorRow correctionRelativeSourceMass vacuumPlanarCorrectionSectorRoot
    dsimp only
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left (physicalT2_orderedRoot_norm_le_of_sectors G hρ U B hB hSector hU ..)
    unfold correctionRetainedWordWeight
    positivity
  have hr := hM.of_nonneg_of_le h₀ hle
  have hOut := orderedField_sectorRows_summable_of_rootMass g U typ κ hρ' hs hr
  refine ⟨hr,hOut,?_⟩
  have hS := (summable_prod_of_nonneg h₀).mp hr
  refine (hOut.tsum_le_tsum (fun z => ?_) hS.2).trans
    (hr.tsum_prod.symm ▸ hr.tsum_le_tsum hle hM)
  let word := List.ofFn fun j => (selectedPatchFourierCoord (z.2.2 j),typ j)
  let f (i : OrderedFieldRoot) := orderedFieldRoot g U word i (z.1+2)
    (Prod.fst ∘ z.2.1.val) (Prod.snd ∘ z.2.1.val)
  let w := (ρ'^(z.1+2) * s^(((z.1+2 : ℕ) : ℝ)/2-2)) * correctionRetainedWordWeight κ s z.2
  have hw : 0 < w := by unfold w correctionRetainedWordWeight; positivity
  have hrw : ∀ i, row (z,i) = w * ‖f i‖ := by
    intro i
    exact (mul_assoc _ _ _).symm
  have hf := (summable_mul_left_iff hw.ne').mp ((hS.1 z).congr hrw)
  simp_rw [hrw,tsum_mul_left]
  unfold correctionSectorRow correctionRelativeSourceMass
  rw [← mul_assoc, orderedField_eq_tsum_roots_of_summable g U _ _ _ _ hf]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hf) hw.le

end TiltedIsing.Impl.RG.Packet3
