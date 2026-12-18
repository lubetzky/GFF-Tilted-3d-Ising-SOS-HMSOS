-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeDegreeMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeOrderBudget
import Mathlib.Tactic

/-! # Absolute series on the native retained-order and allocation index -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The relative emitted carrier at one retained mask and jet datum. -/
abbrev EmittedNativeDatumWord {r n : ℕ} {degree : Fin (r+1) → ℕ}
    (v : EmittedNativeDegreeProfile degree n) :=
  CorrectionRetainedWord
    (⟨0, lt_of_lt_of_le Nat.zero_lt_two (emittedNativeDegreeDatum v).nonconstant⟩ :
      Fin (emittedNativeDegreeDatum v).external) 2

/-- The native allocated row includes the connected order factorial and
the source allocation factor. The retained permutation average and
field factorial are in the expansion and the relative weight. -/
@[expose] noncomputable def emittedNativeSeriesRow
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) (typ : Fin 2 → Fin 3) (n : ℕ)
    (u : Σ r : ℕ, Σ owner : Fin 2 → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
      Σ v : EmittedNativeDegreeProfile degree n, EmittedNativeDatumWord v) : ℝ :=
  let d := emittedNativeDegreeDatum u.2.2.2.1
  sourceAllocationFactor u.2.1 / ((u.1+1).factorial : ℝ) *
    emittedNativeAllocatedDatumRow g U d ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
      typ u.2.1 κ s u.2.2.2.2

/-- The absolute native series at a fixed emitted degree has the same
order margin as the corrected vacuum sum. The loss apart from the
source reserve is exactly the engineering factor of the emitted sector. -/
theorem emittedNativeSeries_mass_le_of_relativeSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (hsmall : 2*(Ci/Cg)*x < 1)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    (hSector : ∀ {m : ℕ}, m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (typ : Fin 2 → Fin 3) (n : ℕ) :
    let row := emittedNativeSeriesRow g U κ s typ n
    let J := Σ m : Fin 3, Fin m.val → Fin 3
    let total := ∑ u : J, ∑' z, correctionSectorRow U u.2 κ ρ s z
    let ordinary := ∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = min 1 ((x-ordinary)/(1+total)) ∧ Summable row ∧
      (∑' u, row u) ≤ 4*(s^2 / (ρ*Real.sqrt s)^n * (2 : ℝ)^n * t⁻¹^2)*x /
        (1-2*(Ci/Cg)*x) := by
  intro row J total ordinary
  obtain ⟨t,A,ht,ht₁,htEq,hA,hAs,hAx,hInput⟩ :=
    emittedNative_inputReserve_of_sectorMass U κ hρ G.scale_pos hSector hOrd
  have hx : 0 ≤ x := (tsum_nonneg hA).trans hAx
  let X (_r : ℕ) (_owner : Fin 2 → Fin (_r+1)) (degree : Fin (_r+1) → ℕ) :=
    Σ v : EmittedNativeDegreeProfile degree n, EmittedNativeDatumWord v
  let C := s^2 / (ρ*Real.sqrt s)^n * (2 : ℝ)^n * t⁻¹^2
  have hs := G.scale_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have h0 (u) : 0 ≤ row u := by
    unfold row emittedNativeSeriesRow emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    exact mul_nonneg (div_nonneg (sourceAllocationFactor_le_one u.2.1).1 (by positivity)) (by positivity)
  have h := emittedNative_jointMass_le_of_degreeMass X row h0 hC (div_nonneg hCi hCg.le)
    hx hsmall A hA hAs hAx (fun r owner degree =>
      emittedNative_degreeProfile_mass_le_of_inputReserve G hCi hCg hρ hτ ht A hA U hU
        hInput degree typ owner)
  exact ⟨t,ht,ht₁,htEq,h.1,h.2⟩

end TiltedIsing.Impl.RG.Packet3

