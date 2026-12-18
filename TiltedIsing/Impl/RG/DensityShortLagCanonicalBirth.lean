-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthFromOrdinary
public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalOrdinaryTrack
import Mathlib.Tactic

/-! # Birth limits at the sampled bulk's ordinary seed -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The ordinary comparison and the moving birth limit use the sampled
bulk's named UV seed. The caller can reserve the spatial and degree prices
for a subsequent conserving symbol comparison. -/
theorem shortLag_selectedCanonicalBirth_of_rate_and_ratios
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (G cap : ℝ) (hCap : 0 < cap) :
    ∃ δ κ ρ B : ℝ, 0 < δ ∧ 0 < κ ∧ κ ≤ cap ∧ 1 ≤ ρ ∧ 20 * Real.sqrt G ≤ ρ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let S := selectedOrdinaryUVSeedWords P i g
        (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
        ∃ U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B U S j) ∧
          (∀ j l, let base := nativePositionOrdinaryTrackSeedLabels
            PlaneFlavourNeutral D ((nativePositionTrackLabels base j).2.colors 0 l) ∨
              nativePositionPlaneTrack base D g 1 0 S j 0 l = 0) ∧
          ∀ (w : ℤˣ) t n,
            let L := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
            let V := nativePositionPlaneBirthTrack D g w t S n
            let R := ((2 : ℝ)^(t+n))⁻¹
            let c := nativePositionPlaneMarkedTaylorContact L D g (t+n) V
              (nativePositionLocalPairColors (decide (w = 1)))
            (∀ m l q, (L.directions m l q).length ≤ 2) ∧
            (∀ m, nativeJetPlaneFamilyMass (L.degree m) κ ρ R R (L.directions m) (V m) < ⊤) ∧
            Tendsto (fun L : ℝ => nativeBirthColumn D g w L (t+n) t) atTop
              (𝓝 (c / nativeSourceUnitAtomAmplitude D g (t+n+1) -
                if n = 0 then nativeCarry D t g else 0)) := by
  obtain ⟨θ, Γ, capB, δB, hθ, hCapB, hδB, hBirth⟩ := shortLag_nativeBirthColumn_tendsto_of_ordinaryTrack P
  obtain ⟨δO, κ, ρ, B, hδO, hκ, hκCap, hρ, hΓρ, hB, hOrdinary⟩ :=
    routeB_selectedCanonicalOrdinaryTrack_of_rate_and_ratios P hRate (max G Γ) (min cap capB)
      (lt_min hCap hCapB)
  let δ := min δB (min δO ((1/(8*θ))/B))
  have hWide {a : ℝ} (ha : a ≤ max G Γ) : 20 * Real.sqrt a ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) (by norm_num)).trans hΓρ
  refine ⟨δ, κ, ρ, B, lt_min hδB (lt_min hδO (by positivity)), hκ,
    hκCap.trans (min_le_left ..), hρ, hWide (le_max_left ..), hB, ?_⟩
  intro i g hg D S hRatio
  obtain ⟨hgB, hgO, hgSmall⟩ := lt_min_iff.mp hg |>.imp_right lt_min_iff.mp
  obtain ⟨U, hOrd, hNeutral⟩ := hOrdinary i g hgO hRatio
  have hActivity : B * ‖g‖ < 1/(8*θ) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp hgSmall
  refine ⟨U, hOrd, hNeutral, ?_⟩
  exact hBirth i g κ ρ B hgB hκ (hκCap.trans (min_le_right ..))
    (hWide (le_max_right ..)) hB hActivity U S hOrd

end TiltedIsing.Impl.Reference.Packet7R1
