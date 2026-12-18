-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagOrdinarySymbolFromTrack
public import TiltedIsing.Impl.Reference.PlaneBirthTrack
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance

/-! # Explicit scale ceilings for the short-lag ordinary UV symbol -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3
open TiltedIsing.Impl.Reference Packet7R1

/-- The ordinary UV symbol needs the B1 read and exact momentum support.
Both ceilings are fixed using the support before choosing the member. -/
@[expose] noncomputable def packet8ShortLagOrdinaryUVScaleCap (support : P188.Pos) : P188.Pos :=
  let hB1 := packet7W4_B1_small support.val 1 support.property one_pos
  let hExact := selectedOrdinaryUVSeed_exactMomentumSupport support.val 1 support.property one_pos
  ⟨min hB1.choose hExact.choose, lt_min hB1.choose_spec.1 hExact.choose_spec.1⟩

/-- The two scale hypotheses of the ordinary symbol producer on one member. -/
theorem packet8ShortLagOrdinaryUVScaleCap_spec {support : P188.Pos} {s : ℝ}
    (hs : s ≤ (packet8ShortLagOrdinaryUVScaleCap support).val) :
    s ≤ (packet7W4_B1_small support.val 1 support.property one_pos).choose ∧
      s ≤ (selectedOrdinaryUVSeed_exactMomentumSupport support.val 1 support.property one_pos).choose :=
  ⟨hs.trans (min_le_left ..), hs.trans (min_le_right ..)⟩

end TiltedIsing.Impl.RG.Weak51

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped ENNReal

/-- The ordinary symbol and mass at physical depth are the ordinary
inputs of the receiving track at the corresponding lag. Both use the
original seed words. -/
theorem shortLag_birthOrdinaryInputs_of_ordinaryTrack
    (D : TiltedIsing.Impl.RG.AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (κ ρ B : ℝ)
    (U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (S : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (O : ℕ → TiltedIsing.Impl.RG.JetKernel D.shell.p)
    (hOrd : ∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B U S j)
    (hSymbol : ∀ j, let L := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2
      PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0)
        (nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 S j 0) j
        (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) (O j))
    (t n : ℕ) :
    let L := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
    let V := nativePositionPlaneBirthTrack D g w t S
    let R := ((2 : ℝ)^(t+n))⁻¹
    PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (V n 0) (t+n)
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) (O (t+n)) ∧
    nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (V n 0) ≤
      ENNReal.ofReal (B * ‖g‖) := by
  dsimp only
  rw [nativePositionPlaneBirthTrack_ordinary]
  exact ⟨hSymbol (t+n), (hOrd (t+n)).2.1⟩

end TiltedIsing.Impl.Reference.Packet7R1
