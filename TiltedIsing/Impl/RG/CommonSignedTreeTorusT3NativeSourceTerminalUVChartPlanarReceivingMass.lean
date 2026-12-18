-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSmoothColour
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSlottedWord

/-! # Weighted planar receiving prices from the actual sampled multipliers -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- One bare lifted emitter costs the two sampled multiplier masses
times its one-site normalization. The signed site coefficient is
formed before taking its norm. -/
theorem physicalFieldBarePlanarSmoothWave_weightedMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) (p : HexVertex) (a : ℝ) :
    let z : Q[T] := torusFirstStepModeCoordinates p.1
    let g (w : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p w)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) w q)
    (∑ l : Fin 4, firstStepTorusWeightedNorm Γ[T] a (fun x =>
      physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O p) l (x+z))) =
      ‖physicalFieldBarePlanarSiteUnit G p‖ *
        ∑ w : Fin 2, firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist (g w)) := by
  intro z g
  let A := movingNativeChart O
  let μ (i : Fin G.modes) := (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G A i) : ℂ) *
    (physicalTorusUVJetFactor G S O 0 i)⁻¹
  let L := physicalT3UVSlotLabels (if p.2 then 0 else 1)
  let R w := physicalTorusFieldDiagonalScaling μ
    (physicalT3SiteGenerator G A ((L w, JetMultiIndex.zero), z))
  let c := physicalFieldBarePlanarSiteUnit G p
  have hL (w : Fin 2) : L w = if p.2 then jetWhiteLabel w else jetBlackLabel w := by
    cases hp : p.2 <;> simp [L, hp, physicalT3UVSlotLabels]
  have hF (w : Fin 2) : infraredLabelFlavor (L w) = w := by
    rw [hL]
    cases p.2 <;> fin_cases w <;> rfl
  have hWave : physicalFieldBarePlanarSmoothWave G S O p = c • ∑ w, R w := by
    simpa only [R, hL] using physicalFieldBarePlanarSmoothWave_eq_receiving G S O p
  have hr (l : Fin 4) (x : Q[T]) :
      physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O p) l (x+z) =
        ∑ w, c * physicalT3AssignedSiteReadout G (R w) l (x+z) := by
    rw [hWave, Finset.smul_sum, physicalT3AssignedSiteReadout_sum_smul]
  rw [sum_extended_word L _ (fun l hl => by
    have hz (x : Q[T]) : physicalT3AssignedSiteReadout G
        (physicalFieldBarePlanarSmoothWave G S O p) l (x+z) = 0 := by
      rw [hr]
      apply Finset.sum_eq_zero
      intro w _
      have hne : l ≠ L w := fun h => hl ⟨w, h.symm⟩
      simp only [R, physicalT3_uvSmoothSiteReadout_eq_fourier, ite_eq_right hne, mul_zero]
    simp only [firstStepTorusWeightedNorm, hz, norm_zero, mul_zero, Finset.sum_const_zero])]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hrow (x : Q[T]) :
      physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O p) (L w) (x+z) =
        c * physicalT3AssignedSiteReadout G (R w) (L w) (x+z) := by
    rw [hr, Finset.sum_eq_single w]
    · intro v _ hv
      have hne : L w ≠ L v := fun h => hv (L.injective h).symm
      simp only [R, physicalT3_uvSmoothSiteReadout_eq_fourier, ite_eq_right hne, mul_zero]
    · simp
  have hm := physicalT3_uvSmoothSiteReadout_weightedMass_eq_periodicRow G S O hO (L w) z a
  change firstStepTorusWeightedNorm Γ[T] a
      (fun x => physicalT3AssignedSiteReadout G (R w) (L w) (x+z)) =
    firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist (g (infraredLabelFlavor (L w)))) at hm
  rw [hF] at hm
  rw [← hm]
  simp only [firstStepTorusWeightedNorm, hrow, norm_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end TiltedIsing.Impl.RG.Packet3
