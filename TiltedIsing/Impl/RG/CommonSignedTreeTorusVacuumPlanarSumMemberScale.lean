-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedBudgets
import Mathlib.Tactic

/-! # Pre-temperature numerical caps for a supplied planar-vacuum member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The scale and parameter tests at a supplied member. The native
smallness test is on a compensated absolute norm up to `δ`. The two
spatial inverses use the combined correction and native line bound. -/
structure VacuumPlanarMemberScaleCaps
    (ε : ConditionalRGDegreeParameter) (s b ρ δ Ci Cg Ci' Cg' Cp' : ℝ) : Prop where
  parameter : b ≤ 1
  scale : s ≤ 1
  degree : ρ * Real.sqrt s ≤ ε.val⁻¹
  compensator : (6 * ρ^2 + ρ^4) * s ≤ δ / 2
  inverseRows : 4 * (16 * Ci + Ci') * s ≤ 1 / 2
  activities : VacuumPlanarSelectedNumericalBudgets s (16 / ε.val) ρ δ Ci Cg Ci' Cg' Cp'

/-- The product norm of a chart parameter is bounded by the Euclidean chart norm. -/
theorem vacuumPlanar_memberParameter_norm_le (y : PhysicalChartParameter) :
    ‖y‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  simp only [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.sqrt_sq (norm_nonneg y.1)).symm.le.trans
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖]))
  · exact (Real.sqrt_sq (norm_nonneg y.2.1)).symm.le.trans
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.2‖]))
  · exact (Real.sqrt_sq (norm_nonneg y.2.2)).symm.le.trans
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖]))

/-- After the common support and the prescribed degree parameter have
been fixed, select one scale cap for the compensated activities and both
inverses. Any smaller positive scale and any parameter at most one satisfy
the numerical tests. The same cap supplies the correction and native
shell controls on every compatible chart. -/
theorem vacuumPlanar_memberScaleCaps_of_supportBound
    (ε : ConditionalRGDegreeParameter) (support : ℝ) (hSupport : 0 < support)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ sCap κ ρ δ Ci Cg Cp Ci' Cg' Cp' : ℝ,
      0 < sCap ∧ sCap ≤ cap ∧ 0 < κ ∧ 0 < ρ ∧ 0 < δ ∧
      0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧ 0 < Ci' ∧ 0 < Cg' ∧ 0 < Cp' ∧
      (∀ s b : ℝ, 0 < s → s ≤ sCap → b ≤ 1 →
        VacuumPlanarMemberScaleCaps ε s b ρ δ Ci Cg Ci' Cg' Cp') ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ support → F.s₀.val ≤ sCap →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O → VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp' := by
  obtain ⟨capG, κ, Ci, Cg, Cp, Ci', Cg', Cp', hcapG, hκ, hCi, hCg, hCp, hCi', hCg', hCp',
    hShell⟩ := vacuumPlanar_selectedShells_of_supportBound support hSupport
  obtain ⟨ρ, δ, sCap, hρ, hδ, hsCap, hs, hρg, ⟨ha, haτ⟩, hnum⟩ :=
    vacuumPlanar_selectedNumericalReserves ε (Cpoint' := Cp') (Cinv := 16*Ci+Ci')
      hCi hCg hCi' hCg' (by positivity) (lt_min hcap hcapG)
  refine ⟨sCap, κ, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hsCap, hs.trans (min_le_left _ _),
    hκ, hρ, hδ, hCi, hCg, hCp, hCi', hCg', hCp', ?_, ?_⟩
  · intro s b hpos hsize hb
    obtain ⟨hs₁, hdegree, hr, hinv, hcomp, hsmall⟩ := hnum s hpos hsize
    exact ⟨hb, hs₁, hdegree, hcomp, hinv, hρg, ha, haτ, hr, hsmall⟩
  · intro w F hw hsup hsize z O hO
    exact hShell w F hw hsup (hsize.trans (hs.trans (min_le_right _ _))) z O hO

end TiltedIsing.Impl.RG.Packet3

