-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVGridMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVActiveReceiving
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVReceivingMultiplier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry

/-! # Smooth shell-zero receiving waves on the physical quotient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- A zero-jet receiving wave on one flavour and colour has a single
assigned label. A diagonal acts on its signed inverse Fourier row. -/
theorem physicalT3_uvSmoothSiteReadout_eq_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (μ : Fin G.modes → ℂ)
    (l a : Fin 4) (z x : Q[T]) :
    physicalT3AssignedSiteReadout G (physicalTorusFieldDiagonalScaling μ
      (physicalT3SiteGenerator G A ((l, JetMultiIndex.zero), z))) a x =
      if a = l then (Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ : AddChar Q[T] ℂ,
        μ (G.grid.symm (infraredLabelFlavor l, χ)) * finiteVolumeBBFCharge l χ (z-x) else 0 := by
  let v (χ : AddChar Q[T] ℂ) := finiteVolumeBBFGridField Γ[T] G.grid l χ
  let b (χ : AddChar Q[T] ℂ) :=
    finiteVolumeBBFCharge l χ z * μ (G.grid.symm (infraredLabelFlavor l, χ))
  have hdiag (χ : AddChar Q[T] ℂ) :
      physicalTorusFieldDiagonalScaling μ (v χ) =
        μ (G.grid.symm (infraredLabelFlavor l, χ)) • v χ := by
    by_cases hl : l.val % 2 = 0 <;>
      simp [v, finiteVolumeBBFGridField, hl, physicalTorusFieldDiagonalScaling_black,
        physicalTorusFieldDiagonalScaling_white, smul_smul, mul_comm]
  have hsite : physicalT3SiteGenerator G A ((l, JetMultiIndex.zero), z) =
      ∑ χ : AddChar Q[T] ℂ, finiteVolumeBBFCharge l χ z • v χ := by
    simp [physicalT3SiteGenerator, finiteVolumeBBFSiteField, jetLegMultiplier_zero, v]
  rw [hsite]
  simp only [map_sum, map_smul, hdiag, smul_smul]
  change physicalT3AssignedSiteReadout G (∑ χ, b χ • v χ) a x = _
  rw [physicalT3AssignedSiteReadout_sum_smul]
  simp only [v, uvReadout_gridField]
  split_ifs with ha
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [b, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  · simp

/-- On a physical grid the smooth shell-zero diagonal has the same
weighted site mass as the sampled planar row. Charge reverses the
displacement convention of one colour. -/
theorem physicalT3_uvSmoothSiteReadout_weightedMass_eq_periodicRow
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) (l : Fin 4) (z : Q[T]) (a : ℝ) :
    let P := sourceFastSetup S.family S.member
    let A := movingNativeChart O
    let μ (i : Fin G.modes) :=
      (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G A i) : ℂ) *
        (physicalTorusUVJetFactor G S O 0 i)⁻¹
    let w := infraredLabelFlavor l
    let g (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p w)
      (adaptedInfraredCutoff O 0 q : ℂ) / (1 + physicalT3NativeUVJetCorrection O P w q)
    firstStepTorusWeightedNorm Γ[T] a (fun x => physicalT3AssignedSiteReadout G
      (physicalTorusFieldDiagonalScaling μ
        (physicalT3SiteGenerator G A ((l, JetMultiIndex.zero), z))) l (x+z)) =
      firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist g) := by
  intro P A μ w g
  let row := torusFirstStepMovingPeriodicRow T G.twist g
  have hcard := Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv
  have hμ (χ : AddChar Q[T] ℂ) :
      μ (G.grid.symm (w, χ)) = g (torusFirstStepActualModeMomentum G.twist χ⁻¹) := by
    let i := G.grid.symm (w, χ)
    have hm := physicalT3_terminalUVSmoothMultiplier_eq_grid_of_chart G S O hO.2.1
      (physicalTorusUVOuterCutoff_eq_of_physicalChart S.family S.member O hO) i
    have hq := physicalTorusUVGridMomentum_eq_chartDifference G (physicalNativeShellChart A) i
    change physicalT3NativeMomentum G A i = _ at hq
    change μ i = _
    rw [show μ i = _ from hm]
    rw [hq]
    simp [i, g, P, A, movingNativeChart, physicalNativeShellChart]
  have hrow (x : Q[T]) : physicalT3AssignedSiteReadout G
      (physicalTorusFieldDiagonalScaling μ
        (physicalT3SiteGenerator G A ((l, JetMultiIndex.zero), z))) l (x+z) =
      row (if l.val % 2 = 0 then -x else x) := by
    rw [physicalT3_uvSmoothSiteReadout_eq_fourier]
    simp only [ite_true, show z - (x + z) = -x by abel]
    unfold row torusFirstStepMovingPeriodicRow
    rw [hcard]
    congr 1
    rw [← Equiv.sum_comp (Equiv.inv (AddChar Q[T] ℂ))]
    apply Finset.sum_congr rfl
    intro χ _
    have hh := hμ χ⁻¹
    change μ (G.grid.symm (infraredLabelFlavor l, χ⁻¹)) = _ at hh
    by_cases hl : l.val % 2 = 0 <;>
      simp [hh, finiteVolumeBBFCharge, hl, AddChar.inv_apply, AddChar.map_neg_eq_inv]
  unfold firstStepTorusWeightedNorm
  simp only [hrow]
  by_cases hl : l.val % 2 = 0
  · simp only [hl, ite_true]
    calc
      _ = ∑ x : Q[T], Real.exp (a * Real.sqrt (infraredTorusDistance Γ[T] (-x))) *
          ‖row (-x)‖ := by simp only [torusFirstTrees_quotientDistance_neg]
      _ = _ := Equiv.sum_comp (Equiv.neg Q[T])
        (fun x => Real.exp (a * Real.sqrt (infraredTorusDistance Γ[T] x)) * ‖row x‖)
  · simp [hl, row]

end TiltedIsing.Impl.RG.Packet3
