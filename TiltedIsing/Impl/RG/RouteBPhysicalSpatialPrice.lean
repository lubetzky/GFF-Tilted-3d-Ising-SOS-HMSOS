-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget
public import TiltedIsing.Impl.RG.RouteBPhysicalPackedDisc
public import TiltedIsing.Impl.RG.RouteBPhysicalLeafRead
public import TiltedIsing.Impl.RG.RouteBSourceScale
import TiltedIsing.Impl.RG.RouteBScaledItem5Read
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths

/-! # Spatial weight restriction for the physical Item 5 proof -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun TiltedIsing.Impl.Height
open scoped NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

private theorem causalCaps_with_smaller_spatialWeight
    {T : Packet8NativeTrajectoryAt hb hx w d} {C : JetFlowConstants}
    {B M K cPlanar Cp κ : ℝ} (hκ : 0 < κ) (hκC : κ ≤ C.κ)
    (h : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp) :
    Packet8SelectedCausalFlowCaps T { C with κ := κ, κ_pos := hκ } B M K cPlanar Cp := by
  obtain ⟨hO, hs, hRatio, hShell, hPlane, hPoint, hOrd⟩ := h
  have shrink {j : ℕ} {k k' γ : ℝ} (hk' : 0 ≤ k') (hkk' : k' ≤ k)
      (H : SourceRGShellBounds T.native j k C.c₁ γ (T.shells j)) :
      SourceRGShellBounds T.native j k' C.c₁ γ (T.shells j) := by
    obtain ⟨⟨hSupp, ⟨G⟩⟩, hSmooth⟩ := H
    exact ⟨⟨hSupp, coefficientRgReferenceTreeControl_of_smallerWeight G hk' hkk'⟩, hSmooth⟩
  refine ⟨hO, hs, hRatio, ?_, fun j => shrink hκ.le hκC (hPlane j), ?_, ?_⟩
  · intro j
    obtain ⟨hK, hWide, hBase⟩ := hShell j
    exact ⟨hK, shrink (by positivity) (mul_le_mul_of_nonneg_left hκC (Real.sqrt_nonneg 2)) hWide,
      shrink hκ.le hκC hBase⟩
  · intro j l m z
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hPoint j l m z)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκC (Real.sqrt_nonneg _))
  · intro j
    have hs' : 0 < infraredScale T.native.shell j := by
      unfold infraredScale
      exact div_pos T.native.shell.dStar.property (by positivity)
    exact ⟨(item4_normAt_le_of_weights _ hκC (zero_le_one.trans C.rho_ge_one) le_rfl hs').trans
      (hOrd j).1, (item4_normAt_le_of_weights _ hκC (zero_le_one.trans C.rho_ge_one) le_rfl hs').trans
      (hOrd j).2⟩

private theorem runningDisc_with_smaller_spatialWeight
    {T : Packet8NativeTrajectoryAt hb hx w d} {κ κ' ρ R B : ℝ}
    {r : Finset CoefficientRgEdge → ℝ≥0} (hκ : κ' ≤ κ) (hρ : 0 < ρ)
    (h : P8RunningDisc T κ ρ R B r) : P8RunningDisc T κ' ρ R B r := by
  obtain ⟨hR, hB, hMarked, hr, hRows⟩ := h
  refine ⟨hR, hB, hMarked, hr, fun j => ⟨(hRows j).1, ?_⟩⟩
  intro m hm e
  have hs : 0 < infraredScale T.native.shell j := by
    unfold infraredScale
    exact div_pos T.native.shell.dStar.property (by positivity)
  have hn (z : SourceRGFixedMarkWord) : 0 ≤ T.runningSourceWordRow j κ' ρ e z := by
    unfold Packet8NativeTrajectoryAt.runningSourceWordRow sourceRGFixedMarkWordWeight
      sourceRGFixedMarkOutgoingWeight
    positivity
  have hw (z : SourceRGFixedMarkWord) :
      T.runningSourceWordRow j κ' ρ e z ≤ T.runningSourceWordRow j κ ρ e z := by
    unfold Packet8NativeTrajectoryAt.runningSourceWordRow sourceRGFixedMarkWordWeight
      sourceRGFixedMarkOutgoingWeight
    gcongr
  obtain ⟨hSum, hBound⟩ := (hRows j).2 hm e
  have hSum' := hSum.of_nonneg_of_le hn hw
  exact ⟨hSum', (mul_le_mul_of_nonneg_right (hSum'.tsum_le_tsum hw hSum)
    (pow_nonneg hR.le _)).trans hBound⟩

/-- The spatial cap in the colour induction can be met by decreasing
its spatial weight. Shrinking the coupling disc also pays the remaining arity allowance. -/
theorem p8YPhysical_item5Read_of_selectedDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp u : ℝ}
    (hCp : 0 < Cp) (hu : 0 ≤ u) (hCold : M * d ≤ u) (hSmall : C.c₁ / C.cΓ * u ≤ 1 / 4)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    (hAnalytic : ∀ j E, AnalyticAt ℂ (T.shellSource (E := E) j) 0) :
    ∀ j i t p v, HasSum (fun z : ℤ × ℤ =>
      heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) v →
      p180Item5Read 1 (packet8NativeRunYPhysical T) j i t p v := by
  obtain ⟨cap, hcap, hRead⟩ := p8YPhysical_item5Read_of_causalCaps_and_commonDisc T
  let κ := min C.κ cap
  have hκ : 0 < κ := lt_min C.κ_pos hcap
  have hκC : κ ≤ C.κ := min_le_left _ _
  let C' := { C with κ := κ, κ_pos := hκ }
  let Bdisc := C.cΓ / (8 * Cp * T.native.shell.dStar.val)
  have hs : 0 < T.native.shell.dStar.val := T.native.shell.dStar.property
  have hBdisc : 0 < Bdisc := div_pos C.cΓ_pos (by positivity)
  obtain ⟨R, r, hRun, hPack, hWick⟩ := packet8RouteB_packedRunningDisc_at_allowance hDisc hBdisc
  have hAllowance : 2 * (Cp / C.cΓ) * (T.native.shell.dStar.val * Bdisc) ≤ 1 / 4 := by
    dsimp only [Bdisc]
    apply le_of_eq
    field_simp [C.cΓ_pos.ne', hCp.ne', hs.ne']
    <;> ring
  exact hRead hT hCorr hσ C' (min_le_right _ _) hCp hu hCold hSmall
    (causalCaps_with_smaller_spatialWeight hκ hκC hFlow)
    (runningDisc_with_smaller_spatialWeight hκC (zero_lt_one.trans_le C.rho_ge_one) hRun)
    hPack hWick hAnalytic hAllowance

/-- The selected physical readout at the shared source scale supplies the
remaining H₄ clause once the fixed Item 5 admissibility prices are met. -/
theorem packet8RouteBNativeRowsAt_of_causalCaps_and_selectedDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp u : ℝ}
    (hCp : 0 < Cp) (hu : 0 ≤ u) (hCold : M * d ≤ u) (hSmall : C.c₁ / C.cΓ * u ≤ 1 / 4)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    (hAnalytic : ∀ j E, AnalyticAt ℂ (T.shellSource (E := E) j) 0)
    (hPoint : T.ShellPointwise)
    {ell band c₁ cΓ ρ Cend Cz Cs k b δ : ℝ} (hell : 0 < ell)
    (hAdm : ∀ j, ((packet8NativeRunYPhysical T).routeBScale ell).Admissible
      k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) :
    Packet8RouteBNativeRowsAt T ((packet8NativeRunYPhysical T).routeBScale ell)
      (((ell : ℂ) ^ 2)⁻¹) band c₁ cΓ ρ Cend Cz Cs k b δ := by
  refine ⟨hPoint, hAdm, ?_⟩
  intro j i t p _ v hSum
  exact p180Item5Read_routeBScale_of_read (packet8NativeRunYPhysical T) hell
    (p8YPhysical_item5Read_of_selectedDisc T hT hCorr hσ C hCp hu hCold hSmall
      hFlow hDisc hAnalytic j i t p v hSum)

end TiltedIsing.Impl.RG.Weak51
