-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSource
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAbsorbedSymbol
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusStopping
import TiltedIsing.Impl.Transfer.LastModeMovingStoppingOrder
import Mathlib.Tactic

/-! # The native dyadic stop and its ordered physical Fourier frame -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

private theorem nativeFrame_outerCutoff_eq_one
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (j : ℕ) (a : Fin G.modes) :
    let O := P.O i y
    let A := movingNativeChart O
    nativeAdaptedInfraredCutoff A j (physicalT3NativeMomentum G A a) ≠ 0 →
    witnessMovingModeCutoff T G.twist (sourceFastSetup (P.fast i) y)
      (torusFirstStepCharacterModeIndex T (G.grid a).2⁻¹) = 1 := by
  intro O A h
  let F := P.fast i
  let setup := sourceFastSetup F y
  let p := torusFirstStepActualModeMomentum G.twist (G.grid a).2⁻¹
  let q := physicalT3NativeMomentum G A a
  let χ w := physicalDispersionAdaptedCutoff setup
    (physicalTorusChartDifference p (physicalDispersionPointCoordinates setup w))
  have hχ : χ (G.grid a).1 = 1 := by
    have hq : q = physicalTorusChartDifference p (O.shell.p (G.grid a).1) :=
      physicalTorusUVGridMomentum_eq_chartDifference G O a
    have hp : O.shell.p = physicalDispersionPointCoordinates setup := (P.chart i y).2.1
    have hOuter := movingNativeChart_outer_plateau O j q h
    dsimp only [χ]
    rw [← hp, ← hq, ← physicalTorusUVOuterCutoff_eq_of_physicalChart F y O (P.chart i y)]
    exact hOuter
  unfold witnessMovingModeCutoff
  rw [Equiv.symm_apply_apply]
  change χ 0 + χ 1 = 1
  have hdis : χ 0 = 0 ∨ χ 1 = 0 := witnessMovingCutoff_chartDisjoint F y p
  rcases Fin.eq_zero_or_eq_succ (G.grid a).1 with hf | ⟨v, hf⟩
  · rw [hf] at hχ
    rw [hdis.resolve_left (hχ.trans_ne one_ne_zero), hχ, add_zero]
  · have hv : v = 0 := Subsingleton.elim _ _
    subst v
    change (G.grid a).1 = 1 at hf
    rw [hf] at hχ
    rw [hdis.resolve_right (hχ.trans_ne one_ne_zero), hχ, zero_add]

/-- The dyadic native stop after the first two shells gives an actual
moving frame whose last two Fourier slots are the selected physical
indices in flavour order. The cutoff and the ordering come from the
same packet member, and the field scale is the native complex one. -/
theorem physicalT3_nativeFrame_of_startScale
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (H lo : ℝ) (hlo : 0 < lo) (hShape : rgTorusShapeNorm T ≤ H) :
    let A := movingNativeChart (P.O i y)
    ∀ (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    (∀ j, criticalComplexCumulativeNormalization (physicalShellRatio (u j).1) j ≠ 0) →
    Real.sqrt 2 * (‖A.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H)) ≤ lo →
    lo ≤ (T.scale : ℝ) * infraredScale A.shell 2 →
    2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
      dist (rgFourierProjection (A.shell.p 0)) (rgFourierProjection (A.shell.p 1)) →
    ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
      (selected : Fin 2 → Fin G.modes),
      hf ▸ frame.member = y ∧ PhysicalT3TerminalGeometry G A u selected frame.J lo (2 * lo) ∧
      (∀ w, frame.q w = physicalT3NativeMomentum G A (selected w) ∧
        frame.mode w = rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))) ∧
      frame.scale = ((T.scale : ℂ) /
        criticalComplexCumulativeNormalization (physicalShellRatio (u frame.J).1) frame.J) ^ (1 / 2 : ℂ) := by
  intro A u hZ hCap hStart hSep
  let N : ℝ := T.scale
  have hN : 0 < N := Nat.cast_pos.mpr T.scale.pos
  obtain ⟨k, hk, hk'⟩ := referenceTorus_exists_last_dyadic_scale N (infraredScale A.shell 2) lo hlo hStart
  let J := k + 2
  have hRadius : infraredScale A.shell J = infraredScale A.shell 2 / (2 : ℝ)^k := by
    change A.shell.dStar.val / (2 : ℝ)^(k+2) = A.shell.dStar.val / (2 : ℝ)^2 / (2 : ℝ)^k
    rw [pow_add, div_div, mul_comm ((2 : ℝ)^2)]
  have hLo : lo ≤ N * infraredScale A.shell J := by rw [hRadius]; exact hk k le_rfl
  have hHi : N * infraredScale A.shell J ≤ 2 * lo := by rw [hRadius]; exact hk'.le
  have hPlateau : Real.sqrt 2 * (‖A.A.toContinuousLinearMap‖ * ((2 * Real.pi) * (H / N))) ≤
      infraredScale A.shell J := by
    calc
      _ = (Real.sqrt 2 * (‖A.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H))) / N := by ring
      _ ≤ lo / N := div_le_div_of_nonneg_right hCap hN.le
      _ ≤ infraredScale A.shell J := (div_le_iff₀ hN).mpr (by rwa [mul_comm])
  obtain ⟨selected, hNearest, _⟩ := physicalT3_existsUnique_nearest G A
  have hGeo := physicalT3_terminalGeometry_of_coveringRadius hNearest hShape u J
    (by dsimp [J]; omega) lo (2 * lo) hLo hHi hPlateau
  let q w := physicalT3NativeMomentum G A (selected w)
  let mode w := rgFourierProjection (A.shell.p w + q w)
  have hModeNe : mode 0 ≠ mode 1 := hGeo.selectedModes_ne_of_centerSeparation hShape hSep
  let χ := witnessMovingModeCutoff T G.twist (sourceFastSetup (P.fast i) y)
  let index w := torusFirstStepCharacterModeIndex T (G.grid (selected w)).2⁻¹
  have hIndex (w : Fin 2) : χ (index w) = 1 :=
    nativeFrame_outerCutoff_eq_one P i y G J (selected w) (by
      rw [hGeo.2.2.2.2.1 w]; exact one_ne_zero)
  let sel (w : Fin 2) : FirstStepConvolutionSlow χ := ⟨index w, (hIndex w).symm ▸ zero_lt_one⟩
  have hPhysical (w : Fin 2) :
      rgFourierProjection (torusFirstStepActualModeMomentum G.twist
        ((torusFirstStepCharacterModeIndex T).symm (sel w).val)) = mode w := by
    dsimp only [sel, index]
    rw [Equiv.symm_apply_apply]
    have h := (physicalT3_nativeGrid_projection_and_distance G A (selected w)).1
    rw [hNearest.1 w] at h
    exact h.symm
  have hInj : Function.Injective sel := by
    intro a b hab
    have hm : mode a = mode b := (hPhysical a).symm.trans (by rw [hab, hPhysical])
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hModeNe hm).elim | exact (hModeNe hm.symm).elim
  obtain ⟨m, order, hOrder⟩ := exists_lastModeMovingOrder sel hInj
  let t := ((T.scale : ℂ) / criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J) ^ (1 / 2 : ℂ)
  have ht : t ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (by exact_mod_cast T.scale.pos.ne') (hZ J)))
  let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i, y, m, order, J, q, t, ht⟩
  refine ⟨S, rfl, selected, rfl, hGeo, fun w => ⟨rfl, ?_⟩, rfl⟩
  simpa only [S, LastModeMovingCoordinates.mode, LastModeMovingCoordinates.momentum,
    Equiv.symm_apply_apply, hOrder] using hPhysical w

/-- One native stopping window works over the entire supplied packet.
The scale ceiling and the window precede selection of the member. The
torus size threshold uses its common initial scale and center separation,
and precedes the weight, moving parameter and grid enumeration. -/
theorem physicalT3_nativeFrame_uniform_on_member_of_separation
    (support H : ℝ) (hSupport : 0 < support) (hH : 0 < H) :
    ∃ cap > 0, ∃ lo > 0,
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap → ∃ N₀ : ℕ,
    ∀ (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let A := movingNativeChart (P.O i y)
    2 * s.val ≤ dist (rgFourierProjection (A.shell.p 0)) (rgFourierProjection (A.shell.p 1)) →
    ∀ {T : RGTorusShape}, N₀ ≤ T.scale → rgTorusShapeNorm T ≤ H →
    ∀ (G : CoefficientRgSampledPhysicalGrid T)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    (∀ j, criticalComplexCumulativeNormalization (physicalShellRatio (u j).1) j ≠ 0) →
    ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
      (selected : Fin 2 → Fin G.modes),
      hf ▸ frame.member = y ∧ PhysicalT3TerminalGeometry G A u selected frame.J lo (2 * lo) ∧
      (∀ w, frame.q w = physicalT3NativeMomentum G A (selected w) ∧
        frame.mode w = rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))) ∧
      frame.scale = ((T.scale : ℂ) /
        criticalComplexCumulativeNormalization (physicalShellRatio (u frame.J).1) frame.J) ^ (1 / 2 : ℂ) := by
  obtain ⟨_, U, cap, _, _, _, _, _, hU, hCap, _, _, _, _, hJets⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hSupport
  let lo := Real.sqrt 2 * (U * ((2 * Real.pi) * H))
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  refine ⟨cap, hCap, lo, hlo, ?_⟩
  intro W s b P hs
  obtain ⟨N₀, hSize⟩ := exists_nat_gt (max (lo / (s.val / 8)) (4 * Real.pi * H / (2 * s.val)))
  refine ⟨N₀, ?_⟩
  intro i y A hSep T hN hShape G u hZ
  have hN' : (N₀ : ℝ) ≤ T.scale := by exact_mod_cast hN
  have hNpos : 0 < (T.scale : ℝ) := Nat.cast_pos.mpr T.scale.pos
  obtain ⟨_, hForward, _, _⟩ := hJets i.val (P.fast i) rfl (P.support_eq i).le hs y
    (P.O i y) (P.chart i y)
  have hRad : infraredScale A.shell 2 = s.val / 8 := by
    have e : (P.O i y).shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
    change ((P.O i y).shell.dStar.val / 2) / (2 : ℝ)^2 = _
    rw [e]
    ring
  have hStart : lo ≤ (T.scale : ℝ) * infraredScale A.shell 2 := by
    have hSizeLo : lo / (s.val / 8) ≤ (T.scale : ℝ) := (le_max_left _ _).trans (hSize.le.trans hN')
    rw [hRad]
    exact (div_le_iff₀ (by positivity [s.property] : 0 < s.val / 8)).mp hSizeLo
  have hMesh : 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) < 2 * s.val := by
    have hSizeSep : 4 * Real.pi * H / (2 * s.val) < (T.scale : ℝ) :=
      (le_max_right _ _).trans_lt (hSize.trans_le hN')
    have h := (div_lt_iff₀ (by positivity [s.property] : 0 < 2 * s.val)).mp hSizeSep
    rw [show 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) = 4 * Real.pi * H / (T.scale : ℝ) by ring]
    exact (div_lt_iff₀ hNpos).mpr (by simpa only [mul_comm] using h)
  have hCover : Real.sqrt 2 * (‖A.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H)) ≤ lo :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hForward (by positivity)) (Real.sqrt_nonneg _)
  exact physicalT3_nativeFrame_of_startScale P i y G H lo hlo hShape u hZ hCover hStart (hMesh.trans_le hSep)

end

end TiltedIsing.Impl.RG.Packet3
