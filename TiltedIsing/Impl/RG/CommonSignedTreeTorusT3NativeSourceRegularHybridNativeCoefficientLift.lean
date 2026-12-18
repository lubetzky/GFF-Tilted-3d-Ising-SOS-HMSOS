-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedChartLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeCommonLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridPhase
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic

/-! # The native coefficient lift, table and common lift from named reserves

On the native member (`T.native`, `T.shells`, `T.prescription`, `T.compensated`, seed
`T.seed`) at shell `j`:

* `seed_zero`, `seed_extendTo`: the two structural seed facts (from
  `sourceField_zero`, `sourceField_extend`);
* `nativeSourceWordRow_eq_seedSiteWord`: the two-slot site-word row is the seed site word
  (phase identification, `Packet3.GridModes.sourceWordRow_eq_absolutePeriodization`);
* `nativeSeedCoefficientLift_of_reserves`: the native coefficient lift at the two-slot
  chart `G.periodize …` (= the canonical `periodizedChart`, by
  `Packet3.periodize_eq_periodizedChart`) and the two-slot row `physicalT3SourceWordRow`,
  from the reserves `hMarked`, `hSeries`, `hAbs` and the shell data `hRadius`, `hShell`;
* `nativeSeedTable_of_reserves`: the native measured table, adding `hAnalytic`, `hMass`,
  `hMeasured`, `hWind`; `hZero`, `hAbs` and `hWord` are derived (`runningVacuumTerm_zero`,
  `hAbs` from `hMass`, `hWord` from `hMarked`);
* `twoSlotDiag_eq_retained_add_winding_of_reserves`: the diagonal hybrid readout
  `T.twoSlotDiag G j` (every `j`) as retained order plus principal and long winding, from the
  same reserves.

All of these are conditional helpers: the reserves are hypotheses, named exactly.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Transfer Weak51
open scoped Classical NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

theorem seed_zero (T : Packet8NativeTrajectoryAt hb hx w d) (E : Finset CoefficientRgEdge) :
    T.seed E 0 = fun _ _ _ => 0 :=
  T.sourceField_zero E

theorem seed_extendTo (T : Packet8NativeTrajectoryAt hb hx w d)
    {S E : Finset CoefficientRgEdge} (hSE : S ⊆ E) (A : CoefficientRgFiniteSource S) :
    T.seed E (coefficientRgSourceExtendTo S E A) = T.seed S A := by
  have h : coefficientRgSourceExtendTo S E A = coefficientRgSourceExtend hSE A := by
    funext e
    by_cases he : e.1 ∈ S <;>
      simp [coefficientRgSourceExtendTo, coefficientRgSourceExtend, he]
  change T.sourceField (coefficientRgSourceExtendTo S E A) = T.sourceField A
  rw [h]
  exact T.sourceField_extend hSE A

/-- The boundary character of the physical grid, as an `AddChar` of `ℤ × ℤ`. -/
noncomputable abbrev boundaryCharacter {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) :
    AddChar (ℤ × ℤ) ℂ :=
  (torusFirstStepOrientationCharacter G.twist)⁻¹

theorem boundaryCharacter_norm {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (z : ℤ × ℤ) : ‖boundaryCharacter G z‖ = 1 := by
  simp only [boundaryCharacter, AddChar.inv_apply', norm_inv,
    torusFirstStepOrientationCharacter_norm, inv_one]

/-- **Phase identification for the native row.** The two-slot site-word row of the
native field difference is the seed site word at the twist `G.flavorTwist T.native`. -/
theorem nativeSourceWordRow_eq_seedSiteWord (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (q : HmsosSampledShellAbsoluteWord (torusFirstStepModePeriodLattice S) G.modes) :
    physicalT3SourceWordRow G (movingNativeChart T.outer)
        (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A) q =
      hmsosSampledShell_seedSiteWord (torusFirstStepModePeriodLattice S) T.native T.shells
        T.prescription T.compensated T.seed (G.flavorTwist T.native) j A q :=
  (physicalKernelGrid G (movingNativeChart T.outer)).sourceWordRow_eq_absolutePeriodization _ q

/-- **The native coefficient lift from named reserves.** -/
theorem nativeSeedCoefficientLift_of_reserves (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    {κ ρ kShell c₁ cΓ cg : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cg) (hcost : cΓ ≤ cg)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {E : Finset CoefficientRgEdge}
    (hMarked : HmsosSampledSeedMarkedAllocationAt (torusFirstStepModePeriodLattice S) T.native
      T.shells T.prescription T.compensated T.seed j E)
    (hSeries : ∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun A => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.seed E) j A n α x) p 0 R)
    (hRadius : jetWickAdaptedRadius T.native j < Real.pi)
    (hShell : SourceRGShellBounds T.native j kShell c₁ cΓ (T.shells j))
    (hAbs : ∀ (l : ℕ) (e : Fin (l + 1) → E), Summable (fun z : SourceRGRunningVacuumIndex =>
      ‖coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
          (T.seed E) j A z) e‖)) :
    let chart := G.periodize T.native hκ hρ j
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) hV
    let P (A : CoefficientRgFiniteSource E) := physicalT3SourceWordRow G (movingNativeChart T.outer)
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j A)
    HmsosSampledSeedVacuumMeasuredCoefficientLiftAt (torusFirstStepModePeriodLattice S) T.native
      T.shells T.prescription T.compensated T.seed (G.flavorTwist T.native) j G.modes κ ρ cg
      chart P := by
  intro chart P
  have hs : 0 < infraredScale T.native.shell j :=
    div_pos T.native.shell.dStar.property (by positivity)
  have hphase := finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one
    (torusFirstStepModePeriodLattice S) T.native.shell.p (boundaryCharacter G)
    (boundaryCharacter_norm G)
  have hP : P = fun A q => hmsosSampledShell_seedSiteWord (torusFirstStepModePeriodLattice S)
      T.native T.shells T.prescription T.compensated T.seed (G.flavorTwist T.native) j A q :=
    funext fun A => funext fun q => T.nativeSourceWordRow_eq_seedSiteWord G j A q
  rw [hP]
  exact hmsosSampledShell_seedCoefficientLift_of_chart T.native T.shells T.prescription
    T.compensated T.seed T.seed_zero (fun hSE A => T.seed_extendTo hSE A) j G.modes
    (torusFirstStepModePeriodLattice S) (boundaryCharacter G) (boundaryCharacter_norm G)
    κ ρ kShell c₁ cΓ cg hκ hρ hc hcost E hMarked hSeries hs hV
    (fun _ a l z => hphase (a l.succ).1 z) hRadius hShell hAbs

/-- **`hZero` for the native seed.** Every running vacuum term vanishes at zero source:
each index carries a nonempty marked set, and the marked field difference vanishes at zero. -/
theorem runningVacuumTerm_zero (T : Packet8NativeTrajectoryAt hb hx w d)
    (E : Finset CoefficientRgEdge) (j : ℕ) (u : SourceRGRunningVacuumIndex) :
    sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated (T.seed E) j 0 u =
      0 := by
  rcases u with ⟨r, t, M, z⟩
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp M.property).2
  dsimp only [sourceRGRunningVacuumTerm, sourceRGVacuumForestRow, jetKernelOneStepInputProduct]
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp
  · simp [sourceRGRawMaskedInput, hi, sourceRGSourceFieldDifference_zero T.native T.shells
      T.prescription T.compensated (T.seed E) (T.seed_zero E)]

/-- Absolute summability of each fixed Taylor readout of the running vacuum terms, from
the weighted Taylor mass `hMass`. -/
theorem runningVacuumReadout_summable_of_mass
    {E : Finset CoefficientRgEdge} (f : SourceRGRunningVacuumIndex → CoefficientRgFiniteSource E → ℂ)
    (R : ℝ≥0) (hR : 0 < R)
    (hMass : Summable (fun z : SourceRGRunningVacuumIndex × ℕ =>
      (∑ e : Fin z.2 → E, ‖coefficientRgSourceTaylorReadout (f z.1) e‖) * (R : ℝ) ^ z.2))
    (l : ℕ) (e : Fin l → E) :
    Summable (fun z => ‖coefficientRgSourceTaylorReadout (f z) e‖) := by
  have hR' : (0 : ℝ) < (R : ℝ) ^ l := pow_pos (by exact_mod_cast hR) l
  have hSlice : Summable (fun z : SourceRGRunningVacuumIndex =>
      (∑ e : Fin l → E, ‖coefficientRgSourceTaylorReadout (f z) e‖) * (R : ℝ) ^ l) :=
    hMass.comp_injective (i := fun z => (z, l)) (fun a b h => (Prod.mk.inj h).1)
  refine Summable.of_nonneg_of_le (fun z => norm_nonneg _) (fun z => ?_)
    (hSlice.mul_right ((R : ℝ) ^ l)⁻¹)
  rw [mul_inv_cancel_right₀ hR'.ne']
  exact Finset.single_le_sum (f := fun e => ‖coefficientRgSourceTaylorReadout (f z) e‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ e)

/-- **The native measured table from named reserves.** -/
theorem nativeSeedTable_of_reserves (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    {κ ρ kShell c₁ cΓ cg : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cg) (hcost : cΓ ≤ cg)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (R : ℝ≥0) (hR : 0 < R) (hX : ‖X‖ < (R : ℝ))
    (hMarked : HmsosSampledSeedMarkedAllocationAt (torusFirstStepModePeriodLattice S) T.native
      T.shells T.prescription T.compensated T.seed j E)
    (hSeries : ∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun A => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.seed E) j A n α x) p 0 R)
    (hRadius : jetWickAdaptedRadius T.native j < Real.pi)
    (hShell : SourceRGShellBounds T.native j kShell c₁ cΓ (T.shells j))
    (hAnalytic : ∀ u : SourceRGRunningVacuumIndex, AnalyticOnNhd ℂ
      (fun a => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
        (T.seed E) j a u) (Metric.ball 0 (R : ℝ)))
    (hMass : Summable (fun z : SourceRGRunningVacuumIndex × ℕ =>
      (∑ e : Fin z.2 → E, ‖coefficientRgSourceTaylorReadout
        (fun a => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
          (T.seed E) j a z.1) e‖) * (R : ℝ) ^ z.2)) :
    let Γ := torusFirstStepModePeriodLattice S
    let τ := G.flavorTwist T.native
    let chart := G.periodize T.native hκ hρ j
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) hV
    let P (A : CoefficientRgFiniteSource E) := physicalT3SourceWordRow G (movingNativeChart T.outer)
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j A)
    (∀ (r : ℕ) (p : HmsosSampledShellVacuumRetainedIndex G.modes (r + 1)),
      let s := infraredScale T.native.shell j
      let u := finiteVolumeJetBBFUnitPairing Γ τ (T.shells j) s (cg * s)
      let measured (a : ℂ) :=
        hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg chart P (a • X)
      HasSum (hmsosSampledVacuum_diagonalTaylor measured) (measured 1)) →
    (∀ (part : HmsosSampledShellWindingPart) (r : ℕ) (t : SourceRGVacuumColorDatum (r + 1)),
      Summable (fun m : ℕ => ‖∑ e : Fin (m + 1) → E, (∏ i, X (e i)) *
        hmsosSampledShell_seedWindingTaylorColour Γ T.native T.shells T.prescription
          T.compensated T.seed τ j ρ cg part (Subtype.val ∘ e) t‖)) →
    HmsosSampledSeedVacuumMeasuredHistoryTableAt Γ T.native T.shells T.prescription
      T.compensated T.seed τ j G.modes κ ρ cg chart P X := by
  intro Γ τ chart P hMeasured hWind
  have hAbs (l : ℕ) (e : Fin (l + 1) → E) :=
    runningVacuumReadout_summable_of_mass
      (fun z a => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
        (T.seed E) j a z) R hR hMass (l + 1) e
  have hLift := T.nativeSeedCoefficientLift_of_reserves G j hκ hρ hc hcost hV hMarked hSeries
    hRadius hShell hAbs
  have hWord (q : HmsosSampledShellAbsoluteWord Γ G.modes) : AnalyticAt ℂ (fun a => P a q) 0 := by
    have h := hmsosSampledShell_seedSiteWord_analyticAt Γ T.native T.shells T.prescription
      T.compensated T.seed (boundaryCharacter G) (boundaryCharacter_norm G) j hMarked q
    refine h.congr (Filter.Eventually.of_forall fun A => ?_)
    exact (T.nativeSourceWordRow_eq_seedSiteWord G j A q).symm
  exact hmsosSampledShell_seedVacuumTable_of_coefficientLift Γ T.native T.shells T.prescription
    T.compensated T.seed τ j G.modes κ ρ cg chart P X R hR hX hAnalytic (T.runningVacuumTerm_zero E j) hMass hWord
    hMeasured hWind hLift

/-- **The native diagonal hybrid as retained order plus winding, from named reserves.**
At every shell `j`, on a matched native trajectory, the two-slot diagonal readout is the sum
over orders of the retained native running vacuum order plus the principal and long
native winding readouts, given the reserves `hMarked`, `hSeries`, `hRadius`, `hShell`,
`hAnalytic`, `hMass`, `hMeasured`, `hWind` at the source `X`. -/
theorem twoSlotDiag_eq_retained_add_winding_of_reserves
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (hM : T.IsMatched) {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    {E : Finset CoefficientRgEdge}
    (j : ℕ)
    {κ ρ kShell c₁ cΓ cg : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cg) (hcost : cΓ ≤ cg)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
    (X : CoefficientRgFiniteSource E) (R : ℝ≥0) (hR : 0 < R) (hX : ‖X‖ < (R : ℝ))
    (hMarked : HmsosSampledSeedMarkedAllocationAt (torusFirstStepModePeriodLattice S) T.native
      T.shells T.prescription T.compensated T.seed j E)
    (hSeries : ∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun A => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        (T.seed E) j A n α x) p 0 R)
    (hRadius : jetWickAdaptedRadius T.native j < Real.pi)
    (hShell : SourceRGShellBounds T.native j kShell c₁ cΓ (T.shells j))
    (hAnalytic : ∀ u : SourceRGRunningVacuumIndex, AnalyticOnNhd ℂ
      (fun a => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
        (T.seed E) j a u) (Metric.ball 0 (R : ℝ)))
    (hMass : Summable (fun z : SourceRGRunningVacuumIndex × ℕ =>
      (∑ e : Fin z.2 → E, ‖coefficientRgSourceTaylorReadout
        (fun a => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
          (T.seed E) j a z.1) e‖) * (R : ℝ) ^ z.2)) :
    let Γ := torusFirstStepModePeriodLattice S
    let τ := G.flavorTwist T.native
    let chart := G.periodize T.native hκ hρ j
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) hV
    let P (A : CoefficientRgFiniteSource E) := physicalT3SourceWordRow G (movingNativeChart T.outer)
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j A)
    (∀ (r : ℕ) (p : HmsosSampledShellVacuumRetainedIndex G.modes (r + 1)),
      let s := infraredScale T.native.shell j
      let u := finiteVolumeJetBBFUnitPairing Γ τ (T.shells j) s (cg * s)
      let measured (a : ℂ) :=
        hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg chart P (a • X)
      HasSum (hmsosSampledVacuum_diagonalTaylor measured) (measured 1)) →
    (∀ (part : HmsosSampledShellWindingPart) (r : ℕ) (t : SourceRGVacuumColorDatum (r + 1)),
      Summable (fun m : ℕ => ‖∑ e : Fin (m + 1) → E, (∏ i, X (e i)) *
        hmsosSampledShell_seedWindingTaylorColour Γ T.native T.shells T.prescription
          T.compensated T.seed τ j ρ cg part (Subtype.val ∘ e) t‖)) →
    let coef := hmsosSampledShell_seedWindingTaylorCoefficient Γ T.native T.shells
      T.prescription T.compensated T.seed τ j ρ cg
    let read (part : HmsosSampledShellWindingPart) (r : ℕ) :=
      ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef part G.modes (Subtype.val ∘ e) r
    T.twoSlotDiag G j X =
      ∑' r, (T.nativeRetainedVacuumOrder G j X r + read .principal r + read .long r) := by
  intro Γ τ chart P hMeasured hWind coef read
  have hTable := T.nativeSeedTable_of_reserves G j hκ hρ hc hcost hV X R hR hX hMarked hSeries
    hRadius hShell hAnalytic hMass hMeasured hWind
  exact T.twoSlotDiag_eq_retained_add_winding_of_measuredTable hM G j hκ hρ hc hV
    site X hTable

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

