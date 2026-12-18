-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedTable
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridOddDegree
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import Mathlib.Tactic

/-! # The native common-lift identity

The native counterpart of `HmsosSampledFiniteVacuumRetainedCommonLiftAt`
(`HmsosCanonicalSampledVacuumScalarCommonLift.lean`): on the native member
(`T.native`, `T.shells`, `T.prescription`, `T.compensated`, seed `T.sourceField`) at
shell `j`, the two-slot quotient row minus the retained native running vacuum order
equals the principal plus long seed winding readouts.

`NativeVacuumRetainedCommonLiftAt` states it exactly; the cutoff is `2 * G.modes`, as in
the canonical statement at `d = card grid`. `nativeVacuumCommonLift_of_measuredTable`
proves it from the seed measured Taylor table on the native member, with no other
premise beyond the matched-trajectory and finiteness data of the two-slot readout.
The table itself is the remaining input (canonically:
`HmsosFiniteSourceCertificate.vacuumMeasuredHistoryTableAt_of_coefficientLift`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Transfer Weak51
open scoped Classical

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The native source seed as a seed family. -/
noncomputable abbrev seed (T : Packet8NativeTrajectoryAt hb hx w d) :
    (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel :=
  fun _ A => T.sourceField A

/-- The retained native running vacuum order `r` at shell `j`: the signed running
vacuum terms of the native seed whose complete degrees are within the cutoff
`2 * G.modes`. -/
@[expose] noncomputable def nativeRetainedVacuumOrder (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) (r : ℕ) : ℂ :=
  ∑' u, if ∃ i, 2 * G.modes < (⟨r, u⟩ : SourceRGRunningVacuumIndex).2.1.degree i + 2 then
    0 else sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
      (T.seed E) j A ⟨r, u⟩

/-- **The native common-lift identity (target).** `quotient` is the source-dependent
vacuum row with its empty-source row subtracted; `principal` and `long` are fixed as
the two native seed winding readouts. -/
@[expose] def NativeVacuumRetainedCommonLiftAt (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ) (ρ cg : ℝ)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (quotient principal long : ℕ → ℂ) : Prop :=
  let Γ := torusFirstStepModePeriodLattice S
  let τ := G.flavorTwist T.native
  let retained := T.nativeRetainedVacuumOrder G j A
  let coef := hmsosSampledShell_seedWindingTaylorCoefficient Γ T.native T.shells T.prescription
    T.compensated T.seed τ j ρ cg
  let read (part : HmsosSampledShellWindingPart) (r : ℕ) :=
    ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) * coef part G.modes (Subtype.val ∘ e) r
  (∀ r, principal r = read .principal r) ∧
    (∀ r, long r = read .long r) ∧
    ∀ r, quotient r - retained r = principal r + long r

/-- The eigenvalues of the hybrid sampled shells are the native shell symbols on the
grid momenta (matched trajectory). -/
theorem hybridSampledShells_eigenvalue_eq (T : Packet8NativeTrajectoryAt hb hx w d)
    (hM : T.IsMatched) {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    (i : Fin G.modes) :
    (physicalT3HybridSampledShells G (movingNativeChart T.outer)
        (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated)).eigenvalue j i =
      T.shells j (G.grid i).1 (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice S)
        (G.flavorTwist T.native) (G.grid i)) := by
  have h := congrFun (congrFun (T.nativeHybridCovariance_eq_shells hM G j) i) i
  simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq] at h
  exact h

theorem flavorTwist_norm {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (D : AdaptedInfraredCutoffData) (v : Fin 2) (z : ℤ × ℤ) : ‖G.flavorTwist D v z‖ = 1 :=
  finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p _
    (fun x => by simp only [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm,
      inv_one]) v z

theorem periodize_balanced {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (D : AdaptedInfraredCutoffData) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (j : ℕ)
    (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ (infraredScale D.shell j)) :
    WitnessGridChartBalanced (G.periodize D hκ hρ j V hV) := by
  unfold CoefficientRgSampledPhysicalGrid.periodize
  exact witnessGridChart_periodizedChart_balanced _ _ _ _ _ _ _ _ _ _ _

/-- **The native common lift from the native measured table.** On a matched native
trajectory, at shell `j`, the centered two-slot quotient row (relative periodized
chart of the source-free input, phased site-word row of `δ_j`) satisfies the native
common-lift identity, given the seed measured Taylor table of the native member. -/
theorem nativeVacuumCommonLift_of_measuredTable (T : Packet8NativeTrajectoryAt hb hx w d)
    (hM : T.IsMatched) {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    {κ ρ cg : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cg)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) :
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField j
    let chart := G.periodize T.native hκ hρ j
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) hV
    let P (A : CoefficientRgFiniteSource E) := physicalT3SourceWordRow G (movingNativeChart T.outer) (δ A)
    let row := hmsosSampledShell_gridVacuumRow (torusFirstStepModePeriodLattice S)
      (G.flavorTwist T.native) G.grid site
      (physicalT3HybridSampledShells G (movingNativeChart T.outer)
        (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated)) j κ ρ
      (infraredScale T.native.shell j) chart
    HmsosSampledSeedVacuumMeasuredHistoryTableAt (torusFirstStepModePeriodLattice S) T.native
        T.shells T.prescription T.compensated T.seed (G.flavorTwist T.native) j G.modes κ ρ cg
        chart P X →
    ∃ principal long, T.NativeVacuumRetainedCommonLiftAt G j ρ cg X
      (fun r => row (P X) r - row (P 0) r) principal long := by
  intro δ chart P row hTable
  have hP0 : P 0 = 0 := by
    have h0 : δ 0 = fun _ _ _ => 0 :=
      sourceRGSourceFieldDifference_zero _ _ _ _ _ (T.sourceField_zero E) j
    simp only [P, h0]
    exact physicalT3SourceWordRow_zero G _
  have hCore := hmsosSampledShell_vacuumOrder_eq_seedWinding_of_measuredHistoryTable
    (torusFirstStepModePeriodLattice S) T.native T.shells T.prescription T.compensated T.seed
    (G.flavorTwist T.native) (flavorTwist_norm G T.native) G.grid site
    (physicalT3HybridSampledShells G (movingNativeChart T.outer)
      (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated)) j
    (T.hybridSampledShells_eigenvalue_eq hM G j) κ ρ cg hρ hc chart
    (periodize_balanced G T.native hκ hρ j _ hV) P X hTable
  refine ⟨_, _, fun _ => rfl, fun _ => rfl, fun r => ?_⟩
  rw [hP0]
  exact hCore r

/-- **The native diagonal readout as retained order plus winding.** At every shell `j`, the
two-slot diagonal readout `T.twoSlotDiag G j` is the sum over orders of the retained native
running vacuum order plus the principal and long native winding readouts, given the native measured
table. -/
theorem twoSlotDiag_eq_retained_add_winding_of_measuredTable
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (hM : T.IsMatched) {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    {E : Finset CoefficientRgEdge}
    (j : ℕ)
    {κ ρ cg : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cg)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
    (X : CoefficientRgFiniteSource E) :
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField j
    let chart := G.periodize T.native hκ hρ j
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) hV
    let P (A : CoefficientRgFiniteSource E) := physicalT3SourceWordRow G (movingNativeChart T.outer) (δ A)
    HmsosSampledSeedVacuumMeasuredHistoryTableAt (torusFirstStepModePeriodLattice S) T.native
        T.shells T.prescription T.compensated T.seed (G.flavorTwist T.native) j G.modes κ ρ cg
        chart P X →
    let coef := hmsosSampledShell_seedWindingTaylorCoefficient
      (torusFirstStepModePeriodLattice S) T.native T.shells T.prescription T.compensated T.seed
      (G.flavorTwist T.native) j ρ cg
    let read (part : HmsosSampledShellWindingPart) (r : ℕ) :=
      ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef part G.modes (Subtype.val ∘ e) r
    T.twoSlotDiag G j X =
      ∑' r, (T.nativeRetainedVacuumOrder G j X r + read .principal r + read .long r) := by
  intro δ chart P hTable coef read
  obtain ⟨p, l, hp, hl, hq⟩ := T.nativeVacuumCommonLift_of_measuredTable hM G j hκ hρ hc hV site X
    hTable
  rw [T.twoSlotDiag_eq_gridRows G j hκ hρ hV site X]
  refine tsum_congr fun r => ?_
  have h := hq r
  rw [hp r, hl r] at h
  dsimp only at h ⊢
  rw [add_assoc, ← h]
  ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

