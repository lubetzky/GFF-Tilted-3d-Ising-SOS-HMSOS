-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlot
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybrid
import Mathlib.Tactic

/-! # The hybrid prefix over an arbitrary prepared-input family

The hybrid prefix `physicalT3NativeHybrid` only reads its raw family `W`
through the prepared inputs `physicalT3HybridPrepared G A k (W k X)`. Here
the prefix, the sourced one-shell defect, the propagation statement and the
consumer theorem are stated for an arbitrary prepared-input family `Pin`; the
raw-family versions are the instances `Pin k X = physicalT3HybridPrepared G A
k (W k X)`, by `rfl` (so the generic statements are unchanged). The two-slot
instance is `physicalT3NativeHybridTwoSlot`,
and its diagonal index is read as centered split grid vacuum rows
(`physicalT3NativeHybridTwoSlot_self_eq_gridRows`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The hybrid prefix for regular shell `j` with prepared input `Pin k X`
for torus shell `k` (`1 ≤ k ≤ j`); see `physicalT3NativeHybrid`. -/
@[expose] def physicalT3NativeHybridOf {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j k : ℕ) (X : CoefficientRgFiniteSource E) : ℂ :=
  if k = 0 then
    ∑' r, (physicalT3NativeRegularVacuumOrder G A u (UV X) j r -
      physicalT3NativeRegularVacuumOrder G A u (UV 0) j r)
  else if k ≤ j then
    ∑' r, (physicalT3HybridOrderFrom G A u k (Pin k X) j r -
      physicalT3HybridOrderFrom G A u k (Pin k 0) j r)
  else bulk X

/-- The raw-family hybrid is the instance with the periodized prepared input. -/
theorem physicalT3NativeHybrid_eq_of {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) :
    physicalT3NativeHybrid G A u UV W bulk =
      physicalT3NativeHybridOf G A u UV (fun k X => physicalT3HybridPrepared G A k (W k X))
        bulk :=
  rfl

theorem physicalT3NativeHybridOf_zero {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (X : CoefficientRgFiniteSource E) :
    physicalT3NativeHybridOf G A u UV Pin bulk j 0 X =
      ∑' r, (physicalT3NativeRegularVacuumOrder G A u (UV X) j r -
        physicalT3NativeRegularVacuumOrder G A u (UV 0) j r) := by
  simp [physicalT3NativeHybridOf]

theorem physicalT3NativeHybridOf_bulk {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (X : CoefficientRgFiniteSource E) :
    physicalT3NativeHybridOf G A u UV Pin bulk j (j + 1) X = bulk X := by
  simp [physicalT3NativeHybridOf]

/-- STATEMENT, prepared-family form of `PhysicalT3NativeSourcedShellDefect`. -/
@[expose] def PhysicalT3NativeSourcedShellDefectOf {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (r L c : ℝ) : Prop :=
  let H := physicalT3NativeHybridOf G A u UV Pin bulk j
  let s := infraredScale (physicalNativeShellChart A).shell
  let N : ℝ := (T.scale : ℕ)
  Nonempty (HmsosSampledScalarTaylorRows E r L
    ((2 : ℝ) ^ (-(j : ℝ) / 2) * Real.exp (-c * Real.sqrt (N * s j)))
    (fun X => H j X - H (j + 1) X))

/-- STATEMENT, prepared-family form of `PhysicalT3NativeSourcedPropagation`. -/
@[expose] def PhysicalT3NativeSourcedPropagationOf {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (r L b c : ℝ) : Prop :=
  let H := physicalT3NativeHybridOf G A u UV Pin bulk j
  let s := infraredScale (physicalNativeShellChart A).shell
  let N : ℝ := (T.scale : ℕ)
  ∀ k < j, Nonempty (HmsosSampledScalarTaylorRows E r L
    ((2 : ℝ) ^ (b * ((j - k : ℕ) : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) *
      Real.exp (-c * Real.sqrt (N * s k)))
    (fun X => H k X - H (k + 1) X))

/-- The raw-family statements are the prepared-family statements at the
periodized prepared input. -/
theorem physicalT3NativeSourced_statements_eq_of {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (r L b c : ℝ) :
    let Pin := fun k X => physicalT3HybridPrepared G A k (W k X)
    (PhysicalT3NativeSourcedShellDefect G A u UV W bulk j r L c ↔
        PhysicalT3NativeSourcedShellDefectOf G A u UV Pin bulk j r L c) ∧
      (PhysicalT3NativeSourcedPropagation G A u UV W bulk j r L b c ↔
        PhysicalT3NativeSourcedPropagationOf G A u UV Pin bulk j r L b c) :=
  ⟨Iff.rfl, Iff.rfl⟩

end

/-- The consumer's regular-shell rows from the prepared-family sourced
one-shell defect and propagation statement (same constant as
`physicalT3_regularShellTaylorRows_of_sourcedDefect_of_propagation`). -/
theorem physicalT3_regularShellTaylorRows_of_sourcedDefectOf_of_propagationOf
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) (j : ℕ)
        {E : Finset CoefficientRgEdge} (r L : ℝ) (_hr : 0 ≤ r) (_hL : 0 ≤ L)
        (_hdisc : (E.card : ℝ) * L * r ≤ 1 / 2)
        (UV : CoefficientRgFiniteSource E → Algebra G.modes)
        (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
        (bulk : CoefficientRgFiniteSource E → ℂ),
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        let order X := physicalT3NativeRegularVacuumOrder G A u (UV X) j
        lo ≤ N * s j →
        PhysicalT3NativeSourcedShellDefectOf G A u UV Pin bulk j r L c →
        PhysicalT3NativeSourcedPropagationOf G A u UV Pin bulk j r L b c →
        Nonempty (HmsosSampledScalarTaylorRows E r (max C 1 * L)
          (dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) j)
          (fun X => ∑' k, (order X k - order 0 k) - bulk X)) := by
  obtain ⟨C, hC, h⟩ := physicalT3_regularShellTaylorRows_of_hybridIncrements lo b c c' hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T G u j E r L hr hL hdisc UV Pin bulk s N order hsize hdef hprop
  refine h A T j r L hr hL hdisc _ (physicalT3NativeHybridOf G A u UV Pin bulk j) hsize
    (fun X _ => ?_) (fun k hk => ?_)
  · rw [physicalT3NativeHybridOf_zero, physicalT3NativeHybridOf_bulk]
  · rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact hprop k hk
    · have e : (2 : ℝ) ^ (b * ((k - k : ℕ) : ℝ)) = 1 := by simp
      obtain ⟨R⟩ := hdef
      exact ⟨⟨R.coefficient, fun m e' => (R.bound m e').trans_eq (by rw [e, one_mul]),
        R.expansion⟩⟩

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The two-slot hybrid prefix: torus shell `k`
starts from `B_k(X) = F.bulk k (V k) + F.periodizedSource k (δ k X)` on its
retained modes. -/
@[expose] def physicalT3NativeHybridTwoSlot {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) : ℕ → ℕ → CoefficientRgFiniteSource E → ℂ :=
  physicalT3NativeHybridOf G A u UV
    (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) bulk

/-- The centered two-slot diagonal readout of torus shell `j`, at every `j` (also `j = 0`):
the connected vacuum series of the two-slot input `B_j(X)` on shell `j`, centered at `X = 0`.
For `1 ≤ j` it is the diagonal index of `physicalT3NativeHybridTwoSlot`
(`physicalT3NativeHybridTwoSlot_self_eq_diag`). -/
@[expose] def physicalT3NativeTwoSlotDiag {E : Finset CoefficientRgEdge}
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw) (j : ℕ) (X : CoefficientRgFiniteSource E) : ℂ :=
  ∑' r, (physicalT3PreparedVacuumOrder G A u
      (physicalT3HybridPreparedTwoSlot G A j (V j) (δ j X)) j r -
    physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedTwoSlot G A j (V j) (δ j 0)) j r)

/-- For `1 ≤ j` the diagonal index of the two-slot hybrid is the two-slot diagonal readout. -/
theorem physicalT3NativeHybridTwoSlot_self_eq_diag {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (hj : 1 ≤ j)
    (X : CoefficientRgFiniteSource E) :
    physicalT3NativeHybridTwoSlot G A u UV V δ bulk j j X =
      physicalT3NativeTwoSlotDiag G A u V δ j X := by
  have hj0 : j ≠ 0 := by omega
  simp only [physicalT3NativeHybridTwoSlot, physicalT3NativeHybridOf, hj0, le_refl, ↓reduceIte,
    physicalT3HybridOrderFrom, physicalT3NativeTwoSlotDiag]

/-- The two-slot diagonal readout vanishes at zero source. -/
theorem physicalT3NativeTwoSlotDiag_zero {E : Finset CoefficientRgEdge}
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw) (j : ℕ) :
    physicalT3NativeTwoSlotDiag G A u V δ j 0 = 0 := by
  simp [physicalT3NativeTwoSlotDiag]

private theorem tsum_eq_tsum_succ_of_zero (f : ℕ → ℂ) (hf : f 0 = 0) :
    ∑' r, f r = ∑' r, f (r + 1) := by
  by_cases h : Summable (fun r => f (r + 1))
  · rw [((summable_nat_add_iff 1).mp h).tsum_eq_zero_add, hf, zero_add]
  · have h' : ¬ Summable f := fun hs => h ((summable_nat_add_iff 1).mpr hs)
    rw [tsum_eq_zero_of_not_summable h', tsum_eq_zero_of_not_summable h]

/-- At every shell `j` (also `j = 0`) the two-slot diagonal readout is the centered series
of split grid vacuum rows: the relative periodized chart of `V j` and the phased absolute
site-word rows of `δ j X` and `δ j 0`, on the hybrid Hmsos shells, with the order shift
`r + 1 ↦ r`. -/
theorem physicalT3NativeTwoSlotDiag_eq_gridRows {E : Finset CoefficientRgEdge}
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw) (j : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hV : (V j).FiniteAt κ ρ (infraredScale (physicalNativeShellChart A).shell j))
    (hodd : ∀ X : CoefficientRgFiniteSource E,
      ∀ i (a : Fin (2 * i + 3) → JetLeg) x, δ j X (2 * i + 3) a x = 0)
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
    (X : CoefficientRgFiniteSource E) :
    let D := physicalNativeShellChart A
    let row := hmsosSampledShell_gridVacuumRow (torusFirstStepModePeriodLattice T)
      (G.flavorTwist D) G.grid site (physicalT3HybridSampledShells G A u) j κ ρ
      (infraredScale D.shell j) (G.periodize D hκ hρ j (V j) hV)
    physicalT3NativeTwoSlotDiag G A u V δ j X =
      ∑' r, (row (physicalT3SourceWordRow G A (δ j X)) r -
        row (physicalT3SourceWordRow G A (δ j 0)) r) := by
  intro D row
  unfold physicalT3NativeTwoSlotDiag
  rw [tsum_eq_tsum_succ_of_zero _ (by simp [physicalT3PreparedVacuumOrder,
    firstSourceOrdinaryLogCoefficient])]
  congr 1
  funext r
  exact physicalT3PreparedVacuumOrder_twoSlot_sub_eq_gridVacuumRow_sub G A u j r hκ hρ (V j) hV
    (δ j X) (δ j 0) (hodd X) (hodd 0) site

/-- At its diagonal index `j ≥ 1` the two-slot hybrid is the centered series
of split grid vacuum rows (`physicalT3NativeTwoSlotDiag_eq_gridRows`). -/
theorem physicalT3NativeHybridTwoSlot_self_eq_gridRows {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (hj : 1 ≤ j)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hV : (V j).FiniteAt κ ρ (infraredScale (physicalNativeShellChart A).shell j))
    (hodd : ∀ X : CoefficientRgFiniteSource E,
      ∀ i (a : Fin (2 * i + 3) → JetLeg) x, δ j X (2 * i + 3) a x = 0)
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
    (X : CoefficientRgFiniteSource E) :
    let D := physicalNativeShellChart A
    let row := hmsosSampledShell_gridVacuumRow (torusFirstStepModePeriodLattice T)
      (G.flavorTwist D) G.grid site (physicalT3HybridSampledShells G A u) j κ ρ
      (infraredScale D.shell j) (G.periodize D hκ hρ j (V j) hV)
    physicalT3NativeHybridTwoSlot G A u UV V δ bulk j j X =
      ∑' r, (row (physicalT3SourceWordRow G A (δ j X)) r -
        row (physicalT3SourceWordRow G A (δ j 0)) r) := by
  rw [physicalT3NativeHybridTwoSlot_self_eq_diag G A u UV V δ bulk j hj X]
  exact physicalT3NativeTwoSlotDiag_eq_gridRows G A u V δ j hκ hρ hV hodd site X

end

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The native two-slot hybrid for regular shell
`j`: background slot `sourceRGSourceFreeInput … k` (bulk readout), source
slot the field difference `sourceRGSourceFieldDifference … k X` (phased
periodization), bulk endpoint `T.shellSource j`. -/
@[expose] noncomputable def twoSlotHybrid (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes) (j : ℕ) :
    ℕ → ℕ → CoefficientRgFiniteSource E → ℂ :=
  physicalT3NativeHybridTwoSlot G (movingNativeChart T.outer)
    (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated) UV
    (fun k => sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k)
    (fun k X => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField k X)
    (T.shellSource j)

/-- The native two-slot diagonal readout of torus shell `j` (every `j`, also `j = 0`):
background slot `sourceRGSourceFreeInput … j`, source slot `sourceRGSourceFieldDifference … j X`. -/
@[expose] noncomputable def twoSlotDiag (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (j : ℕ) : CoefficientRgFiniteSource E → ℂ :=
  physicalT3NativeTwoSlotDiag G (movingNativeChart T.outer)
    (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated)
    (fun k => sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k)
    (fun k X => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField k X) j

/-- For `1 ≤ j` the diagonal index of the native two-slot hybrid is `T.twoSlotDiag G j`. -/
theorem twoSlotHybrid_self_eq_twoSlotDiag (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes) (j : ℕ) (hj : 1 ≤ j)
    (X : CoefficientRgFiniteSource E) :
    T.twoSlotHybrid G UV j j j X = T.twoSlotDiag G j X :=
  physicalT3NativeHybridTwoSlot_self_eq_diag _ _ _ _ _ _ _ j hj X

/-- The native two-slot diagonal readout vanishes at zero source. -/
theorem twoSlotDiag_zero (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (j : ℕ) : T.twoSlotDiag G (E := E) j 0 = 0 :=
  physicalT3NativeTwoSlotDiag_zero _ _ _ _ _ j

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

