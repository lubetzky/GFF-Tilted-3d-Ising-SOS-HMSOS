-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedEstimateR
import Mathlib.Tactic

/-! # Sourced finite-size estimate with bounded terminal degrees

Restrict the incoming terminal rows to active
modes in the cutoff support at the stop (J). The bound (b') is fixed before
the uniform constants. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- (S) gives the scalar rows at each marked start on
the disc (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). (T) gives the incoming
terminal row estimate (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). Each retained word
has degree (2(k+1) ≤ 2(m+2) ≤ 2(b'+2)), and the active modes are in the
cutoff support. (N) is the nondegeneracy on the same disc. -/
@[expose] def PhysicalT3NativeSourcedMarkedEstimateD2 {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J b' : ℕ) (r L b c C : ℝ) : Prop :=
  let s := infraredScale (physicalNativeShellChart A).shell
  let N : ℝ := (T.scale : ℕ)
  (∀ j < J, ∀ o ≤ j, (o = 0 → j = 0) →
    Nonempty (HmsosSampledScalarTaylorRows E r L
      ((2 : ℝ) ^ (b * ((j - o.pred : ℕ) : ℝ)) * (2 : ℝ) ^ (-(o.pred : ℝ) / 2) *
        Real.exp (-c * Real.sqrt (N * s o.pred)))
      (physicalT3MarkedDifference G A u UV Pin o j))) ∧
  (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let U (Y : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y)
    let fin := U (physicalT3RegularMoment G A u (UV X) J) -
      U (physicalT3RegularMoment G A u (UV 0) J)
    ∀ {m : ℕ} (I : Fin (m + 2) ↪ Fin G.modes), m ≤ b' →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (I i)) ≠ 0) →
      ∃ (R : Fin (m + 2) → Type) (_ : ∀ k, Fintype (R k)) (K : ∀ k, R k → ℂ)
        (w : ∀ k, R k → Fin (2 * (k.val + 1)) →
          JetLeg × (HexCoord ⧸ torusFirstStepModePeriodLattice T)),
        let ψ k i j := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
          (finiteVolumeBBFGridField Γ G.grid) (w k i j).1.1 (w k i j).1.2 (w k i j).2
        let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
        (∀ k i, InfraredBalancedLabels (fun j => (w k i j).1.1)) ∧
        project fin =
          project (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ k i)) ∧
        ∀ k, (∑ i, s J ^ jetWordOrder (fun j => (w k i j).1) * ‖K k i‖) ≤
          C * s J ^ (1 / 2 - (k.val + 1 : ℝ))) ∧
  PhysicalT3NativeSourcedNondegenerate G A u UV Pin J r

/-- **Consumer (propagation), restarted form**, from the estimate. -/
theorem physicalT3NativeSourcedRestartRows_of_markedEstimateD2
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J b' j : ℕ) (hj : j < J)
    (r L b c C : ℝ) (hEst : PhysicalT3NativeSourcedMarkedEstimateD2 G A u UV Pin J b' r L b c C) :
    PhysicalT3NativeSourcedRestartRows G A u UV Pin j r L b c := by
  intro k hk
  exact hEst.1 j hj (k + 1) hk (fun h => absurd h (Nat.succ_ne_zero k))

/-- **Consumer (propagation), consumer form**, from the estimate: no restartability
premise; `0 ≤ r` puts the zero source in the disc. -/
theorem physicalT3NativeSourcedPropagationOf_of_markedEstimateD2
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (J b' j : ℕ) (hj : j < J) (r L b c C : ℝ)
    (hr : 0 ≤ r) (hEst : PhysicalT3NativeSourcedMarkedEstimateD2 G A u UV Pin J b' r L b c C) :
    PhysicalT3NativeSourcedPropagationOf G A u UV Pin bulk j r L b c :=
  physicalT3NativeSourcedPropagationOf_of_restartRows G A u UV Pin bulk j r L b c
    (fun k hk X hX => hEst.2.2.1 k (by omega) X hX)
    (fun k hk => hEst.2.2.1 k (by omega) 0 (by rw [norm_zero]; exact hr))
    (physicalT3NativeSourcedRestartRows_of_markedEstimateD2 G A u UV Pin J b' j hj r L b c C hEst)

/-- **Consumer (B), by rows**. The rows of (S) at `o = j = 0` and Taylor rows of
the (A) difference `physicalT3NativeTwoSlotDiag … 0 X − bulk X` at shell `0` give the shell-0
one-shell defect of the two-slot hybrid, with ratio `2 max(L, L_A)` and any rate
`c₀ ≤ min(c, c_A)`. No analyticity premise. -/
theorem physicalT3NativeSourcedShellDefectOf_twoSlot_zero_of_markedEstimateD2
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (J b' : ℕ) (hJ : 0 < J)
    (r L b c C LA cA c₀ : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hLA : 0 ≤ LA)
    (hc : c₀ ≤ c) (hcA : c₀ ≤ cA)
    (hdisc : (E.card : ℝ) * max L LA * r ≤ 1 / 2)
    (hEst : PhysicalT3NativeSourcedMarkedEstimateD2 G A u UV
      (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) J b' r L b c C)
    (hA : Nonempty (HmsosSampledScalarTaylorRows E r LA
      (Real.exp (-cA * Real.sqrt (((T.scale : ℕ) : ℝ) *
        infraredScale (physicalNativeShellChart A).shell 0)))
      (fun X => physicalT3NativeTwoSlotDiag G A u V δ 0 X - bulk X))) :
    PhysicalT3NativeSourcedShellDefectOf G A u UV
      (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) bulk 0 r
      (2 * max L LA) c₀ := by
  set x : ℝ := ((T.scale : ℕ) : ℝ) * infraredScale (physicalNativeShellChart A).shell 0
  set e := Real.exp (-c₀ * Real.sqrt x)
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hle (c' : ℝ) (h : c₀ ≤ c') : Real.exp (-c' * Real.sqrt x) ≤ e :=
    Real.exp_le_exp.mpr (by nlinarith)
  obtain ⟨RS⟩ := hEst.1 0 hJ 0 le_rfl (fun _ => rfl)
  have hfS : (2 : ℝ) ^ (b * ((0 - Nat.pred 0 : ℕ) : ℝ)) *
      (2 : ℝ) ^ (-((Nat.pred 0 : ℕ) : ℝ) / 2) *
      Real.exp (-c * Real.sqrt (((T.scale : ℕ) : ℝ) *
        infraredScale (physicalNativeShellChart A).shell (Nat.pred 0))) =
      Real.exp (-c * Real.sqrt x) := by simp [x]
  rw [hfS] at RS
  obtain ⟨RA⟩ := hA
  obtain ⟨RSum⟩ := hmsosSampledScalarTaylorRows_add RS RA hr hL hLA (Real.exp_pos _).le
    (Real.exp_pos _).le hdisc
  have hM : 0 ≤ max L LA := le_trans hL (le_max_left _ _)
  obtain ⟨R2⟩ := hmsosSampledScalarTaylorRows_factor_mono RSum hM
    (show Real.exp (-c * Real.sqrt x) + Real.exp (-cA * Real.sqrt x) ≤ 2 * e by
      linarith [hle c hc, hle cA hcA])
  obtain ⟨R⟩ := hmsosSampledScalarTaylorRows_two_mul R2 hM (Real.exp_pos _).le
  have he : e = (2 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) * Real.exp (-c₀ * Real.sqrt
      (((T.scale : ℕ) : ℝ) * infraredScale (physicalNativeShellChart A).shell 0)) := by
    simp [e, x]
  unfold PhysicalT3NativeSourcedShellDefectOf
  refine ⟨⟨R.coefficient, fun m e' => (R.bound m e').trans_eq (by rw [he]), fun X hX => ?_⟩⟩
  exact (physicalT3MarkedDifference_zero_zero_twoSlot G A u UV V δ bulk X).symm.trans
    (R.expansion X hX)

end

/-- **Skeleton, shell `0`, without the analyticity premise**: the consumer's
shell-0 rows of the two-slot hybrid from the rows of (S) at `o = j = 0` and Taylor rows of the
(A) difference at shell `0` (natively the `j = 0` conjunct of
`Packet8NativeTrajectoryAt.twoSlotHybrid_shellDefectOf`). -/
theorem physicalT3_twoSlotRegularShellTaylorRows_zero_of_markedEstimateD2
    (b' : ℕ) (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
        {E : Finset CoefficientRgEdge}
        (UV : CoefficientRgFiniteSource E → Algebra G.modes)
        (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
        (δ : ℕ → CoefficientRgFiniteSource E → Raw)
        (bulk : CoefficientRgFiniteSource E → ℂ) (J : ℕ) (r L bE cE CE LA cA : ℝ),
        0 < J → 0 ≤ r → 0 ≤ L → 0 ≤ LA → c ≤ cE → c ≤ cA →
        (E.card : ℝ) * (2 * max L LA) * r ≤ 1 / 2 →
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        let order X := physicalT3NativeRegularVacuumOrder G A u (UV X) 0
        lo ≤ N * s 0 →
        PhysicalT3NativeSourcedMarkedEstimateD2 G A u UV
          (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) J b' r L bE cE CE →
        Nonempty (HmsosSampledScalarTaylorRows E r LA
          (Real.exp (-cA * Real.sqrt (N * s 0)))
          (fun X => physicalT3NativeTwoSlotDiag G A u V δ 0 X - bulk X)) →
        Nonempty (HmsosSampledScalarTaylorRows E r (max C 1 * (2 * max L LA))
          (dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) 0)
          (fun X => ∑' k, (order X k - order 0 k) - bulk X)) := by
  obtain ⟨C, hC, h⟩ :=
    physicalT3_regularShellTaylorRows_of_sourcedDefectOf_of_propagationOf lo b c c' hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T G u E UV V δ bulk J r L bE cE CE LA cA hJ hr hL hLA hcE hcA hdisc s N order hsize
    hEst hA
  have hM : 0 ≤ max L LA := le_trans hL (le_max_left _ _)
  have hdisc' : (E.card : ℝ) * max L LA * r ≤ 1 / 2 := by
    have h0 : 0 ≤ (E.card : ℝ) * max L LA * r := by positivity
    nlinarith
  exact h A G u 0 r _ hr (by positivity) hdisc UV _ bulk hsize
    (physicalT3NativeSourcedShellDefectOf_twoSlot_zero_of_markedEstimateD2 G A u UV V δ bulk J b' hJ
      r L bE cE CE LA cA c hr hL hLA hcE hcA hdisc' hEst hA)
    (physicalT3NativeSourcedPropagationOf_zero G A u UV _ bulk r _ b c)

/-- **Consumer (e).** The terminal clause of the estimate gives the terminal
readout bound of `physicalT3_nativeTerminalPrepared_sub_le_of_fixedSourceRows`
for every source in the disc: the active-mode terminal readout of the
finite-volume flow at `X` and at `0` differ by at most `B C s_J^{1/2}`. -/
theorem physicalT3_nativeTerminalPrepared_sub_le_of_markedEstimateD2
    (b' : ℕ) (H lo I : ℝ) (hlo : 0 < lo) :
    ∃ B ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J : ℕ) (r L b c C : ℝ),
      0 ≤ C → PhysicalT3NativeSourcedMarkedEstimateD2 G A u UV Pin J b' r L b c C →
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      ∀ {m : ℕ} (Iact : Fin (m + 2) ↪ Fin G.modes),
      m ≤ b' → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (Iact i)) ≠ 0) →
      lo ≤ (T.scale : ℝ) * infraredScale (physicalNativeShellChart A).shell J →
      ‖physicalT3NativeTerminalPrepared G A u J (UV X) Iact -
        physicalT3NativeTerminalPrepared G A u J (UV 0) Iact‖ ≤
        B * C * infraredScale (physicalNativeShellChart A).shell J ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, h⟩ := physicalT3_nativeTerminalPrepared_sub_le_of_fixedSourceRows b' H lo I hlo
  refine ⟨B, hB, ?_⟩
  intro T G A u E UV Pin J r L b c C hC hEst X hX m Iact hm hShape hInv hz hSupport hLo
  obtain ⟨R, hR, K, w, hbal, hread, hmass⟩ := hEst.2.1 X hX Iact hm hSupport
  exact h G A u J (UV 0) (UV X) Iact hm hShape hInv hz hSupport hLo C hC R K w hbal hread hmass

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach NNReal
open scoped Classical

/-- The field-occurrence order of the UV-row files (same instance as
`CommonSignedTreeTorusT3NativeSourceUVTaylorRowsUniformE.lean`). -/
local instance markedEstimateD2FieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- STATEMENT (not proved here), selected member.
As `PhysicalT3NativeSourcedMarkedEstimateStatement`, with:
* `0 < lo →` in front;
* (C1) before `∃ c C`, for the given member `P` and spatial weight `a`, the marked-norm clause
 of the (`generalFamilyVacuumPacketOneMember_scaled_of_externalInputs`,
 a module not included in this release), verbatim with its outputs
 `r_sel, B, q` as binders: for all large `β` and all `θ, i, z, sites` and `σ ≤ r_sel`, the
 `σ`-marked norm of the bulk kernel is at most `B (e^{-q β^{2/5}} + σ)`;
* (D1) `T.IsMatched →` after the trajectory;
* (D3) the conclusion `PhysicalT3NativeSourcedMarkedEstimateD2` (nondegeneracy exported).
 restricts (T) to `m ≤ b'` and active modes in the cutoff support at `J`. -/
@[expose] def PhysicalT3NativeSourcedMarkedEstimateStatementD2
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (support lo p : ℝ) (b' : ℕ) : Prop :=
  0 < lo →
  ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
    s.val ≤ cap → b ≤ 1 →
    let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
    VacuumPlanarMemberOuterCap P.C field.val p →
    ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
    ∀ (rsel : ℝ≥0) (Bsel qsel : ℝ), 0 < rsel → rsel ≤ 1 → 0 < Bsel → 0 < qsel →
    (∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∃ hβ : β ∈ D.betaRange, ∀ θ : F.K,
        let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ θ.val
          (coefficientRgSlopeMemSlice F.range θ.property β))
        ∀ (i : W.weights) (z : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
          ∀ (σ : ℝ≥0), σ ≤ rsel →
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
              (P.packing i) sites z) a field σ ≤
              ENNReal.ofReal (Bsel * (Real.exp (-qsel * Real.rpow β (2 / 5)) + (σ : ℝ)))) →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∃ β₀ : ℝ,
    ∀ E : Finset CoefficientRgEdge,
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ (E.card : ℝ) * L * r ≤ 1 / 2 ∧
    ∀ β : ℝ, β₀ ≤ β → let D := F.D.slice β
    ∀ (hb : β ∈ D.betaRange), ∃ N₀ : ℕ,
    ∀ {x y : ℝ} (hx : (x,y) ∈ F.K) (i : W.weights) (d : ℝ) (sites : ℕ ≃ HexCoord)
      (z : DressedSourceParameter s.val b)
      (hm : firstBulkSourceMarkedNorm
        (movingFirstStepBulkKernel
          (Classical.choice (propFermionInputCoefficientSplitting D β hb (x,y)
            (coefficientRgSlopeMemSlice F.range hx β)))
          (P.K i) P.packingSize (P.packing i) sites z) a
          ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩ 0 ≤ ENNReal.ofReal d)
      (coordinates : SourceCriticalCoordinates),
    let T : Packet8NativeTrajectoryAt hb hx i.val d :=
      ⟨W, support, s, b, P, i, rfl, sites, a, ε, z, hm, coordinates⟩
    T.IsMatched →
    ∀ (torus : RGTorusShape) (hT : torus ∈ D.tori),
      N₀ ≤ torus.scale → lo ≤ (torus.scale : ℝ) * (s.val / 2) →
    ∀ (G : CoefficientRgSampledPhysicalGrid torus), IsUnitTwist G.twist →
    ∀ (S : LastModeMovingCoordinates torus G.twist) (hS : S.family = P.fast i),
      (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
    ∀ (r' : ℝ), r' ≠ 0 →
    let Ach := movingNativeChart T.outer
    let UV X := physicalTorusCompensatedUVPolynomial D β (x,y) hT G S T.outer (P.cut i) r'
      G.sites E X
    let Pin k X := physicalT3HybridPreparedTwoSlot G Ach k
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k)
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField k X)
    ∀ J : ℕ, lo ≤ (torus.scale : ℝ) * infraredScale (physicalNativeShellChart Ach).shell J →
      PhysicalT3NativeSourcedMarkedEstimateD2 G Ach
        (PhysicalT2BulkHistory.state Ach T.compensated) UV Pin J b' r L 2 c C

end TiltedIsing.Impl.RG.Weak51

