-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedEstimate
import Mathlib.Tactic

/-! # The sourced finite-size estimate (STATEMENT and reductions)

This file extends `PhysicalT3NativeSourcedMarkedEstimate` and its selected-member statement
(`CommonSignedTreeTorusT3NativeSourceMarkedEstimate.lean`, left unchanged).

* **D3.** `PhysicalT3NativeSourcedMarkedEstimateR` adds a third conjunct,
 `PhysicalT3NativeSourcedNondegenerate`: restartability of the hybrid at every `k` with
 `k + 1 < J` on the source disc, and evenness of `UV X` with nonzero scalar part of the
 finite-volume moment at `J`. Clauses (S) and (T) are the original ones, verbatim (the first
 conjunct is the original def). The propagation reduction
 `physicalT3NativeSourcedPropagationOf_of_markedEstimateR` drops the premises `hX`, `h0`
 (it keeps `0 ≤ r`, needed to put `X = 0` in the disc).
* **(B) by rows.** `physicalT3NativeSourcedShellDefectOf_twoSlot_zero_of_markedEstimate`: the
 rows of (S) at `o = j = 0` plus the rows of (A) at shell `0` give the shell-0 one-shell defect;
 `physicalT3_twoSlotRegularShellTaylorRows_zero_of_markedEstimate` is the shell-0 skeleton with
 no `AnalyticAt` premise.
* **D1, `0 < lo`, C1** in `PhysicalT3NativeSourcedMarkedEstimateStatementR` (namespace `Weak51`):
 `T.IsMatched →` after the trajectory; `0 < lo →` in front; and, before `∃ c C`, the
 marked-norm premise of the 
 (`generalFamilyVacuumPacketOneMember_scaled_of_externalInputs`,
 a module not included in this release), verbatim, for the given member
 and spatial weight. C1 finding: the σ-marked norm at `σ > 0` with the β-uniform bound
 `B (e^{-q β^{2/5}} + σ)` for `σ ≤ r_sel` does not follow from the member caps: the outer cap
 `VacuumPlanarMemberOuterCap` bounds the external cost constant of `P.C`, and the premise `hm`
 is the mark-weight-0 norm only; the bound is a selector output for the selected member.
* **D2** (clause (T): `m ≤ b'` with `b'` before `∃ c C`, and `I` in the cutoff support) is NOT
 applied: it awaits the reading of `𝔫 ≥ 6` from the proof. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- Taylor rows of two functions on the same disc add, with the larger ratio and the sum of
the factors. -/
theorem hmsosSampledScalarTaylorRows_add {E : Finset CoefficientRgEdge}
    {r B₁ B₂ f₁ f₂ : ℝ} {g₁ g₂ : CoefficientRgFiniteSource E → ℂ}
    (R₁ : HmsosSampledScalarTaylorRows E r B₁ f₁ g₁)
    (R₂ : HmsosSampledScalarTaylorRows E r B₂ f₂ g₂)
    (hr : 0 ≤ r) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (hdisc : (E.card : ℝ) * max B₁ B₂ * r ≤ 1 / 2) :
    Nonempty (HmsosSampledScalarTaylorRows E r (max B₁ B₂) (f₁ + f₂)
      (fun X => g₁ X + g₂ X)) := by
  have hd₁ : (E.card : ℝ) * B₁ * r ≤ 1 / 2 := le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (Nat.cast_nonneg _)) hr) hdisc
  have hd₂ : (E.card : ℝ) * B₂ * r ≤ 1 / 2 := le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (Nat.cast_nonneg _)) hr) hdisc
  refine ⟨⟨fun m e => R₁.coefficient m e + R₂.coefficient m e, fun m e => ?_, fun X hX => ?_⟩⟩
  · have h1 : B₁ ^ (m + 1) ≤ max B₁ B₂ ^ (m + 1) := pow_le_pow_left₀ hB₁ (le_max_left _ _) _
    have h2 : B₂ ^ (m + 1) ≤ max B₁ B₂ ^ (m + 1) := pow_le_pow_left₀ hB₂ (le_max_right _ _) _
    calc ‖R₁.coefficient m e + R₂.coefficient m e‖
        ≤ ‖R₁.coefficient m e‖ + ‖R₂.coefficient m e‖ := norm_add_le _ _
      _ ≤ B₁ ^ (m + 1) * f₁ + B₂ ^ (m + 1) * f₂ := add_le_add (R₁.bound m e) (R₂.bound m e)
      _ ≤ max B₁ B₂ ^ (m + 1) * f₁ + max B₁ B₂ ^ (m + 1) * f₂ :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hf₁) (mul_le_mul_of_nonneg_right h2 hf₂)
      _ = max B₁ B₂ ^ (m + 1) * (f₁ + f₂) := by ring
  · have hs₁ := hmsosSampledScalarTaylorRows_summable R₁ hr hB₁ hf₁ hd₁ X hX
    have hs₂ := hmsosSampledScalarTaylorRows_summable R₂ hr hB₂ hf₂ hd₂ X hX
    have hsplit (m : ℕ) : hmsosSampledScalarOrder m
        (fun e => R₁.coefficient m e + R₂.coefficient m e) X =
        hmsosSampledScalarOrder m (R₁.coefficient m) X +
          hmsosSampledScalarOrder m (R₂.coefficient m) X := by
      unfold hmsosSampledScalarOrder
      simp only [add_mul, Finset.sum_add_distrib]
    simp only [hsplit]
    rw [hs₁.tsum_add hs₂, ← R₁.expansion X hX, ← R₂.expansion X hX]

/-- Taylor rows with factor `2 f` are rows with ratio `2 B` and factor `f`. -/
theorem hmsosSampledScalarTaylorRows_two_mul {E : Finset CoefficientRgEdge}
    {r B f : ℝ} {g : CoefficientRgFiniteSource E → ℂ}
    (R : HmsosSampledScalarTaylorRows E r B (2 * f) g) (hB : 0 ≤ B) (hf : 0 ≤ f) :
    Nonempty (HmsosSampledScalarTaylorRows E r (2 * B) f g) := by
  refine ⟨⟨R.coefficient, fun m e => (R.bound m e).trans ?_, R.expansion⟩⟩
  have h2 : (2 : ℝ) ≤ 2 ^ (m + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBm : 0 ≤ B ^ (m + 1) := pow_nonneg hB _
  calc B ^ (m + 1) * (2 * f) = 2 * (B ^ (m + 1) * f) := by ring
    _ ≤ 2 ^ (m + 1) * (B ^ (m + 1) * f) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hBm hf)
    _ = (2 * B) ^ (m + 1) * f := by rw [mul_pow]; ring

/-- Taylor rows persist when the factor is enlarged. -/
theorem hmsosSampledScalarTaylorRows_factor_mono {E : Finset CoefficientRgEdge}
    {r B f f' : ℝ} {g : CoefficientRgFiniteSource E → ℂ}
    (R : HmsosSampledScalarTaylorRows E r B f g) (hB : 0 ≤ B) (hff : f ≤ f') :
    Nonempty (HmsosSampledScalarTaylorRows E r B f' g) :=
  ⟨⟨R.coefficient, fun m e => (R.bound m e).trans
    (mul_le_mul_of_nonneg_left hff (pow_nonneg hB _)), R.expansion⟩⟩

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- (N). Nondegeneracy on the source disc `r` up to the stop `J`: the hybrid
is restartable at every `k` with `k + 1 < J`, and `UV X` is even with nonzero scalar part of
the finite-volume moment at `J`. -/
@[expose] def PhysicalT3NativeSourcedNondegenerate {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J : ℕ) (r : ℝ) : Prop :=
  (∀ k, k + 1 < J → ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
    PhysicalT3HybridRestartable G A u UV Pin k X) ∧
  ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
    GrassmannEven (UV X) ∧
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) J) ≠ 0

/-- STATEMENT (not proved here), one torus. The
`PhysicalT3NativeSourcedMarkedEstimate` (clauses (S), (T), verbatim) and the nondegeneracy (N)
`PhysicalT3NativeSourcedNondegenerate` on the same disc and stop. -/
@[expose] def PhysicalT3NativeSourcedMarkedEstimateR {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J : ℕ) (r L b c C : ℝ) : Prop :=
  PhysicalT3NativeSourcedMarkedEstimate G A u UV Pin J r L b c C ∧
    PhysicalT3NativeSourcedNondegenerate G A u UV Pin J r

/-- **Consumer (propagation), restarted form**, from the estimate. -/
theorem physicalT3NativeSourcedRestartRows_of_markedEstimateR
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J j : ℕ) (hj : j < J)
    (r L b c C : ℝ) (hEst : PhysicalT3NativeSourcedMarkedEstimateR G A u UV Pin J r L b c C) :
    PhysicalT3NativeSourcedRestartRows G A u UV Pin j r L b c :=
  physicalT3NativeSourcedRestartRows_of_markedEstimate G A u UV Pin J j hj r L b c C hEst.1

/-- **Consumer (propagation), consumer form**, from the estimate: no restartability
premise; `0 ≤ r` puts the zero source in the disc. -/
theorem physicalT3NativeSourcedPropagationOf_of_markedEstimateR
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (J j : ℕ) (hj : j < J) (r L b c C : ℝ)
    (hr : 0 ≤ r) (hEst : PhysicalT3NativeSourcedMarkedEstimateR G A u UV Pin J r L b c C) :
    PhysicalT3NativeSourcedPropagationOf G A u UV Pin bulk j r L b c :=
  physicalT3NativeSourcedPropagationOf_of_restartRows G A u UV Pin bulk j r L b c
    (fun k hk X hX => hEst.2.1 k (by omega) X hX)
    (fun k hk => hEst.2.1 k (by omega) 0 (by rw [norm_zero]; exact hr))
    (physicalT3NativeSourcedRestartRows_of_markedEstimate G A u UV Pin J j hj r L b c C hEst.1)

/-- The marked difference at `o = j = 0` for the two-slot input is the shell-0 two-slot hybrid
increment minus the (A) difference `physicalT3NativeTwoSlotDiag … 0 X − bulk X`. -/
theorem physicalT3MarkedDifference_zero_zero_twoSlot {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (X : CoefficientRgFiniteSource E) :
    physicalT3MarkedDifference G A u UV
        (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) 0 0 X +
      (physicalT3NativeTwoSlotDiag G A u V δ 0 X - bulk X) =
    physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 0 X -
      physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 (0 + 1) X := by
  have hbulk : physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 (0 + 1) X = bulk X :=
    physicalT3NativeHybridOf_bulk G A u UV _ bulk 0 X
  rw [hbulk, physicalT3NativeHybridTwoSlot_zero_zero_eq_prepared]
  simp only [physicalT3MarkedDifference, physicalT3CenteredReadoutFrom,
    physicalT3MarkedTorusInput, physicalT3HybridOrderFrom, physicalT3NativeTwoSlotDiag,
    ↓reduceIte]
  ring

/-- **Consumer (B), by rows**. The rows of (S) at `o = j = 0` and Taylor rows of
the (A) difference `physicalT3NativeTwoSlotDiag … 0 X − bulk X` at shell `0` give the shell-0
one-shell defect of the two-slot hybrid, with ratio `2 max(L, L_A)` and any rate
`c₀ ≤ min(c, c_A)`. No analyticity premise. -/
theorem physicalT3NativeSourcedShellDefectOf_twoSlot_zero_of_markedEstimate
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (J : ℕ) (hJ : 0 < J)
    (r L b c C LA cA c₀ : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hLA : 0 ≤ LA)
    (hc : c₀ ≤ c) (hcA : c₀ ≤ cA)
    (hdisc : (E.card : ℝ) * max L LA * r ≤ 1 / 2)
    (hEst : PhysicalT3NativeSourcedMarkedEstimate G A u UV
      (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) J r L b c C)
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
theorem physicalT3_twoSlotRegularShellTaylorRows_zero_of_markedEstimate
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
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
        PhysicalT3NativeSourcedMarkedEstimate G A u UV
          (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) J r L bE cE CE →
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
    (physicalT3NativeSourcedShellDefectOf_twoSlot_zero_of_markedEstimate G A u UV V δ bulk J hJ
      r L bE cE CE LA cA c hr hL hLA hcE hcA hdisc' hEst hA)
    (physicalT3NativeSourcedPropagationOf_zero G A u UV _ bulk r _ b c)

/-- **Consumer (e)** from the estimate (same constant `B` as
`physicalT3_nativeTerminalPrepared_sub_le_of_markedEstimate`). -/
theorem physicalT3_nativeTerminalPrepared_sub_le_of_markedEstimateR
    (b' : ℕ) (H lo I : ℝ) (hlo : 0 < lo) :
    ∃ B ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J : ℕ) (r L b c C : ℝ),
      0 ≤ C → PhysicalT3NativeSourcedMarkedEstimateR G A u UV Pin J r L b c C →
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      ∀ {m : ℕ} (Iact : Fin (m + 2) ↪ Fin G.modes),
      m ≤ b' → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (Iact i)) ≠ 0) →
      lo ≤ (T.scale : ℝ) * infraredScale (physicalNativeShellChart A).shell J →
      ‖physicalT3NativeTerminalPrepared G A u J (UV X) Iact -
        physicalT3NativeTerminalPrepared G A u J (UV 0) Iact‖ ≤
        B * C * infraredScale (physicalNativeShellChart A).shell J ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, h⟩ := physicalT3_nativeTerminalPrepared_sub_le_of_markedEstimate b' H lo I hlo
  refine ⟨B, hB, ?_⟩
  intro T G A u E UV Pin J r L b c C hC hEst
  exact h G A u UV Pin J r L b c C hC hEst.1

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach NNReal
open scoped Classical

/-- The field-occurrence order of the UV-row files (same instance as
`CommonSignedTreeTorusT3NativeSourceUVTaylorRowsUniformE.lean`). -/
local instance markedEstimateRFieldOrder : LinearOrder FieldOccurrence :=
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
* (D3) the conclusion `PhysicalT3NativeSourcedMarkedEstimateR` (nondegeneracy exported).
-/
@[expose] def PhysicalT3NativeSourcedMarkedEstimateStatementR
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (support lo p : ℝ) : Prop :=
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
      PhysicalT3NativeSourcedMarkedEstimateR G Ach
        (PhysicalT2BulkHistory.state Ach T.compensated) UV Pin J r L 2 c C

end TiltedIsing.Impl.RG.Weak51

