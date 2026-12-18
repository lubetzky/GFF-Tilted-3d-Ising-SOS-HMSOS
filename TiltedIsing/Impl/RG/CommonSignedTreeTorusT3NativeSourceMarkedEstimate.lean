-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlotReduction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVTaylorRowsUniformE
import Mathlib.Tactic

/-! # The sourced finite-size estimate (STATEMENT) and its three consumer reductions

This file states, without proof, the one sourced finite-size estimate of the
torus flow (`lem` at Lemma 5.36 [`lem:finite-size-source-kernels`], the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) in the form read by the
three open consumers of the regular rows, and proves the three consumer
statements from it.

The scalar clause follows the source's own argument (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): a
finite-size difference is MARKED at the shell where it first occurs, and the
marked difference is read after the centered scalar contraction of a later
shell `j`, per source word, i.e. as `HmsosSampledScalarTaylorRows`. The marked
start is indexed by `o`:
* `o = 0`: the ultraviolet mark. Torus shell `0` starts from the prepared
  interaction of the finite-volume UV moment, against the two-slot input
  `Pin 0` (eq. (5.40) [`eq:finite-source-shell-difference`] "the analogous ultraviolet estimate", the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]
  "`e^{-c√N}` at the first integration").
* `o = k + 1`: the mark of torus shell `k`. Torus shell `k + 1` starts from
  the restarted torus input (shell `k` integrated on the torus), against the
  two-slot input `Pin (k+1)`; shells `k+1, …, j` follow the torus recursion
  (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: "mark its earliest finite-size difference. A missing Taylor
  gain along a path from `k` to `j` costs at most `2^{b(j-k)}`").
The rate is that of the marked shell `o.pred` (Lemma 5.36 [`lem:finite-size-source-kernels`]: `2^{-κ j}
e^{-c√(N s_j)}` with `κ = 1/2`), times `2^{b(j - o.pred)}`.

The terminal clause is `eq:finite-mixed-source-kernel` (Lemma 5.36 [`lem:finite-size-source-kernels`]) at the
stop `J` ("continue through a final integration", Lemma 5.36 [`lem:finite-size-source-kernels`]): fermion
position rows of the source-dependent part of the incoming connected
interaction at `J`, with mass `C s_J^{1/2 - f/2}`, `f = 2(k+1)`.

Consumers (proved below FROM the statement):
* (B) `PhysicalT3NativeSourcedUVPreparedDefectTwoSlot`;
* propagation `PhysicalT3NativeSourcedPropagationOf`, via
  `PhysicalT3NativeSourcedRestartRows`;
* (e) the terminal readout bound of
  `physicalT3_nativeTerminalPrepared_sub_le_of_fixedSourceRows`, whose row premise the terminal clause supplies.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The torus side of the marked start `o`: at `o = 0` the shell-0 prepared
interaction of the finite-volume UV moment; at `o = k + 1` the restarted torus
input of shell `k + 1` (`physicalT3HybridRestartInput … k`). -/
@[expose] def physicalT3MarkedTorusInput {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) :
    ℕ → CoefficientRgFiniteSource E → Algebra G.modes
  | 0, X => physicalT3HybridPreparedOf G A u 0 (UV X)
  | k + 1, X => physicalT3HybridRestartInput G A u UV Pin k X

/-- The centered shell-`j` scalar readout of the torus flow started at shell
`o` from the prepared input family `P`. -/
@[expose] def physicalT3CenteredReadoutFrom {E : Finset CoefficientRgEdge}
    (o : ℕ) (P : CoefficientRgFiniteSource E → Algebra G.modes) (j : ℕ)
    (X : CoefficientRgFiniteSource E) : ℂ :=
  ∑' r, (physicalT3HybridOrderFrom G A u o (P X) j r - physicalT3HybridOrderFrom G A u o (P 0) j r)

/-- The marked difference: the centered shell-`j` readout of the torus side of
the marked start `o` minus that of the two-slot side `Pin o`, both run by the
same torus flow `o, …, j`. -/
@[expose] def physicalT3MarkedDifference {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (o j : ℕ)
    (X : CoefficientRgFiniteSource E) : ℂ :=
  physicalT3CenteredReadoutFrom G A u o (physicalT3MarkedTorusInput G A u UV Pin o) j X -
    physicalT3CenteredReadoutFrom G A u o (Pin o) j X

/-- STATEMENT (not proved here), one torus. **The sourced finite-size estimate**
at stop `J`, source disc `r`, word ratio `L`, relevance loss `b`, rate `c`,
terminal constant `C`.

(S) Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. For every regular shell `j < J`
and every marked start `o ≤ j` (the ultraviolet mark `o = 0` only at `j = 0`),
the marked difference has Taylor rows on the disc `r` with ratio `L` and
factor `2^{b(j - o.pred)} 2^{-o.pred/2} e^{-c√(N s_{o.pred})}`.

(T) Lemma 5.36 [`lem:finite-size-source-kernels`] at `j = J`. For every source `X` in the disc and every
active set `I`, the source-dependent part of the incoming connected interaction
of the finite-volume flow at `J` has fermion position rows with mass
`C s_J^{1/2 - (k+1)}` (the shape read by
`physicalT3_nativeTerminalPrepared_sub_le_of_fixedSourceRows`). -/
@[expose] def PhysicalT3NativeSourcedMarkedEstimate {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J : ℕ) (r L b c C : ℝ) : Prop :=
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
    ∀ {m : ℕ} (I : Fin (m + 2) ↪ Fin G.modes),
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
          C * s J ^ (1 / 2 - (k.val + 1 : ℝ)))

/-- Pointwise bound from Taylor rows on the disc (a public copy of the
private `sampledScalarTaylor_norm_le`, `HmsosCanonicalSampledScalar.lean`). -/
theorem hmsosSampledScalarTaylorRows_norm_le_of_disc {E : Finset CoefficientRgEdge}
    {r B factor : ℝ} {f : CoefficientRgFiniteSource E → ℂ}
    (R : HmsosSampledScalarTaylorRows E r B factor f)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hf : 0 ≤ factor)
    (hdisc : (E.card : ℝ) * B * r ≤ 1 / 2)
    (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ r) : ‖f X‖ ≤ factor := by
  classical
  let a := (E.card : ℝ) * B * r
  let F m := hmsosSampledScalarOrder m (R.coefficient m) X
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have horder (m : ℕ) : ‖F m‖ ≤ (1 / 2 : ℝ) ^ m * (factor / 2) := by
    calc
      _ ≤ ∑ e : Fin (m + 1) → E, ‖R.coefficient m e * ∏ i, X (e i)‖ := norm_sum_le _ _
      _ ≤ ∑ _e : Fin (m + 1) → E, (B ^ (m + 1) * factor) * r ^ (m + 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_mul, norm_prod]
        have hsource : (∏ i, ‖X (e i)‖) ≤ r ^ (m + 1) := by
          calc
            _ ≤ ∏ _ : Fin (m + 1), r := Finset.prod_le_prod₀
              (fun _ _ => norm_nonneg _) (fun i _ => (norm_le_pi_norm X (e i)).trans hX)
            _ = _ := by simp
        exact mul_le_mul (R.bound m e) hsource (by positivity) (by positivity)
      _ = a ^ (m + 1) * factor := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        dsimp only [a]
        rw [mul_pow, mul_pow]
        ring
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) * factor :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hdisc _) hf
      _ = _ := by rw [pow_succ]; ring
  have hg : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m * (factor / 2)) :=
    (summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)).mul_right _
  have hsum := hg.of_nonneg_of_le (fun m => norm_nonneg (F m)) horder
  rw [R.expansion X hX]
  calc
    ‖∑' m, F m‖ ≤ ∑' m, ‖F m‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m * (factor / 2) := hsum.tsum_le_tsum horder hg
    _ = factor := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

/-- **Consumer (B).** The ultraviolet mark of the estimate (`o = j = 0`) gives
input (B), `PhysicalT3NativeSourcedUVPreparedDefectTwoSlot`, on the open disc
of the estimate's radius with constant `1`. -/
theorem physicalT3NativeSourcedUVPreparedDefectTwoSlot_of_markedEstimate
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw) (J : ℕ) (hJ : 0 < J) (r L b c C : ℝ)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hdisc : (E.card : ℝ) * L * r ≤ 1 / 2)
    (hEst : PhysicalT3NativeSourcedMarkedEstimate G A u UV
      (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) J r L b c C) :
    PhysicalT3NativeSourcedUVPreparedDefectTwoSlot G A u UV V δ r 1 c := by
  obtain ⟨R⟩ := hEst.1 0 hJ 0 le_rfl (fun _ => rfl)
  intro X hX
  have hf : (0 : ℝ) ≤ (2 : ℝ) ^ (b * ((0 - Nat.pred 0 : ℕ) : ℝ)) *
      (2 : ℝ) ^ (-((Nat.pred 0 : ℕ) : ℝ) / 2) *
      Real.exp (-c * Real.sqrt (((T.scale : ℕ) : ℝ) * infraredScale (physicalNativeShellChart A).shell (Nat.pred 0))) := by positivity
  have h := hmsosSampledScalarTaylorRows_norm_le_of_disc R hr hL hf hdisc X hX.le
  have hfac : (2 : ℝ) ^ (b * ((0 - Nat.pred 0 : ℕ) : ℝ)) *
      (2 : ℝ) ^ (-((Nat.pred 0 : ℕ) : ℝ) / 2) *
      Real.exp (-c * Real.sqrt (((T.scale : ℕ) : ℝ) * infraredScale (physicalNativeShellChart A).shell (Nat.pred 0))) =
      1 * Real.exp (-c * Real.sqrt (((T.scale : ℕ) : ℝ) * infraredScale (physicalNativeShellChart A).shell 0)) := by simp
  rw [hfac] at h
  refine (le_of_eq ?_).trans h
  congr 1

/-- **Consumer (propagation).** The shell marks `o = k + 1` of the estimate are
`PhysicalT3NativeSourcedRestartRows` at every regular shell `j < J`. -/
theorem physicalT3NativeSourcedRestartRows_of_markedEstimate
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J j : ℕ) (hj : j < J)
    (r L b c C : ℝ) (hEst : PhysicalT3NativeSourcedMarkedEstimate G A u UV Pin J r L b c C) :
    PhysicalT3NativeSourcedRestartRows G A u UV Pin j r L b c := by
  intro k hk
  exact hEst.1 j hj (k + 1) hk (fun h => absurd h (Nat.succ_ne_zero k))

/-- **Consumer (propagation), consumer form.** The estimate and nondegenerate
restarted moments give `PhysicalT3NativeSourcedPropagationOf` at every regular
shell `j < J`. -/
theorem physicalT3NativeSourcedPropagationOf_of_markedEstimate
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (J j : ℕ) (hj : j < J) (r L b c C : ℝ)
    (hX : ∀ k < j, ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      PhysicalT3HybridRestartable G A u UV Pin k X)
    (h0 : ∀ k < j, PhysicalT3HybridRestartable G A u UV Pin k 0)
    (hEst : PhysicalT3NativeSourcedMarkedEstimate G A u UV Pin J r L b c C) :
    PhysicalT3NativeSourcedPropagationOf G A u UV Pin bulk j r L b c :=
  physicalT3NativeSourcedPropagationOf_of_restartRows G A u UV Pin bulk j r L b c hX h0
    (physicalT3NativeSourcedRestartRows_of_markedEstimate G A u UV Pin J j hj r L b c C hEst)

end

/-- **Consumer (e).** The terminal clause of the estimate gives the terminal
readout bound of `physicalT3_nativeTerminalPrepared_sub_le_of_fixedSourceRows`
for every source in the disc: the active-mode terminal readout of the
finite-volume flow at `X` and at `0` differ by at most `B C s_J^{1/2}`. -/
theorem physicalT3_nativeTerminalPrepared_sub_le_of_markedEstimate
    (b' : ℕ) (H lo I : ℝ) (hlo : 0 < lo) :
    ∃ B ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (J : ℕ) (r L b c C : ℝ),
      0 ≤ C → PhysicalT3NativeSourcedMarkedEstimate G A u UV Pin J r L b c C →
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
  obtain ⟨R, hR, K, w, hbal, hread, hmass⟩ := hEst.2 X hX Iact
  exact h G A u J (UV 0) (UV X) Iact hm hShape hInv hz hSupport hLo C hC R K w hbal hread hmass

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach NNReal
open scoped Classical

/-- The field-occurrence order of the UV-row files (same instance as
`CommonSignedTreeTorusT3NativeSourceUVTaylorRowsUniformE.lean`). -/
local instance markedEstimateFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- STATEMENT (not proved here), selected member. **The sourced
finite-size estimate** `PhysicalT3NativeSourcedMarkedEstimate` for the native
trajectory of the selected member, with the finite-volume UV
polynomial and the two-slot inputs of `Packet8NativeTrajectoryAt.twoSlotHybrid`,
relevance loss `b = 2` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]), at every stop `J` with `lo ≤ N s_J`
(Lemma 5.36 [`lem:finite-size-source-kernels`]; eq. (5.42) [`eq:winding-pays-relevance`] "`N s_j` bounded below").

Quantifier order (`CoefficientRgStatementsCentralSectorC3.lean`):
the member data (`cap`, `aCap`, as in
`physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_allSupports_uniformE`),
then the rate `c`, the terminal constant `C` and `β₀`, all before the source
set `E`; the disc `(r, L)` after `E` and before `β`; the torus threshold `N₀`
after `β`. -/
@[expose] def PhysicalT3NativeSourcedMarkedEstimateStatement
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (support lo p : ℝ) : Prop :=
  ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
    s.val ≤ cap → b ≤ 1 →
    let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
    VacuumPlanarMemberOuterCap P.C field.val p →
    ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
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
      PhysicalT3NativeSourcedMarkedEstimate G Ach
        (PhysicalT2BulkHistory.state Ach T.compensated) UV Pin J r L 2 c C

end TiltedIsing.Impl.RG.Weak51

