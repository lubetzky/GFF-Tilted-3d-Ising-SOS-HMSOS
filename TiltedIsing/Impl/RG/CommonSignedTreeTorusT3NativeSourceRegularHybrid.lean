-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularEarliestChange
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PeriodizedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import TiltedIsing.Impl.RG.DiracParityCovarianceChange
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # The hybrid sourced prefix of the regular native shells

Design (A) of the 18:30 note. The sourced bulk state entering shell `k` is a raw
kernel `W k X` (field legs at absolute coordinates, the sources absorbed at their
absolute positions), for instance
`sourceRGRawAdd (sourceRGSourceFreeInput … k).value (sourceRGSourceFieldDifference … k X)`.
Every raw kernel is accepted by the phased periodization
`GridModes.periodizedSource` on the physical grid `physicalKernelGrid G A`, which
sums each field leg over all period translates and keeps every other coordinate
fixed; `GridModes.source_eq_periodizedSource` identifies it with the sampled
source polynomial under summability alone. No translation covariance is used.

The hybrid `H k` of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] replaces the prepared interaction of torus
shell `k` by the retained part of this periodized bulk input, taken in the
contraction units of shell `k` exactly as the bulk step integrates it with
`T.shells k`, and integrates the torus shells `k, …, j`. Its endpoints are the
finite-volume signed order (`k = 0`) and the bulk shell term (`k = j + 1`).

Pairing checks (compiled below): (1) torus shell `j` and bulk shell `j` have
the same multiplier, with no index offset and the same factor `1 + z_j`
(`Packet8NativeTrajectoryAt.physicalTorusGridMatrix_eq_shells`, premise: the
stored ratios are `T.normalization.z`); (2) the slow projection inside
`GridModes.periodizedSource` contains the retained projection of shell `k`
and is absorbed by it (`physicalT3_projection_comp_slow`); (3) the torus
step and vacuum order factor through the prepared interaction, which carries
the kinetic subtraction once, and the hybrid slot adds none
(`physicalT3HybridOrderFrom_preparedOf_eq`). The two row statements below (the
sourced one-shell defect and the propagated increment) are STATED, not
proved; with them the consumer's regular-shell rows follow from
`physicalT3_regularShellTaylorRows_of_hybridIncrements`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance hybridVacuumRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance hybridVacuumSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The generator scale applied before regular shell `j`. -/
@[expose] def physicalT3HybridFieldScale : ℕ → ℂ
  | 0 => 1
  | j + 1 => (1 + KernelChart.z (u (j + 1)).1) ^ (-(1 / 2 : ℂ))

/-- The kinetic subtraction applied before regular shell `j`. -/
@[expose] def physicalT3HybridKinetic : ℕ → Matrix (Fin G.modes) (Fin G.modes) ℂ
  | 0 => 0
  | j + 1 => Matrix.diagonal fun i =>
    -KernelChart.z (u (j + 1)).1 * linearDispersion A.shell (G.grid i).1
      (physicalT3NativeMomentum G A i)

/-- The covariance of regular shell `j` on the physical grid. -/
@[expose] def physicalT3HybridCovariance : ℕ → Matrix (Fin G.modes) (Fin G.modes) ℂ
  | 0 => physicalTorusGridMatrix G A 0 (fun _ => (((u 0).1 0).1, 0))
  | j + 1 => physicalTorusGridMatrix G A (j + 1) (u (j + 1)).1

/-- One regular torus shell `j`, applied to an arbitrary incoming moment. -/
@[expose] def physicalT3HybridStep (j : ℕ) (Y : Algebra G.modes) : Algebra G.modes :=
  finiteVolumeShellMoment (physicalT3HybridCovariance G A u j) LinearMap.id
    (G.projection (physicalNativeShellChart A) (j + 1))
    (ExteriorAlgebra.map (diracScalarGeneratorMap (physicalT3HybridFieldScale A u j) id id)
      (Y * bilinearExp G.modes (physicalT3HybridKinetic G A u j)))

/-- The regular torus moments obtained from `Y` entering shell `k`:
the value at `i` is the moment entering shell `k + i`. -/
@[expose] def physicalT3HybridMomentFrom (k : ℕ) (Y : Algebra G.modes) : ℕ → Algebra G.modes
  | 0 => Y
  | i + 1 => physicalT3HybridStep G A u (k + i) (physicalT3HybridMomentFrom k Y i)

/-- The signed source-order-zero connected coefficients of shell `j`
applied to the moment `Y` entering it. -/
@[expose] def physicalT3HybridVacuumOrder (Y : Algebra G.modes) (j r : ℕ) : ℂ :=
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries
      (gaussianCovarianceFunctional
        (physicalT3HybridFieldScale A u j ^ 2 • physicalT3HybridCovariance G A u j))
      (finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y) +
        bilinearForm G.modes (physicalT3HybridKinetic G A u j))) r

/-- The prepared interaction of regular shell `j` built from a moment `Y`
entering it: the connected interaction of the normalized moment plus the
kinetic subtraction of shell `j`, in the contraction units of shell `j`.
This is the only place where the torus recursion adds the kinetic term. -/
@[expose] def physicalT3HybridPreparedOf (j : ℕ) (Y : Algebra G.modes) : Algebra G.modes :=
  ExteriorAlgebra.map (diracScalarGeneratorMap (physicalT3HybridFieldScale A u j) id id)
    (finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y) +
      bilinearForm G.modes (physicalT3HybridKinetic G A u j))

/-- One regular torus shell `k` integrated from a prepared interaction `P`
(contraction units of shell `k`, no further kinetic term or field scale). -/
@[expose] def physicalT3PreparedStep (k : ℕ) (P : Algebra G.modes) : Algebra G.modes :=
  finiteVolumeShellMoment (physicalT3HybridCovariance G A u k) LinearMap.id
    (G.projection (physicalNativeShellChart A) (k + 1)) (IsNilpotent.exp P)

/-- The order-`r` connected vacuum coefficient of shell `k` read from a
prepared interaction `P` with the unscaled covariance of shell `k`. -/
@[expose] def physicalT3PreparedVacuumOrder (P : Algebra G.modes) (k r : ℕ) : ℂ :=
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries
      (gaussianCovarianceFunctional (physicalT3HybridCovariance G A u k)) P) r

/-- The hybrid prepared input of regular shell `k`: the phased periodization of
the sourced raw bulk input `W` that the bulk recursion integrates with
`T.shells k`, restricted to the retained modes of shell `k`. It is taken in
the contraction units of shell `k` as it stands: nothing is added to it, so
the kinetic subtraction and the field division are exactly those contained
in the bulk input. -/
@[expose] def physicalT3HybridPrepared (k : ℕ) (W : Raw) : Algebra G.modes :=
  ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
    ((physicalKernelGrid G A).periodizedSource k W)

/-- The order-`r` vacuum coefficient of shell `j` when shell `k ≤ j` starts
from the prepared interaction `P` and shells `k+1, …, j` follow the torus
recursion. -/
@[expose] def physicalT3HybridOrderFrom (k : ℕ) (P : Algebra G.modes) (j r : ℕ) : ℂ :=
  if k = j then physicalT3PreparedVacuumOrder G A u P j r
  else physicalT3HybridVacuumOrder G A u
    (physicalT3HybridMomentFrom G A u (k + 1) (physicalT3PreparedStep G A u k P) (j - (k + 1)))
    j r

/-- The hybrid prefix for regular shell `j`, indexed by the first bulk-replaced
scale `k`. At `k = 0` it is the finite-volume signed order; for `1 ≤ k ≤ j` the
prepared interaction of torus shell `k` is the periodized sourced bulk input
`W k X` of bulk shell `k`, and shells `k, …, j` are integrated on the torus;
for `k > j` it is the bulk shell term. Each signed order is based at its own
zero-source value. -/
@[expose] def physicalT3NativeHybrid {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j k : ℕ) (X : CoefficientRgFiniteSource E) : ℂ :=
  if k = 0 then
    ∑' r, (physicalT3NativeRegularVacuumOrder G A u (UV X) j r -
      physicalT3NativeRegularVacuumOrder G A u (UV 0) j r)
  else if k ≤ j then
    ∑' r, (physicalT3HybridOrderFrom G A u k (physicalT3HybridPrepared G A k (W k X)) j r -
      physicalT3HybridOrderFrom G A u k (physicalT3HybridPrepared G A k (W k 0)) j r)
  else bulk X

/-- The public shell agrees with the regular recursion at every index. -/
theorem physicalT3RegularMoment_succ_eq_hybridStep (Z : Algebra G.modes) (j : ℕ) :
    physicalT3RegularMoment G A u Z (j + 1) =
      physicalT3HybridStep G A u j (physicalT3RegularMoment G A u Z j) := by
  rw [nativeRegularMoment_step]
  cases j <;> rfl

/-- The public vacuum order is that of the native regular moment. -/
theorem physicalT3NativeRegularVacuumOrder_eq_hybrid (Z : Algebra G.modes) (j r : ℕ) :
    physicalT3NativeRegularVacuumOrder G A u Z j r =
      physicalT3HybridVacuumOrder G A u (physicalT3RegularMoment G A u Z j) j r := by
  cases j <;> rfl

/-- Restarting the regular recursion from its own moment at `k` reproduces it. -/
theorem physicalT3RegularMoment_add_eq_hybridMomentFrom (Z : Algebra G.modes) (k i : ℕ) :
    physicalT3RegularMoment G A u Z (k + i) =
      physicalT3HybridMomentFrom G A u k (physicalT3RegularMoment G A u Z k) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← add_assoc, physicalT3RegularMoment_succ_eq_hybridStep, ih]
    rfl

theorem physicalT3NativeHybrid_zero {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (X : CoefficientRgFiniteSource E) :
    physicalT3NativeHybrid G A u UV W bulk j 0 X =
      ∑' r, (physicalT3NativeRegularVacuumOrder G A u (UV X) j r -
        physicalT3NativeRegularVacuumOrder G A u (UV 0) j r) := by
  simp [physicalT3NativeHybrid]

theorem physicalT3NativeHybrid_bulk {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (X : CoefficientRgFiniteSource E) :
    physicalT3NativeHybrid G A u UV W bulk j (j + 1) X = bulk X := by
  simp [physicalT3NativeHybrid]

/-- The hybrid's sampled form: on summable inputs the periodized prepared
input is the retained part of the sampled source polynomial of
`physicalKernelGrid G A` (`GridModes.source_eq_periodizedSource`). -/
theorem physicalT3HybridPrepared_eq_sampled (k : ℕ) (W : Raw)
    (hW : ∀ d (a : Fin (d + 2) → JetLeg), Summable (fun x => ‖W (d + 2) a x‖)) :
    physicalT3HybridPrepared G A k W =
      ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
        ((physicalKernelGrid G A).source k W) := by
  rw [physicalT3HybridPrepared, GridModes.source_eq_periodizedSource _ k W hW]

/-! ### Check (2): the slow modes of the periodization and the retained modes -/

/-- The retained modes of shell `k` (nonzero cutoff `χ_k`) are slow modes of
`physicalKernelGrid G A` (`|A q| ≤ 2 s_k`). The inclusion can be strict. -/
theorem physicalT3_retainedModes_subset_slow (k : ℕ) :
    coefficientRgRetainedCutoffModes (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist (physicalNativeShellChart A)) ∘ G.grid) ⊆
      (physicalKernelGrid G A).slow k :=
  coefficientRgRetainedCutoffModes_subset_adaptedActiveModes _ _ _

/-- The retained projection of shell `k` absorbs the slow projection used by
`GridModes.periodizedSource`. -/
theorem physicalT3_projection_comp_slow (k : ℕ) :
    (G.projection (physicalNativeShellChart A) k).comp
        (finiteVolumeActiveModeProjection ((physicalKernelGrid G A).slow k)) =
      G.projection (physicalNativeShellChart A) k :=
  finiteVolumeActiveModeProjection_comp _ _ (physicalT3_retainedModes_subset_slow G A k)

/-- The hybrid prepared input is the retained-mode projection of the
unprojected periodized polynomial; the slow projection inside
`GridModes.periodizedSource` drops out. -/
theorem physicalT3HybridPrepared_eq_retained (k : ℕ) (W : Raw) :
    physicalT3HybridPrepared G A k W =
      ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
        ((physicalKernelGrid G A).periodizedSource k W) := rfl

theorem physicalT3HybridPrepared_projection (k : ℕ) (W : Raw) :
    ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
        (physicalT3HybridPrepared G A k W) = physicalT3HybridPrepared G A k W := by
  rw [physicalT3HybridPrepared, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 2
  exact finiteVolumeActiveModeProjection_comp _ _ subset_rfl

/-! ### Check (3): the kinetic subtraction enters only through the prepared input -/

/-- The torus step factors through the prepared interaction: the moment
entering shell `k + 1` is the incoming augmentation times the Gaussian
integration of the prepared interaction, whose single kinetic term is that
of `physicalT3HybridPreparedOf`. -/
theorem physicalT3HybridStep_eq_smul_preparedStep (k : ℕ) (Y : Algebra G.modes)
    (hEven : GrassmannEven Y) (hY : grassmannScalarPart G.modes Y ≠ 0) :
    physicalT3HybridStep G A u k Y = grassmannScalarPart G.modes Y •
      physicalT3PreparedStep G A u k (physicalT3HybridPreparedOf G A u k Y) := by
  set m := grassmannScalarPart G.modes Y with hm
  set Wc := finiteVolumeConnectedInteraction (m⁻¹ • Y)
  set B := bilinearForm G.modes (physicalT3HybridKinetic G A u k)
  have hUnit : grassmannScalarPart G.modes (m⁻¹ • Y) = 1 := by
    rw [map_smul, smul_eq_mul, ← hm, inv_mul_cancel₀ hY]
  obtain ⟨hW, hExp⟩ := finiteVolume_exp_connectedInteraction _ (hEven.smul _) hUnit
  have hB : IsNilpotent B := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hWB : Commute Wc B := ((bilinearForm_even _).commute Wc).symm
  have hYExp : Y = m • IsNilpotent.exp Wc := by
    rw [hExp, smul_smul, mul_inv_cancel₀ hY, one_smul]
  have hprod : Y * bilinearExp G.modes (physicalT3HybridKinetic G A u k) =
      m • IsNilpotent.exp (Wc + B) := by
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, IsNilpotent.exp_add_of_commute hWB hW hB]
    conv_lhs => rw [hYExp]
    rw [smul_mul_assoc]
  unfold physicalT3HybridStep physicalT3PreparedStep physicalT3HybridPreparedOf
  rw [hprod, map_smul, IsNilpotent.map_exp (hWB.isNilpotent_add hW hB)]
  unfold finiteVolumeShellMoment
  rw [map_smul, map_smul]

/-- The torus vacuum order of shell `k` is the prepared vacuum order of the
prepared interaction, with the unscaled covariance of shell `k`. -/
theorem physicalT3HybridVacuumOrder_eq_prepared (Y : Algebra G.modes) (k r : ℕ) :
    physicalT3HybridVacuumOrder G A u Y k r =
      physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedOf G A u k Y) k r := by
  unfold physicalT3HybridVacuumOrder physicalT3PreparedVacuumOrder physicalT3HybridPreparedOf
  apply congrArg (fun f => firstSourceOrdinaryLogCoefficient f r)
  apply PowerSeries.ext
  intro n
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  congr 1
  rw [← map_pow]
  exact (LinearMap.congr_fun
    (gaussianCovarianceFunctional_scalar_change
      ((physicalT3HybridFieldScale A u k) ^ 2 • physicalT3HybridCovariance G A u k)
      (physicalT3HybridCovariance G A u k) (physicalT3HybridFieldScale A u k) rfl) _).symm

theorem physicalT3HybridVacuumOrder_smul (a : ℂ) (ha : a ≠ 0) (Y : Algebra G.modes) (j r : ℕ) :
    physicalT3HybridVacuumOrder G A u (a • Y) j r = physicalT3HybridVacuumOrder G A u Y j r := by
  unfold physicalT3HybridVacuumOrder
  rw [map_smul, smul_eq_mul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one]

theorem physicalT3HybridStep_smul (a : ℂ) (k : ℕ) (Y : Algebra G.modes) :
    physicalT3HybridStep G A u k (a • Y) = a • physicalT3HybridStep G A u k Y := by
  unfold physicalT3HybridStep finiteVolumeShellMoment
  rw [smul_mul_assoc, map_smul, map_smul, map_smul]

theorem physicalT3HybridMomentFrom_smul (a : ℂ) (k : ℕ) (Y : Algebra G.modes) (i : ℕ) :
    physicalT3HybridMomentFrom G A u k (a • Y) i = a • physicalT3HybridMomentFrom G A u k Y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change physicalT3HybridStep G A u (k + i) _ = _
    rw [ih, physicalT3HybridStep_smul]
    rfl

/-- Kinetic subtraction counted once: inserting into the hybrid slot of
shell `k` the actual prepared interaction of the torus moment entering
shell `k` (which contains the kinetic subtraction of shell `k` once)
reproduces the actual torus vacuum order of every later shell `j`. The
hybrid slot therefore receives a complete prepared input and adds no
kinetic term of its own. -/
theorem physicalT3HybridOrderFrom_preparedOf_eq (Z : Algebra G.modes) (k j r : ℕ) (hkj : k ≤ j)
    (hEven : GrassmannEven (physicalT3RegularMoment G A u Z k))
    (hY : grassmannScalarPart G.modes (physicalT3RegularMoment G A u Z k) ≠ 0) :
    physicalT3HybridOrderFrom G A u k
        (physicalT3HybridPreparedOf G A u k (physicalT3RegularMoment G A u Z k)) j r =
      physicalT3NativeRegularVacuumOrder G A u Z j r := by
  set Yk := physicalT3RegularMoment G A u Z k
  set m := grassmannScalarPart G.modes Yk
  unfold physicalT3HybridOrderFrom
  split_ifs with h
  · subst h
    rw [physicalT3NativeRegularVacuumOrder_eq_hybrid, physicalT3HybridVacuumOrder_eq_prepared]
  · have hlt : k + 1 ≤ j := Nat.lt_of_le_of_ne hkj h
    have hstep : physicalT3PreparedStep G A u k (physicalT3HybridPreparedOf G A u k Yk) =
        m⁻¹ • physicalT3RegularMoment G A u Z (k + 1) := by
      rw [physicalT3RegularMoment_succ_eq_hybridStep,
        physicalT3HybridStep_eq_smul_preparedStep G A u k Yk hEven hY, smul_smul,
        inv_mul_cancel₀ hY, one_smul]
    rw [hstep, physicalT3HybridMomentFrom_smul,
      ← physicalT3RegularMoment_add_eq_hybridMomentFrom, Nat.add_sub_cancel' hlt,
      physicalT3HybridVacuumOrder_smul G A u _ (inv_ne_zero hY),
      physicalT3NativeRegularVacuumOrder_eq_hybrid]

/-- At positive shells the hybrid's prepared interaction of the actual
moment is the actual prepared native input `physicalT3NativeRegularPrepared`,
the object paired with the bulk input in the zero-source chart comparison. -/
theorem physicalT3HybridPreparedOf_succ_eq_nativePrepared (UV : Algebra G.modes) (j : ℕ) :
    physicalT3HybridPreparedOf G A u (j + 1) (physicalT3RegularMoment G A u UV (j + 1)) =
      physicalT3NativeRegularPrepared G A u UV (j + 1) := rfl

/-- STATEMENT (not proved here). The sourced one-shell defect at shell `j`:
the torus integration of shell `j` from the periodized sourced bulk input
of bulk shell `j` as prepared interaction (or, at `j = 0`, from the
finite-volume UV moment) differs from the bulk
shell term by Taylor rows with the finite-size factor of shell `j`. This is
the sourced analogue of `lastMode_physicalSampledShell_sub_bulkStep_winding_le`. -/
@[expose] def PhysicalT3NativeSourcedShellDefect {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (r L c : ℝ) : Prop :=
  let H := physicalT3NativeHybrid G A u UV W bulk j
  let s := infraredScale (physicalNativeShellChart A).shell
  let N : ℝ := (T.scale : ℕ)
  Nonempty (HmsosSampledScalarTaylorRows E r L
    ((2 : ℝ) ^ (-(j : ℝ) / 2) * Real.exp (-c * Real.sqrt (N * s j)))
    (fun X => H j X - H (j + 1) X))

/-- STATEMENT (not proved here). Propagation: for `k < j`, replacing the
prepared interaction of torus shell `k` (finite-volume UV moment if `k = 0`;
otherwise the periodized bulk input of bulk shell `k`) by the periodized bulk
input of bulk shell `k + 1` as prepared interaction of torus shell `k + 1` changes the shell-`j` signed
order by rows paying the shell-`k` finite-size factor and at most
`2^{b(j-k)}` for the Taylor gain the earliest difference lacks. -/
@[expose] def PhysicalT3NativeSourcedPropagation {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (r L b c : ℝ) : Prop :=
  let H := physicalT3NativeHybrid G A u UV W bulk j
  let s := infraredScale (physicalNativeShellChart A).shell
  let N : ℝ := (T.scale : ℕ)
  ∀ k < j, Nonempty (HmsosSampledScalarTaylorRows E r L
    ((2 : ℝ) ^ (b * ((j - k : ℕ) : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) *
      Real.exp (-c * Real.sqrt (N * s k)))
    (fun X => H k X - H (k + 1) X))

/-- STATEMENT (not proved here), item (b). The finite-size part of the
terminal mixed kernel (`eq:finite-mixed-source-kernel` at `j = J`, f = 2, 4):
at fixed sources `X`, the source-dependent part of the incoming finite-volume
connected interaction at the stop `J`, minus the source-dependent part of the
periodized sourced bulk input `W J` taken back from the contraction units of
shell `J` to the moment units (the inverse field scale of shell `J`), has fermion position rows on every active set `E` in the
form read by `physicalT3_nativeTerminalPrepared_sub_le_of_fixedSourceRows`,
with mass `C s_J^{1/2 - f/2}`. The bulk part has such rows by
`runningSourceFixedRow_periodizedTerminalMass_le_of_wordGrowth`. -/
@[expose] def PhysicalT3NativeSourcedTerminalDefect {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw) (J : ℕ) (X : CoefficientRgFiniteSource E)
    (C : ℝ) : Prop :=
  let s := infraredScale (physicalNativeShellChart A).shell J
  let Γ := torusFirstStepModePeriodLattice T
  let D := physicalNativeShellChart A
  let U (Y : Algebra G.modes) :=
    finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y)
  let fin := U (physicalT3RegularMoment G A u (UV X) J) -
    U (physicalT3RegularMoment G A u (UV 0) J)
  let hyb := ExteriorAlgebra.map
    (diracScalarGeneratorMap (physicalT3HybridFieldScale A u J)⁻¹ id id)
    (physicalT3HybridPrepared G A J (W J X) - physicalT3HybridPrepared G A J (W J 0))
  ∀ {m : ℕ} (I : Fin (m + 2) ↪ Fin G.modes),
    ∃ (R : Fin (m + 2) → Type) (_ : ∀ k, Fintype (R k)) (K : ∀ k, R k → ℂ)
      (w : ∀ k, R k → Fin (2 * (k.val + 1)) →
        JetLeg × (HexCoord ⧸ torusFirstStepModePeriodLattice T)),
      let ψ k i j := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
        (finiteVolumeBBFGridField Γ G.grid) (w k i j).1.1 (w k i j).1.2 (w k i j).2
      let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
      (∀ k i, InfraredBalancedLabels (fun j => (w k i j).1.1)) ∧
      project (fin - hyb) =
        project (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ k i)) ∧
      ∀ k, (∑ i, s ^ jetWordOrder (fun j => (w k i j).1) * ‖K k i‖) ≤
        C * s ^ (1 / 2 - (k.val + 1 : ℝ))

end

/-- The consumer's regular-shell rows from the sourced one-shell defect and
the propagation statement. The constant precedes the chart, torus, shell,
support and rows (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], `eq:winding-pays-relevance`). -/
theorem physicalT3_regularShellTaylorRows_of_sourcedDefect_of_propagation
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) (j : ℕ)
        {E : Finset CoefficientRgEdge} (r L : ℝ) (_hr : 0 ≤ r) (_hL : 0 ≤ L)
        (_hdisc : (E.card : ℝ) * L * r ≤ 1 / 2)
        (UV : CoefficientRgFiniteSource E → Algebra G.modes)
        (W : ℕ → CoefficientRgFiniteSource E → Raw)
        (bulk : CoefficientRgFiniteSource E → ℂ),
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        let order X := physicalT3NativeRegularVacuumOrder G A u (UV X) j
        lo ≤ N * s j →
        PhysicalT3NativeSourcedShellDefect G A u UV W bulk j r L c →
        PhysicalT3NativeSourcedPropagation G A u UV W bulk j r L b c →
        Nonempty (HmsosSampledScalarTaylorRows E r (max C 1 * L)
          (dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) j)
          (fun X => ∑' k, (order X k - order 0 k) - bulk X)) := by
  obtain ⟨C, hC, h⟩ := physicalT3_regularShellTaylorRows_of_hybridIncrements lo b c c' hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T G u j E r L hr hL hdisc UV W bulk s N order hsize hdef hprop
  refine h A T j r L hr hL hdisc _ (physicalT3NativeHybrid G A u UV W bulk j) hsize
    (fun X _ => ?_) (fun k hk => ?_)
  · rw [physicalT3NativeHybrid_zero, physicalT3NativeHybrid_bulk]
  · rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact hprop k hk
    · have e : (2 : ℝ) ^ (b * ((k - k : ℕ) : ℝ)) = 1 := by simp
      obtain ⟨R⟩ := hdef
      exact ⟨⟨R.coefficient, fun m e' => (R.bound m e').trans_eq (by rw [e, one_mul]),
        R.expansion⟩⟩

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The sourced bulk state of the native trajectory entering shell `k`, as a
raw kernel with the sources at their absolute positions: the prescribed
source-free input plus the source-dependent field difference. This is the
`W` of `physicalT3NativeHybrid` for the native route, with
`bulk := T.shellSource j`. -/
@[expose] noncomputable def hybridField (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (k : ℕ) (X : CoefficientRgFiniteSource E) : Raw :=
  sourceRGRawAdd
    (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k).value
    (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField k X)

/-- The bulk shell term is the source-only increment of this state's step. -/
theorem shellSource_eq_hybridField (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (j : ℕ) (X : CoefficientRgFiniteSource E) :
    T.shellSource j X = sourceRGSourceOnlyIncrement (sourceRGPairing T.native T.shells j)
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j X) :=
  rfl

/-! ### Check (1): index and normalization pairing against `T.shells` -/

/-- Cumulative normalizations agree when the ratios agree at positive
indices through `j` (the ratio at index `0` is never read). -/
theorem cumulativeNormalization_eq_of_ratios (z' : ℕ → ℂ) (z : ℕ → ℝ) (j : ℕ)
    (hz : ∀ k, 0 < k → k ≤ j → z' k = (z k : ℂ)) :
    ∀ i ≤ j, criticalComplexCumulativeNormalization z' i =
      (criticalCumulativeNormalization z i : ℂ) := by
  intro i hi
  induction i with
  | zero => simp [criticalComplexCumulativeNormalization, criticalCumulativeNormalization]
  | succ i ih =>
    rw [criticalComplexCumulativeNormalization, criticalCumulativeNormalization,
      ih (Nat.le_of_succ_le hi), hz (i + 1) (Nat.succ_pos i) hi]
    push_cast
    ring

/-- Bulk shell `j` of the native trajectory (`T.shells`, built on
`criticalHalfCutoff T.native` with the exceptional matching shell at `0`) is
the torus multiplier family `criticalComplexShells T.native` at the SAME index
`j`, with the same factor `1 + z_j` and the cumulative normalization
`Z_{j-1}`, as soon as the ratios agree with `T.normalization.z` at the
positive indices through `j`. No index offset. -/
theorem shells_eq_criticalComplexShells (T : Packet8NativeTrajectoryAt hb hx w d)
    (z' : ℕ → ℂ) (j : ℕ) (hzj : z' j = (T.normalization.z j : ℂ))
    (hz : ∀ k, 0 < k → k < j → z' k = (T.normalization.z k : ℂ)) :
    T.shells j = criticalComplexShells T.native z' false j := by
  rw [shells, criticalCausalShells_eq_outer _ _ _ T.normalization.z_zero T.normalization.Z_zero]
  funext w'
  unfold criticalComplexShells
  have hZ : criticalComplexCumulativeNormalization z' (j - 1) =
      ((T.normalization.Z (j - 1) : ℝ) : ℂ) :=
    cumulativeNormalization_eq_of_ratios z' T.normalization.z (j - 1)
      (fun k hk hkj => hz k hk (by omega)) (j - 1) le_rfl
  rw [hZ, hzj]

/-- The torus covariance of regular shell `j` on the physical grid is the
grid covariance of bulk shell `j` of the native trajectory: torus index `j`
is paired with bulk index `j`, with the same `1 + z_j`, as soon as the
history's ratios are `T.normalization.z`. -/
theorem physicalTorusGridMatrix_eq_shells (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (hzj : physicalShellRatio h j = (T.normalization.z j : ℂ))
    (hz : ∀ k, 0 < k → k < j → physicalShellRatio h k = (T.normalization.z k : ℂ)) :
    physicalTorusGridMatrix G (movingNativeChart T.outer) j h =
      finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice S)
        (G.flavorTwist (movingNativeChart T.outer)) G.grid (T.shells j) := by
  rw [physicalTorusGridMatrix_eq_grid, T.shells_eq_criticalComplexShells _ j hzj hz]
  rfl

/-- At shell `0` the hybrid's torus covariance is the grid covariance of the
exceptional matching shell `T.shells 0`, with no premise. -/
theorem hybridCovariance_zero_eq_shells (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart T.outer) false) j) :
    physicalT3HybridCovariance G (movingNativeChart T.outer) u 0 =
      finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice S)
        (G.flavorTwist (movingNativeChart T.outer)) G.grid (T.shells 0) :=
  T.physicalTorusGridMatrix_eq_shells G 0 _
    (by simp [physicalShellRatio, T.normalization.z_zero]) (fun k hk hk0 => absurd hk0 (by omega))

/-- At a positive shell the hybrid's torus covariance is the grid covariance
of bulk shell `j + 1`, given the stored ratios. -/
theorem hybridCovariance_succ_eq_shells (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart T.outer) false) j) (j : ℕ)
    (hz : ∀ k, 0 < k → k ≤ j + 1 →
      physicalShellRatio (u (j + 1)).1 k = (T.normalization.z k : ℂ)) :
    physicalT3HybridCovariance G (movingNativeChart T.outer) u (j + 1) =
      finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice S)
        (G.flavorTwist (movingNativeChart T.outer)) G.grid (T.shells (j + 1)) :=
  T.physicalTorusGridMatrix_eq_shells G (j + 1) _ (hz _ (Nat.succ_pos j) le_rfl)
    (fun k hk hkj => hz k hk hkj.le)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

