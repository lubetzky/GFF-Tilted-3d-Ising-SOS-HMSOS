-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRestartable
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridOddDegree
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.PropFermionInput
import TiltedIsing.Impl.RG.GaussianPartialProjection
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Evenness and zero scalar part of the two-slot prepared input

Restartability input (a): the two-slot prepared input
`physicalT3HybridPreparedTwoSlot G A k V δ` (bulk readout of `V` plus phased
periodization of `δ`, restricted to the retained modes of shell `k`) is even and
has zero scalar part, whenever the raw source slot `δ` vanishes in odd degree.

* Every summand of both slots is a multiple of `ιMulti (n + 2)`, so the scalar
 part vanishes (degree at least `2`).
* The bulk slot vanishes in odd degree by the support condition of `JetKernel`
 (`JetKernel.symbol_eq_zero_of_not_even`).
* The source slot vanishes in odd degree `2i + 3` by the premise on `δ`; for the
 native source field difference this premise is `sourceFieldDifference_odd`.

The native consequence `twoSlotHybrid_pin_even_scalar` is unconditional, and
`physicalT3HybridRestartable_twoSlot_of_summablePreparedOrders` reduces
restartability of the selected member at `k ≠ 0` to the order summability alone.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Weak51

/-- A jet kernel's reduced symbol vanishes in odd degree (support condition). -/
theorem _root_.TiltedIsing.Impl.RG.JetKernel.symbol_eq_zero_of_not_even {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (n : ℕ)
    (hn : ¬ Even (n + 1)) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    K.symbol n α q = 0 := by
  unfold JetKernel.symbol
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : ∀ x : RGAnchoredPositionTuple n,
      K.value (n + 1) (fun i => (α i, m i)) x.val = 0 :=
    fun x => K.support _ _ (fun h => hn h.2.1) _
  simp [h0]

/-- One homogeneous summand `c • ιMulti (k + 2) v` with `c = 0` in odd degree is
even and scalar-free. -/
theorem grassmann_smul_iMulti_even_scalar {d : ℕ} (k : ℕ) (c : ℂ)
    (v : Fin (k + 2) → GeneratorSpace d) (hc : ¬ Even (k + 2) → c = 0) :
    GrassmannEven (c • ExteriorAlgebra.ιMulti ℂ (k + 2) v) ∧
      grassmannScalarPart d (c • ExteriorAlgebra.ιMulti ℂ (k + 2) v) = 0 := by
  have hmem : c • ExteriorAlgebra.ιMulti ℂ (k + 2) v ∈ ⋀[ℂ]^(k + 2) (GeneratorSpace d) :=
    Submodule.smul_mem _ c (ExteriorAlgebra.ιMulti_range ℂ (k + 2) ⟨v, rfl⟩)
  refine ⟨?_, grassmannScalarPart_eq_zero_of_mem_exteriorPower_pos _ hmem (by omega)⟩
  by_cases he : Even (k + 2)
  · exact grassmannEven_of_mem_exteriorPower he hmem
  · rw [hc he, zero_smul]
    intro s _
    simp

private theorem evenScalar_sum {d : ℕ} {ι : Type*} (S : Finset ι) (x : ι → Algebra d)
    (h : ∀ i ∈ S, GrassmannEven (x i) ∧ grassmannScalarPart d (x i) = 0) :
    GrassmannEven (∑ i ∈ S, x i) ∧ grassmannScalarPart d (∑ i ∈ S, x i) = 0 :=
  ⟨grassmannEven_sum S x fun i hi => (h i hi).1,
    grassmannScalarPart_finset_sum_eq_zero S x fun i hi => (h i hi).2⟩

private theorem evenScalar_map {n m : ℕ} (φ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    {x : Algebra n} (h : GrassmannEven x ∧ grassmannScalarPart n x = 0) :
    GrassmannEven (ExteriorAlgebra.map φ x) ∧
      grassmannScalarPart m (ExteriorAlgebra.map φ x) = 0 :=
  ⟨grassmannEven_exteriorMap φ h.1, by rw [grassmannScalarPart_exteriorMap, h.2]⟩

/-- The finite mode polynomial of a jet kernel is even and scalar-free. -/
theorem jetFiniteModePolynomial_even_scalar {M : Type*} [Fintype M] {d : ℕ}
    {p : Fin 2 → ℝ × ℝ} (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → GeneratorSpace d)
    (weight : ℕ → ℂ) (K : JetKernel p) :
    GrassmannEven (jetFiniteModePolynomial α q ψ weight K) ∧
      grassmannScalarPart d (jetFiniteModePolynomial α q ψ weight K) = 0 := by
  classical
  unfold jetFiniteModePolynomial
  refine evenScalar_sum _ _ fun n _ => evenScalar_sum _ _ fun a _ => ?_
  split_ifs
  · refine grassmann_smul_iMulti_even_scalar n _ _ fun hn => ?_
    rw [K.symbol_eq_zero_of_not_even (n + 1) hn, mul_zero]
  · refine ⟨fun s _ => by simp, ?_⟩
    rw [grassmannScalarPart_eq_zero_of_mem_exteriorPower_pos (k := 1) 0 (Submodule.zero_mem _)
      one_pos]

/-- The bulk readout of a jet kernel is even and scalar-free. -/
theorem GridModes.bulk_even_scalar {n : ℕ} {p : Fin 2 → ℝ × ℝ} (F : GridModes n) (j : ℕ)
    (K : JetKernel p) :
    GrassmannEven (F.bulk j K) ∧ grassmannScalarPart n (F.bulk j K) = 0 := by
  let _ := F.sites
  unfold GridModes.bulk
  exact evenScalar_map _ (jetFiniteModePolynomial_even_scalar _ _ _ _ K)

/-- The phased periodization of a raw kernel vanishing in odd degree `2i + 3` is
even and scalar-free. -/
theorem GridModes.periodizedSource_even_scalar {n : ℕ} (F : GridModes n) (j : ℕ) (δ : Raw)
    (hodd : ∀ (i : ℕ) (a : Fin (2 * i + 3) → JetLeg) (z : Fin (2 * i + 3) → ℤ × ℤ),
      δ (2 * i + 3) a z = 0) :
    GrassmannEven (F.periodizedSource j δ) ∧
      grassmannScalarPart n (F.periodizedSource j δ) = 0 := by
  unfold GridModes.periodizedSource
  refine evenScalar_map _ (evenScalar_sum _ _ fun k _ => evenScalar_sum _ _ fun a _ => ?_)
  refine grassmann_smul_iMulti_even_scalar k _ _ fun hk => ?_
  obtain ⟨i, hi⟩ : ∃ i, k + 2 = 2 * i + 3 := by
    obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.mp hk
    exact ⟨i - 1, by omega⟩
  have hδ : ∀ (b : Fin (k + 2) → JetLeg) (z : Fin (k + 2) → ℤ × ℤ), δ (k + 2) b z = 0 := by
    rw [hi]
    exact hodd i
  simp [hδ, finiteVolumeRelativePeriodization]

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData)

/-- **The two-slot prepared input is even and scalar-free** when its source slot
vanishes in odd degree. -/
theorem physicalT3HybridPreparedTwoSlot_even_scalar (k : ℕ)
    (V : JetKernel (physicalNativeShellChart A).shell.p) (δ : Raw)
    (hodd : ∀ (i : ℕ) (a : Fin (2 * i + 3) → JetLeg) (z : Fin (2 * i + 3) → ℤ × ℤ),
      δ (2 * i + 3) a z = 0) :
    GrassmannEven (physicalT3HybridPreparedTwoSlot G A k V δ) ∧
      grassmannScalarPart G.modes (physicalT3HybridPreparedTwoSlot G A k V δ) = 0 := by
  unfold physicalT3HybridPreparedTwoSlot
  refine evenScalar_map _ ?_
  have h1 := (physicalKernelGrid G A).bulk_even_scalar k V
  have h2 := (physicalKernelGrid G A).periodizedSource_even_scalar k δ hodd
  exact ⟨h1.1.add h2.1, by rw [map_add, h1.2, h2.2, add_zero]⟩

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **Restartability input (a), native.** The two-slot input `Pin k X` of the
selected member (background `sourceRGSourceFreeInput … k`, source slot
`sourceRGSourceFieldDifference … k X`) is even and scalar-free, at every shell
`k` and every source vector `X`. -/
theorem twoSlotPin_even_scalar (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (k : ℕ) (X : CoefficientRgFiniteSource E) :
    GrassmannEven (physicalT3HybridPreparedTwoSlot G (movingNativeChart T.outer) k
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k)
        (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField k X)) ∧
      grassmannScalarPart G.modes (physicalT3HybridPreparedTwoSlot G (movingNativeChart T.outer) k
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k)
        (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField k X)) = 0 :=
  physicalT3HybridPreparedTwoSlot_even_scalar G _ k _ _ (T.sourceFieldDifference_odd k X)

/-- **Restartability of the selected member at `k ≠ 0` from summable prepared
orders alone**: input (a) is discharged by `twoSlotPin_even_scalar`. -/
theorem physicalT3HybridRestartable_twoSlot_of_summablePreparedOrders
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart T.outer) false) j)
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (hk : k ≠ 0) (X : CoefficientRgFiniteSource E)
    (hSum : Summable (fun r => ‖physicalT3PreparedVacuumOrder G (movingNativeChart T.outer) u
      (physicalT3HybridPreparedTwoSlot G (movingNativeChart T.outer) k
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k)
        (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField k X)) k r‖)) :
    PhysicalT3HybridRestartable G (movingNativeChart T.outer) u UV
      (fun k X => physicalT3HybridPreparedTwoSlot G (movingNativeChart T.outer) k
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k)
        (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField k X)) k X :=
  physicalT3HybridRestartable_of_summablePreparedOrders G _ u UV _ k hk X
    (T.twoSlotPin_even_scalar G k X).1 (T.twoSlotPin_even_scalar G k X).2 hSum

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

