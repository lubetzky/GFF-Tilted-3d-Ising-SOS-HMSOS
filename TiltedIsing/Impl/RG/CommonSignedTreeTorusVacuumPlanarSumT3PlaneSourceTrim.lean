-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneShell
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import Mathlib.Tactic

/-! # Finite source-localization rows at a prepared plane child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The input tuple and the two Taylor interpolation indices and
sampling displacement, in the order of the native source remainder. -/
abbrev PhysicalT3PlaneSourceSample :=
  (Fin 2 → Pt) × (Fin 2 × (Fin 2 × Pt))

/-- A finite window of the actual source-localized Taylor rows. -/
abbrev PhysicalT3PlaneSourceCutoff := Finset PhysicalT3PlaneSourceSample

private abbrev BilinearRows :=
  (Fin 2 → Fin 4) → (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → PhysicalT3PlaneRows

/-- Truncate the sampling sum before performing the native bilinear
alternation. The carry and each Taylor interpolation are counted once. -/
@[expose] noncomputable def physicalT3PlaneSourceBilinearRemainder
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneSourceCutoff)
    (K : SourceBilinearKernel) : SourceBilinearKernel :=
  sourceBilinearAlternating fun a m x =>
    (if m = fun _ => JetMultiIndex.zero then 0 else K a m x) +
      ∑ j : F, let i := j.val
        if (sourceBilinearUnit i.2.1 i.2.2.1,
          sourceBilinearSample i.1 i.2.1 i.2.2.2) = (m, x)
        then K a (fun _ => JetMultiIndex.zero) i.1 *
          @sourceBilinearRow D.sampler D.shell k i.1 i.2.1 i.2.2.1 i.2.2.2
        else 0

private noncomputable def physicalT3PlaneSourceBilinearRows
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneSourceCutoff)
    (R : BilinearRows) : BilinearRows :=
  fun a m x => PhysicalT3PlaneRows.bind fun π : Equiv.Perm (Fin 2) =>
    let b := a ∘ π
    let l := m ∘ π
    let y := x ∘ π
    let carried := if l = fun _ => JetMultiIndex.zero then PhysicalT3PlaneRows.empty else R b l y
    let sampled := PhysicalT3PlaneRows.bind fun i : F =>
      if (sourceBilinearUnit i.val.2.1 i.val.2.2.1,
          sourceBilinearSample i.val.1 i.val.2.1 i.val.2.2.2) = (l, y)
      then (R b (fun _ => JetMultiIndex.zero) i.val.1).scale
        (@sourceBilinearRow D.sampler D.shell k i.val.1 i.val.2.1 i.val.2.2.1 i.val.2.2.2)
      else PhysicalT3PlaneRows.empty
    (carried.add sampled).scale ((2 : ℕ).factorial : ℂ)⁻¹ |>.scale (Equiv.Perm.sign π : ℂ)

private theorem physicalT3PlaneSourceBilinearRows_total
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneSourceCutoff)
    (R : BilinearRows) (K : SourceBilinearKernel)
    (h : ∀ a m x, (R a m x).total = K a m x) (a m x) :
    (physicalT3PlaneSourceBilinearRows D k F R a m x).total =
      physicalT3PlaneSourceBilinearRemainder D k F K a m x := by
  unfold physicalT3PlaneSourceBilinearRows physicalT3PlaneSourceBilinearRemainder
    sourceBilinearAlternating jetKernelOneStepAlternating
  simp only [PhysicalT3PlaneRows.total_bind, PhysicalT3PlaneRows.total_scale,
    PhysicalT3PlaneRows.total_add, Finset.mul_sum, Function.comp_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm]
  congr 1
  congr 1
  congr 1
  · change (if m ∘ π = fun _ => JetMultiIndex.zero then PhysicalT3PlaneRows.empty
      else R (a ∘ π) (m ∘ π) (x ∘ π)).total =
        if m ∘ π = fun _ => JetMultiIndex.zero then 0 else K (a ∘ π) (m ∘ π) (x ∘ π)
    split <;> simp only [PhysicalT3PlaneRows.total_empty, h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    let hit := (sourceBilinearUnit i.val.2.1 i.val.2.2.1,
      sourceBilinearSample i.val.1 i.val.2.1 i.val.2.2.2) = (m ∘ π, x ∘ π)
    let c := @sourceBilinearRow D.sampler D.shell k i.val.1 i.val.2.1 i.val.2.2.1 i.val.2.2.2
    change (if hit then (R (a ∘ π) (fun _ => JetMultiIndex.zero) i.val.1).scale c
      else PhysicalT3PlaneRows.empty).total =
        if hit then K (a ∘ π) (fun _ => JetMultiIndex.zero) i.val.1 * c else 0
    split <;> simp only [PhysicalT3PlaneRows.total_scale, PhysicalT3PlaneRows.total_empty,
      h, mul_comm]

/-- The finite version of `KernelChart.sourceR`. At degree two the two
native carry terms cancel before the bilinear substitution. -/
@[expose] noncomputable def physicalT3PlaneSourceTrim
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneSourceCutoff)
    (e : CoefficientRgEdge) (K : Raw) : Raw :=
  fun n α x => if h : n = 2 then
    liftBilinear e (physicalT3PlaneSourceBilinearRemainder D k F (bilinear e K))
      2 (h ▸ α) (h ▸ x)
  else K n α x

/-- Source anchoring changes the reported positions of the queried
coefficient while keeping the original plane tuple in each lower row. -/
noncomputable def physicalT3PlaneSourceTrimRows
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneSourceCutoff)
    (e : CoefficientRgEdge)
    (R : (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → PhysicalT3PlaneRows) :
    (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → PhysicalT3PlaneRows :=
  fun n α x => if h : n = 2 then
    let a : Fin 2 → JetLeg := h ▸ α
    let y : Fin 2 → Pt := h ▸ x
    physicalT3PlaneSourceBilinearRows D k F
      (fun b m z => R 2 (fun i => (b i, m i)) (fun i => z i + anchor e))
      (fun i => (a i).1) (fun i => (a i).2) (fun i => y i - anchor e)
  else R n α x

/-- The source trim is a finite, signed transport of individual lower
rows at the same allocation. -/
theorem physicalT3PlaneSourceTrimRows_total_of_childTotals
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneSourceCutoff)
    (e : CoefficientRgEdge)
    (R : (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → PhysicalT3PlaneRows)
    (K : Raw) (h : ∀ n a x, (R n a x).total = K n a x) (n a x) :
    (physicalT3PlaneSourceTrimRows D k F e R n a x).total =
      physicalT3PlaneSourceTrim D k F e K n a x := by
  unfold physicalT3PlaneSourceTrimRows physicalT3PlaneSourceTrim
  split
  · rw [physicalT3PlaneSourceBilinearRows_total D k F _ (bilinear e K) (fun b m z => h ..)]
    simp only [liftBilinear, sourceRGRawSector, dite_true]
  · exact h ..

end TiltedIsing.Impl.RG.Packet3
