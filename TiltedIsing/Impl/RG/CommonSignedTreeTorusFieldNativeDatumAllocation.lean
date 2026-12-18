-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeAllocatedMass
import Mathlib.Tactic

/-! # Sum the native allocations on the relative emitted carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- Writing a source word as a tuple preserves the factorial weight of
every allocation, including the allocation of both marks to one child. -/
theorem emittedNative_allocationFactor_ofFn {m r : ℕ} (v : Fin m → CoefficientRgEdge)
    (owner : Fin m → Fin (r+1)) :
    sourceAllocationFactor (fun j : Fin (List.ofFn v).length =>
      owner (Fin.cast List.length_ofFn j)) = sourceAllocationFactor owner := by
  unfold sourceAllocationFactor
  have hm : (List.ofFn v).length = m := List.length_ofFn
  rw [show ((List.ofFn v).length.factorial : ℝ) = (m.factorial : ℝ) by rw [hm]]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  let e : {j : Fin (List.ofFn v).length // owner (Fin.cast hm j) = i} ≃
      {j : Fin m // owner j = i} :=
    { toFun := fun j => ⟨Fin.cast hm j.val, j.property⟩
      invFun := fun j => ⟨Fin.cast hm.symm j.val, by simpa using j.property⟩
      left_inv := fun j => Subtype.ext (by simp)
      right_inv := fun j => Subtype.ext (by simp) }
  rw [Fintype.card_congr e]

/-- The weighted native datum envelope is exactly the sum of the
relative rows of the labelled allocations with their two factorials. -/
theorem emittedNative_allocatedEnvelope_eq_relativeRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (pin : Fin d.external)
    (typ : Fin m → Fin 3) (κ s : ℝ) (z : CorrectionRetainedWord pin m) :
    let w := List.ofFn fun j => (selectedPatchFourierCoord (z.2 j), typ j)
    correctionRetainedWordWeight κ s z * vacuumPlanarAllocatedCorrectionEnvelope g d U
      w d.external (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) =
      ((r+1).factorial : ℝ)⁻¹ * ∑ owner : Fin m → Fin (r+1),
        sourceAllocationFactor owner * emittedNativeAllocatedDatumRow g U d pin typ owner κ s z := by
  intro w
  let v (j : Fin m) := (selectedPatchFourierCoord (z.2 j), typ j)
  let E : (Fin m → Fin (r+1)) ≃ (Fin w.length → Fin (r+1)) :=
    Equiv.arrowCongr (finCongr List.length_ofFn.symm) (Equiv.refl _)
  rw [emittedNative_allocatedEnvelope_eq_counted]
  rw [← E.sum_comp]
  rw [mul_left_comm, Finset.mul_sum]
  apply congrArg (((r+1).factorial : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro owner _
  have he : E owner = fun j => owner (Fin.cast List.length_ofFn j) := by
    funext j
    rfl
  rw [he, emittedNative_allocationFactor_ofFn v]
  unfold emittedNativeAllocatedDatumRow
  have hSub (i : Fin (r+1)) :
      subword w (fun j => owner (Fin.cast List.length_ofFn j)) i =
        sourceAllocatedDirections owner v i := emittedNative_subword_ofFn v owner i
  have hU : (fun i => U (subword w (fun j => owner (Fin.cast List.length_ofFn j)) i)) =
      fun i => U (sourceAllocatedDirections owner v i) :=
    funext fun i => congrArg U (hSub i)
  rw [hU]
  exact mul_left_comm _ _ _

/-- Sum a datum in all relative output and source positions after
summing the finite source allocation. -/
theorem emittedNative_allocatedEnvelope_mass_eq_sum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (pin : Fin d.external)
    (typ : Fin m → Fin 3) (κ s : ℝ)
    (h : ∀ owner : Fin m → Fin (r+1), Summable
      (emittedNativeAllocatedDatumRow g U d pin typ owner κ s)) :
    let row (z : CorrectionRetainedWord pin m) :=
      let w := List.ofFn fun j => (selectedPatchFourierCoord (z.2 j), typ j)
      correctionRetainedWordWeight κ s z * vacuumPlanarAllocatedCorrectionEnvelope g d U
        w d.external (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
    Summable row ∧ (∑' z, row z) =
      ((r+1).factorial : ℝ)⁻¹ * ∑ owner : Fin m → Fin (r+1),
        sourceAllocationFactor owner * ∑' z, emittedNativeAllocatedDatumRow g U d pin typ owner κ s z := by
  intro row
  have he := funext (emittedNative_allocatedEnvelope_eq_relativeRows g U d pin typ κ s)
  change row = _ at he
  rw [he]
  have hS (owner : Fin m → Fin (r+1)) :=
    (h owner).mul_left (sourceAllocationFactor owner)
  refine ⟨(summable_sum (s := Finset.univ) (fun o _ => hS o)).mul_left _, ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun o _ => hS o)]
  simp_rw [tsum_mul_left]

end TiltedIsing.Impl.RG.Packet3

