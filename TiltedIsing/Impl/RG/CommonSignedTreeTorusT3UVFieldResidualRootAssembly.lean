-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldZeroOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots

/-! # Group the pure compensator field by the original connected orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

/-- A contracted one-input root cannot retain a positive word from a
quadratic child. This uses the actual self address and its positive
pair count, including all colour masks. -/
theorem physicalT3_uvPlanarTaggedSelf_zero_of_quadratic
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : ℕ → Raw)
    (hU : ∀ n a x, n ≠ 2 → U 0 n a x = 0)
    (d : JetKernelOneStepCanonicalSelfIndex) :
    physicalT3NativeUVPlanarTaggedColor g d.datum U 0 = 0 := by
  have hDegree : d.datum.degree 0 + 2 ≠ 2 := by
    have h := d.datum.total_degree
    rw [Fin.sum_univ_one] at h
    have hPairs := d.pairs_pos
    have hExt : 2 ≤ d.datum.external := d.datum.nonconstant
    omega
  have hLength (i : Fin 1) : (d.datum.family.words i).length ≠ 2 := by
    rw [d.datum.length, Subsingleton.elim i 0]
    exact hDegree
  funext n a x
  unfold physicalT3NativeUVPlanarTaggedColor
  refine Finset.sum_eq_zero fun z _ => ?_
  have hz (j : Fin 1) : (z j).val = 0 := Nat.lt_one_iff.mp (z j).isLt
  have hMask :
      sourceRGRawMaskedInput d.datum.family d.datum.mask (fun j => U (z j).val) =
      fun _ _ _ => 0 := by
    funext i α y
    simp only [sourceRGRawMaskedInput, hz, hU _ _ _ (hLength i), ite_self]
  unfold sourceRGRawColorContraction
  rw [hMask]
  simp [sourceRGRawSector, jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
    jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, jetKernelOneStepInputProduct]

/-- Regroup a summable primitive-zero field on its original root addresses.
The one-input term is the uncontracted quadratic. The connected orders
starting at two carry their own factorial, with the self branch zero. -/
theorem physicalT3_uvPlanarTaggedRoot_zero_tsum_of_quadratic
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : ℕ → Raw)
    (hU : ∀ n a x, n ≠ 2 → U 0 n a x = 0)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let f (i : OrderedFieldRoot) := physicalT3NativeUVPlanarTaggedRoot g U 0 i n a x
    Summable f →
    (∑' i, f i) = U 0 n a x + ∑' r : ℕ, ((r+2).factorial : ℂ)⁻¹ *
      ∑' d : JetKernelOneStepColorDatum (r+2), physicalT3NativeUVPlanarTaggedColor g d U 0 n a x := by
  intro f hf
  have hSelf (j : JetKernelOneStepCanonicalSelfIndex) : f (.inr (.inl j)) = 0 := by
    change physicalT3NativeUVPlanarTaggedColor g j.datum U 0 n a x = 0
    rw [physicalT3_uvPlanarTaggedSelf_zero_of_quadratic g U hU j]
    rfl
  have hBranch (r : ℕ) :
      (∑' d : JetKernelOneStepColorDatum (r+2), f (.inr (.inr ⟨r,d⟩))) =
        ((r+2).factorial : ℂ)⁻¹ *
          ∑' d : JetKernelOneStepColorDatum (r+2), physicalT3NativeUVPlanarTaggedColor g d U 0 n a x :=
    tsum_mul_left
  rw [orderedFieldRoot_tsum_split f hf]
  simp only [hSelf, tsum_zero, add_zero, hBranch]
  rfl

end TiltedIsing.Impl.RG.Packet3
