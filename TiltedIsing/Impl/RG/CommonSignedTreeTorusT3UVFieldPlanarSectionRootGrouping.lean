-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionAbsorbedWord
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionUnaryOrder

/-! # Restore the original tagged root addresses after section absorption -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

private theorem uvFieldPlanarTaggedColor_one
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum 1) (U : ℕ → Raw) (k n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3NativeUVPlanarTaggedColor g d U k n a x =
      sourceRGRawColorContraction g 1 d (fun _ => U k) n a x := by
  unfold physicalT3NativeUVPlanarTaggedColor
  rw [Finset.sum_eq_single_of_mem (fun _ => Fin.last k)]
  · rfl
  · simp
  · intro z hz hne
    exfalso
    apply hne
    have h := (Finset.mem_filter.mp hz).2
    rw [Fin.sum_univ_one] at h
    funext j
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    rw [hj]
    exact Fin.ext h

/-- On a bounded child section, the one-input order contains the carry once
and all the proper self-contractions. Higher orders retain the original
branching factorial and color datum. The equality is at the ordered
receiving word, before the chart gauge and the Fourier readout. -/
theorem uvFieldPlanarTaggedRoot_tsum_eq_correctionOrders_of_cutoff
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : ℕ → Raw)
    (k cut n : ℕ) (he : Even (n+2)) (hn : n+2 ≤ 2*cut)
    (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Pt)
    (hCut : ∀ m (α : Fin m → JetLeg) z, 2*cut < m → U k m α z = 0)
    (hAlt : jetKernelOneStepAlternating (U k (n+2)) a x = U k (n+2) a x)
    (hRoot : Summable (fun i : OrderedFieldRoot =>
      physicalT3NativeUVPlanarTaggedRoot g U k i (n+2) a x)) :
    (∑' i : OrderedFieldRoot, physicalT3NativeUVPlanarTaggedRoot g U k i (n+2) a x) =
      (∑' d : JetKernelOneStepColorDatum 1,
        physicalT3NativeUVPlanarTaggedColor g d U k (n+2) a x) +
      ∑' r : ℕ, ((r+2).factorial : ℂ)⁻¹ *
        ∑' d : JetKernelOneStepColorDatum (r+2),
          physicalT3NativeUVPlanarTaggedColor g d U k (n+2) a x := by
  rw [orderedFieldRoot_tsum_split _ hRoot]
  have hUnary := vacuumPlanarSpatial_correctionOrderRaw_zero_eq_carry_add_self_of_cutoff
    g (fun _ => U k) [] cut n he hn a x (fun m α z => hCut m α z) hAlt
  simp only [vacuumPlanarSpatial_correctionOrderRaw, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, correctionAllocate_one] at hUnary
  simp only [physicalT3NativeUVPlanarTaggedRoot, uvFieldPlanarTaggedColor_one,
    tsum_mul_left, hUnary]

end TiltedIsing.Impl.RG.Packet3
