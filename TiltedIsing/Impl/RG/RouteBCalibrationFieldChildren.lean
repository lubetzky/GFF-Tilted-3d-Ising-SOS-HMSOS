-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedJointContractionMass
import TiltedIsing.Impl.RG.RouteBCalibrationAllocationExchange
import all TiltedIsing.Impl.RG.RouteBProjectedJointContractionMass

/-! # Joint signed read at one field datum -/

public section

namespace TiltedIsing.Impl.RG

/-- The complete occurrence mass gives both the absolute outgoing spatial sum
and the equality obtained by commuting the independently summed children
with the signed colour contraction. -/
theorem sourceRGRawColorContraction_joint_read_of_childMajorant
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {I : Fin (r + 1) → Type*} (V : (i : Fin (r + 1)) → I i → SourceRGRawKernel)
    (hChild : ∀ i (a : Fin (d.family.words i).length → JetLeg) x,
      Summable (fun u => ‖V i u (d.family.words i).length a x‖))
    (hMass : Summable (fun z : (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
        ((i : Fin (r + 1)) → I i) =>
      jetKernelOneStepCompleteMajorant (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (fun i => V i (z.2 i)))
        (Real.sqrt (cΓ * s)) (fun _ _ => 1) z.1))
    (a : Fin d.external → JetLeg) :
    let F (u : (i : Fin (r + 1)) → I i) :=
      sourceRGRawColorContraction g (r + 1) d (fun i => V i (u i)) d.external a
    Summable (fun z : (Fin d.external → ℤ × ℤ) × ((i : Fin (r + 1)) → I i) => ‖F z.2 z.1‖) ∧
      ∀ x, (∑' u, F u x) = sourceRGRawColorContraction g (r + 1) d
        (fun i n b y => ∑' u, V i u n b y) d.external a x := by
  intro F
  let Y := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
  let J := (i : Fin (r + 1)) → I i
  have hReordered := hMass.comp_injective (Equiv.prodComm J Y).injective
  refine ⟨?_, fun x => ?_⟩
  · exact sourceRGRawColorContraction_joint_summable_of_completeMajorant
      (I := J) d G hs (fun u i => V i (u i)) hReordered d.external a
  · exact (sourceRGRawColorContraction_tsum_children_of_completeMajorant g d V hChild _
      (colorCumulant_le_shellMajorant d G hs) hMass a x).symm

end TiltedIsing.Impl.RG
end
