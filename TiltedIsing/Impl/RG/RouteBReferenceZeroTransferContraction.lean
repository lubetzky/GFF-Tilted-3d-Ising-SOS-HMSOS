-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedColourMass
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity
import TiltedIsing.Impl.RG.DensityOrdinarySlot

/-! # The signed zero-transfer contraction at every retained degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- At a pinned outgoing tuple, summing the singleton's source translations
commutes with a signed colour contraction. The source disc mass controls
the joint sum before the retained exterior alternation. -/
theorem routeB_rawColorContraction_zeroTransfer_of_discMass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (r+1)) {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U) (J V : JetKernel p)
    (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s)
    (root : Fin (r+1)) (e : CoefficientRgEdge)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U [e] z.1 z.2.1 z.2.2‖)
    (hJ : ∀ n b y, HasSum (fun t : Pt => U [physicalT2ShiftEdge (-t) e] n b y) (J.value n b y))
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (pin : Fin d.external) (hPin : x pin = 0) :
    (∑' t : Pt, sourceRGRawColorContraction g (r+1) d
      (Function.update (fun _ => U []) root (U [physicalT2ShiftEdge (-t) e])) d.external α x) =
      sourceRGRawColorContraction g (r+1) d (Function.update (fun _ => U []) root J.value) d.external α x := by
  let R := Real.sqrt (cΓ*s)
  have hMass (π : Equiv.Perm (Fin d.external)) :
      Summable (fun v : (Fin (d.pairs + d.pairs) → JetLeg × Pt) × Pt =>
        ‖jetKernelOneStepInputProduct d.family
          (sourceRGRawMaskedInput d.family d.mask
            (Function.update (fun _ => U []) root (U [physicalT2ShiftEdge (-v.2) e])))
          (jetKernelOneStepOccurrences v.1 (α ∘ π) (x ∘ π)) *
          renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value v.1)‖) := by
    refine routeB_shiftedColour_summable_of_completeMajorant g d U hU root e R
      (α ∘ π) (x ∘ π) (π.symm pin) (by simpa using hPin) ?_ ?_
    · rw [hOrd]
      exact sourceRGRawCompleteMajorant_of_finiteAt_children_and_markedDiscMass
        G hs hρ d root (fun _ => V) (fun _ _ => hV) (U [e]) hDisc R (Real.sqrt_nonneg _)
    · intro z
      letI := G.normedGroup
      letI := G.innerSpace
      have hEven (l : Fin (r+1)) : Even (d.family.words l).length := by
        rw [d.length]
        exact d.even l
      exact jetKernelOneStep_cumulant_le_majorant d.family hEven _
        (fun k => G.left (z (Fin.castAdd d.pairs k)))
        (fun k => G.right (z (Fin.natAdd d.pairs k))) R (Real.sqrt_nonneg _)
        (fun k l => G.gram _ _)
        (fun k => (G.left_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (pow_le_one₀ G.scale_pos.le hs)))
        (fun k => (G.right_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (pow_le_one₀ G.scale_pos.le hs)))
  have h := sourceRGRawColorContraction_update_tsum_of_signedMass g d root (fun _ => U [])
    (fun t : Pt => U [physicalT2ShiftEdge (-t) e]) α x hMass
  have hK : (fun n b y => ∑' t : Pt, U [physicalT2ShiftEdge (-t) e] n b y) = J.value :=
    funext fun n => funext fun b => funext fun y => (hJ n b y).tsum_eq
  simpa only [hK] using h.symm

end TiltedIsing.Impl.RG.Packet3
