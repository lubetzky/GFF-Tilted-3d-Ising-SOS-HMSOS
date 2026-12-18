-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedJointContractionMass
public import TiltedIsing.Impl.RG.RouteBProjectedSplitAnchorExchange
import all TiltedIsing.Impl.RG.RouteBProjectedJointContractionMass

public section

namespace TiltedIsing.Impl.RG

open Packet3

/-- Exchange two independent profiles with the signed contraction of
one split allocation. The joint occurrence mass justifies a single sum
over the two anchors with their original labels. -/
theorem sourceRGRawColorContraction_splitAnchor_tsum_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (left right : Fin (r + 1)) (hne : left ≠ right) (K : Fin (r + 1) → SourceRGRawKernel)
    {I J : Type*} (U : I → SourceRGRawKernel) (V : J → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) :
    let Y := Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt
    let put (U₀ V₀ : SourceRGRawKernel) := Function.update (Function.update K left U₀) right V₀
    let US : SourceRGRawKernel := fun n a z => ∑' u, U u n a z
    let VS : SourceRGRawKernel := fun n a z => ∑' v, V v n a z
    (Summable (fun z : (I × Y) × J => jetKernelOneStepCompleteMajorant (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawMaskedInput (q := d.pairs) (n := d.external) d.family d.mask (put (U z.1.1) (V z.2)))
      (Real.sqrt (cΓ * s)) (fun _ _ => 1) z.1.2)) →
    (Summable (fun z : (Fin d.external → Pt) × (I × J) =>
      ‖sourceRGRawColorContraction g (r + 1) d (put (U z.2.1) (V z.2.2))
        d.external α z.1‖)) ∧
    ∀ x : Fin d.external → Pt,
      sourceRGRawColorContraction g (r + 1) d (put US VS) d.external α x =
        ∑' z : I × J, sourceRGRawColorContraction g (r + 1) d
          (put (U z.1) (V z.2)) d.external α x := by
  intro Y put US VS hMass
  let E (z : (I × J) × Y) : (I × Y) × J := ((z.1.1, z.2), z.1.2)
  have hE : Function.Injective E := by
    intro a b eq
    exact Prod.ext (Prod.ext (congrArg (fun t : (I × Y) × J => t.1.1) eq)
      (congrArg (fun t : (I × Y) × J => t.2) eq))
      (congrArg (fun t : (I × Y) × J => t.1.2) eq)
  let M (z : (I × J) × Y) :=
    jetKernelOneStepCompleteMajorant (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawMaskedInput (q := d.pairs) (n := d.external) d.family d.mask (put (U z.1.1) (V z.1.2)))
      (Real.sqrt (cΓ * s)) (fun _ _ => 1) z.2
  have hReindex := hMass.comp_injective (i := E) hE
  have hM : Summable M := by
    refine hReindex.congr ?_
    intro z
    rfl
  let row (z : (Fin d.external → Pt) × (I × J)) :=
    sourceRGRawColorContraction g (r + 1) d (put (U z.2.1) (V z.2.2)) d.external α z.1
  have hRows := sourceRGRawColorContraction_joint_summable_of_completeMajorant d G hs
    (I := I × J) (fun z => put (U z.1) (V z.2)) hM d.external α
  change Summable (fun z => ‖row z‖) at hRows
  refine ⟨hRows, fun x => ?_⟩
  let read (u : I) (v : J) :=
    sourceRGRawColorContraction g (r + 1) d (put (U u) (V v)) d.external α x
  have hSplit : sourceRGRawColorContraction g (r + 1) d (put US VS) d.external α x =
      ∑' u, ∑' v, read u v :=
    sourceRGRawColorContraction_two_updates_tsum_of_completeMajorant g d left right
      hne K U V (Real.sqrt (cΓ * s)) (Real.sqrt_nonneg _) (colorCumulant_le_shellMajorant d G hs)
      α x hMass
  have hJoint : Summable (fun z : I × J => read z.1 z.2) := hRows.of_norm.prod_factor x
  exact hSplit.trans hJoint.tsum_prod.symm

end TiltedIsing.Impl.RG
