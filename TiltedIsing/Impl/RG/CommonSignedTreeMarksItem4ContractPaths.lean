-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MovingNormalize

/-! # Ordinary contraction on the open history ball

At a positive shell the affine covariance and the inherited children
contract in old field units. The moving divisor then acts once on
the outgoing degree, as in Theorem 5.17 [`thm:conditional-renormalized-trees`].
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem contractTerm_hasPath_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : JetKernelTreeNormParameters) {g dg : JetKernelOneStepPairingData p} {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (R : ℝ) (hR : 0 < R) (hR₂ : R ≤ Real.sqrt 2)
    (U : Set E) (θ : E → ℂ) (hθ : DifferentiableOn ℂ θ U)
    (F : I → E → JetKernelFiniteInputSpace p Q) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (tag : I → Bool) (i : ContractIx I) :
    let P := coefficientRgPretrimParameters
      { Q with ρ := Q.ρ * R, rho_pos := mul_pos Q.rho_pos hR }
    ∃ B : E → JetKernelTreeFullSpace p P, DifferentiableOn ℂ B U ∧
      ∀ x, let K : KernelRoots p := ⟨I, fun a => (F a x).val, tag⟩
        (B x).val = (K.contract (g.perturb dg (θ x))).term i := by
  intro P
  have hn (K : JetKernel p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  rcases i with i | i | i
  · obtain ⟨L, hL⟩ := exists_continuousPencilCarry (p := p) Q R hR hR₂
    exact ⟨fun x => L (F i x), L.differentiable.comp_differentiableOn (hF i),
      fun x => hL (F i x)⟩
  · let K (x : E) (_ : Fin 1) := F i.2 x
    have hK : DifferentiableOn ℂ K U := differentiableOn_pi.mpr (fun _ => hF _)
    obtain ⟨B, hB, hVal⟩ := exists_differentiableOn_pencilDatum_with_degreeWeight Q S T hd
      i.1.datum 1 one_ne_zero R hR U θ K hθ hK
    refine ⟨B, hB, fun x => ?_⟩
    rw [hVal]
    simp only [jetPropagatorMarkNormalizedDatum, Nat.zero_add, Nat.factorial_one,
      Nat.cast_one, inv_one, JetKernel.oneStep_smul_one, hn]
    rfl
  · let K (x : E) (a : Fin (i.1 + 2)) := F (i.2.2 a) x
    have hK : DifferentiableOn ℂ K U := differentiableOn_pi.mpr (fun a => hF (i.2.2 a))
    obtain ⟨B, hB, hVal⟩ := exists_differentiableOn_pencilDatum_with_degreeWeight Q S T hd
      (r := i.1 + 1) i.2.1 1 one_ne_zero R hR U θ K hθ hK
    refine ⟨B, hB, fun x => ?_⟩
    rw [hVal, jetPropagatorMarkNormalizedDatum, hn]
    rfl

/-- Contract the inherited paths in the old field units and divide the
outgoing kernel by the moving ratio. The carry, unary and ordered
branching addresses all use the same pretrim space. -/
theorem item4_contractPaths_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : JetKernelTreeNormParameters) {g dg : JetKernelOneStepPairingData p} {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (R : ℝ) (hR : 1 ≤ R) (hR₂ : R ≤ Real.sqrt 2)
    (U : Set E) (θ ζ : E → ℂ) (hθ : DifferentiableOn ℂ θ U)
    (hζ : DifferentiableOn ℂ ζ U)
    (hsmall : ∀ x ∈ U, ζ x ≠ 0 ∧ ‖(ζ x)⁻¹‖ < R)
    (F : I → E → JetKernelFiniteInputSpace p Q) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (tag : I → Bool) :
    let P := coefficientRgPretrimParameters Q
    ∃ B : ContractIx I → E → JetKernelTreeFullSpace p P,
      (∀ i, DifferentiableOn ℂ (B i) U) ∧
      ∀ x ∈ U, ∀ i, let K : KernelRoots p := ⟨I, fun a => (F a x).val, tag⟩
        (B i x).val = ((K.contract (g.perturb dg (θ x))).term i).normalize (ζ x) := by
  intro P
  have hrow (i : ContractIx I) :=
    contractTerm_hasPath_of_shellControl Q S T hd R (zero_lt_one.trans_le hR) hR₂ U θ hθ F hF tag i
  choose A hA hVal using hrow
  have hnorm (i : ContractIx I) :
      ∃ B : E → JetKernelFiniteInputSpace p P, DifferentiableOn ℂ B U ∧
        ∀ x ∈ U, (B x).val = (A i x).val.normalize (ζ x) := by
    exact exists_differentiableOn_item4Normalize_of_degree_reserve P R hR U ζ hζ hsmall (A i) (hA i)
  choose B hB hBval using hnorm
  let L : JetKernelFiniteInputSpace p P →L[ℂ] JetKernelTreeFullSpace p P := item4FullChartOfInput P
  refine ⟨fun i x => L (B i x), fun i => L.differentiable.comp_differentiableOn (hB i), ?_⟩
  intro x hx i
  exact (hBval i x hx).trans (congrArg (JetKernel.normalize (ζ x)) (hVal i x))

end TiltedIsing.Impl.RG.Packet3
