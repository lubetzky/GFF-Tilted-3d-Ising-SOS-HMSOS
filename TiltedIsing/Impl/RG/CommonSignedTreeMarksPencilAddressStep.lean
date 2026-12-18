-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilChartMaps
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilDatumReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots

import Mathlib.Tactic

/-! # Differentiable paths on the actual addressed contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A root family with one index and tag function throughout a parameter
domain, represented by differentiable paths in a weighted kernel chart. -/
@[expose] def KernelRoots.HasDifferentiablePaths {p : Fin 2 → ℝ × ℝ}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : E → KernelRoots p) (value : F → JetKernel p) : Prop :=
  ∃ (I : Type) (tag : I → Bool) (f : I → E → F),
    (∀ i, Differentiable ℂ (f i)) ∧
    ∀ x, U x = ⟨I, fun i => value (f i x), tag⟩

/-- The fixed output operation acts on each differentiable signed path
by composition with its continuous linear representative. -/
theorem KernelRoots.HasDifferentiablePaths.map {p : Fin 2 → ℝ × ℝ}
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {U : E → KernelRoots p} {f : F → JetKernel p} {g : G → JetKernel p}
    (hU : KernelRoots.HasDifferentiablePaths U f) (op : JetKernel p → JetKernel p)
    (L : F →L[ℂ] G) (hL : ∀ v, g (L v) = op (f v)) :
    KernelRoots.HasDifferentiablePaths (fun x => (U x).map op) g := by
  obtain ⟨I, tag, F, hF, hUf⟩ := hU
  refine ⟨I, tag, fun i x => L (F i x), fun i => L.differentiable.comp (hF i), ?_⟩
  intro x
  change (U x).map op = _
  rw [hUf]
  change KernelRoots.mk I (fun i => op (f (F i x))) tag = _
  simp only [hL]

/-- Inserting a constant path retains its separate occurrence and tag. -/
theorem KernelRoots.HasDifferentiablePaths.insert {p : Fin 2 → ℝ × ℝ}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : E → KernelRoots p} {f : F → JetKernel p}
    (hU : KernelRoots.HasDifferentiablePaths U f) (v : F) :
    KernelRoots.HasDifferentiablePaths (fun x => (U x).insert (f v)) f := by
  obtain ⟨I, tag, F, hF, hUf⟩ := hU
  refine ⟨Unit ⊕ I, Sum.elim (fun _ => false) tag, Sum.elim (fun _ _ => v) F,
    ?_, ?_⟩
  · intro i
    cases i with
    | inl _ => exact differentiable_const _
    | inr i => exact hF i
  intro x
  change (U x).insert (f v) = _
  rw [hUf, KernelRoots.insert]
  congr 1
  funext i
  cases i <;> rfl

/-- Carry, unary self-contraction and every ordered branching row of the
actual shell all have differentiable paths in the same full pretrim chart.
The extra degree weight is at most `√2` times the incoming weight. -/
theorem KernelRoots.HasDifferentiablePaths.contract_of_shellControl {p : Fin 2 → ℝ × ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : JetKernelTreeNormParameters) {g dg : JetKernelOneStepPairingData p} {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (R : ℝ) (hR : 0 < R) (hR₂ : R ≤ Real.sqrt 2)
    (θ : E → ℂ) (hθ : Differentiable ℂ θ) (U : E → KernelRoots p)
    (hU : KernelRoots.HasDifferentiablePaths U (fun v : JetKernelFiniteInputSpace p Q => v.val)) :
    let P := coefficientRgPretrimParameters
      { Q with ρ := Q.ρ * R, rho_pos := mul_pos Q.rho_pos hR }
    KernelRoots.HasDifferentiablePaths (fun x => (U x).contract (g.perturb dg (θ x)))
      (fun v : JetKernelTreeFullSpace p P => v.val) := by
  classical
  intro P
  obtain ⟨I, tag, F, hF, hUval⟩ := hU
  obtain ⟨L, hL⟩ := exists_continuousPencilCarry (p := p) Q R hR hR₂
  let term (x : E) := (KernelRoots.mk I (fun i => (F i x).val) tag).contract (g.perturb dg (θ x))
  have hnorm (K : JetKernel p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hlift (i : ContractIx I) :
      ∃ B : E → JetKernelTreeFullSpace p P, Differentiable ℂ B ∧
        ∀ x, (B x).val = (term x).term i := by
    rcases i with i | i | i
    · exact ⟨fun x => L (F i x), L.differentiable.comp (hF i), fun x => hL (F i x)⟩
    · let K (x : E) (_ : Fin 1) := F i.2 x
      have hv : Differentiable ℂ K := differentiable_pi.mpr (fun _ => hF _)
      obtain ⟨B, hB, h⟩ := exists_differentiableOn_pencilDatum_with_degreeWeight Q S T hd
        i.1.datum 1 one_ne_zero R hR Set.univ θ K hθ.differentiableOn hv.differentiableOn
      refine ⟨B, differentiableOn_univ.mp hB, fun x => ?_⟩
      rw [h]
      simp only [jetPropagatorMarkNormalizedDatum, Nat.zero_add, Nat.factorial_one,
        Nat.cast_one, inv_one, JetKernel.oneStep_smul_one, hnorm]
      rfl
    · let K (x : E) (j : Fin (i.1 + 2)) := F (i.2.2 j) x
      have hv : Differentiable ℂ K := differentiable_pi.mpr (fun j => hF (i.2.2 j))
      obtain ⟨B, hB, h⟩ := exists_differentiableOn_pencilDatum_with_degreeWeight Q S T hd
        (r := i.1 + 1) i.2.1 1 one_ne_zero R hR Set.univ θ K hθ.differentiableOn hv.differentiableOn
      refine ⟨B, differentiableOn_univ.mp hB, fun x => ?_⟩
      rw [h, jetPropagatorMarkNormalizedDatum, hnorm]
      rfl
  choose B hB hBval using hlift
  let marks : ContractIx I → Bool := (term 0).initialR
  refine ⟨ContractIx I, marks, B, hB, fun x => ?_⟩
  change (U x).contract (g.perturb dg (θ x)) = _
  rw [hUval]
  change term x = ⟨ContractIx I, fun i => (B i x).val, marks⟩
  have he : (term x).term = fun i => (B i x).val := funext (fun i => (hBval i x).symm)
  change KernelRoots.mk (ContractIx I) (term x).term marks = _
  rw [he]

end TiltedIsing.Impl.RG.Packet3
