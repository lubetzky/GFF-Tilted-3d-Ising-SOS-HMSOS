-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedBranchSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksJoinedSeed

import Mathlib.Tactic

/-! # Regrouping the inherited action variation at one shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- The signed carry, unary and ordered single-child replacements of
the canonical integration, evaluated on the summed prepared kernels. -/
@[expose] noncomputable def canonicalChildVariation {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V L : JetKernel p) : JetKernel p :=
  L.add (((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 L).add
    (JetKernel.tsum fun r : ℕ => JetKernel.tsum fun d : JetKernelOneStepColorDatum (r + 2) =>
      JetKernel.tsum fun i : Fin (r + 2) =>
        (JetKernel.oneStepColorContraction g (r + 2) d (Fin.insertNth i L (fun _ => V))).smul
          ((r + 2).factorial : ℂ)⁻¹))

private theorem inheritedSelf_tsum_of_finiteMass {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b)
    {I : Type} (K : I → JetKernel p)
    (hK : (∑' a, (K a).normAt κ b s) < ⊤)
    (hJoint : ∀ n α x, Summable (fun a : JetKernelOneStepCanonicalSelfIndex × I =>
      (JetKernel.oneStepCanonicalSelf g a.1 (K a.2)).value n α x)) :
    JetKernel.tsum (fun a : JetKernelOneStepCanonicalSelfIndex × I =>
      JetKernel.oneStepCanonicalSelf g a.1 (K a.2)) =
      (jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 (JetKernel.tsum K) := by
  rw [jetKernelTree_tsum_prod _ hJoint]
  change (JetKernel.tsum fun d : JetKernelOneStepCanonicalSelfIndex =>
    JetKernel.tsum fun a => JetKernel.oneStepCanonicalSelf g d (K a)) = _
  simp_rw [← S.self_tsum b hb _ K hK]
  rfl

private theorem inheritedBranch_tsum_of_finiteMass {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b)
    {I M : Type} (U : I → JetKernel p) (K : M → JetKernel p)
    (hU : (∑' a, (U a).normAt κ b s) < ⊤) (hK : (∑' a, (K a).normAt κ b s) < ⊤)
    (F : SingleMarkBranchIx I M → JetKernel p)
    (hF : ∀ r d i a t, F ⟨r, d, i, a, t⟩ =
      (JetKernel.oneStepColorContraction g (r + 2) d (Fin.insertNth i (K a) (U ∘ t))).smul
        ((r + 2).factorial : ℂ)⁻¹)
    (hJoint : ∀ n α x, Summable (fun a => (F a).value n α x)) :
    JetKernel.tsum F =
      (JetKernel.tsum fun r : ℕ => JetKernel.tsum fun d : JetKernelOneStepColorDatum (r + 2) =>
        JetKernel.tsum fun i : Fin (r + 2) =>
          (JetKernel.oneStepColorContraction g (r + 2) d
            (Fin.insertNth i (JetKernel.tsum K) (fun _ => JetKernel.tsum U))).smul
            ((r + 2).factorial : ℂ)⁻¹) := by
  rw [jetKernelTree_tsum_sigma F hJoint]
  congr 1
  funext r
  let Fr (u : JetKernelOneStepColorDatum (r + 2) × Fin (r + 2) × M × (Fin (r + 1) → I)) :=
    F ⟨r, u⟩
  have hs n α x : Summable (fun u => (Fr u).value n α x) := (hJoint n α x).sigma_factor r
  rw [jetKernelTree_tsum_prod Fr hs]
  congr 1
  funext d
  let Fd (u : Fin (r + 2) × M × (Fin (r + 1) → I)) := Fr (d, u)
  have hs' n α x : Summable (fun u => (Fd u).value n α x) := (hs n α x).prod_factor d
  rw [jetKernelTree_tsum_prod Fd hs']
  congr 1
  funext i
  have he (u : M × (Fin (r + 1) → I)) : Fd (i, u) =
      (JetKernel.oneStepColorContraction g (r + 2) d (Fin.insertNth i (K u.1) (U ∘ u.2))).smul
        ((r + 2).factorial : ℂ)⁻¹ := hF r d i u.1 u.2
  simp only [he]
  exact oneStepColor_markedChildren_tsum_of_finiteMass S hb d i U K hU hK

private theorem coefficient_tsum_three_channels {I J K : Type} (A : I → ℂ) (B : J → ℂ)
    (C : K → ℂ) (h : Summable (Sum.elim A (Sum.elim B C))) :
    (∑' i, Sum.elim A (Sum.elim B C) i) = (∑' i, A i) + ((∑' j, B j) + ∑' k, C k) := by
  have hBC : Summable (Sum.elim B C ∘ Sum.inl : J → ℂ) :=
    (h.comp_injective (i := (Sum.inr : J ⊕ K → I ⊕ J ⊕ K)) Sum.inr_injective).comp_injective
      (i := (Sum.inl : J → J ⊕ K)) Sum.inl_injective
  have hCB : Summable (Sum.elim B C ∘ Sum.inr : K → ℂ) :=
    (h.comp_injective (i := (Sum.inr : J ⊕ K → I ⊕ J ⊕ K)) Sum.inr_injective).comp_injective
      (i := (Sum.inr : K → J ⊕ K)) Sum.inr_injective
  calc
    _ = (∑' i, A i) + ∑' u : J ⊕ K, Sum.elim B C u :=
      Summable.tsum_sum (h.comp_injective (i := Sum.inl) Sum.inl_injective)
        (h.comp_injective (i := Sum.inr) Sum.inr_injective)
    _ = _ := congrArg ((∑' i, A i) + ·) (Summable.tsum_sum hBC hCB)

private theorem inheritedThreeChannel_tsum {p : Fin 2 → ℝ × ℝ}
    {I J K : Type} (A : I → JetKernel p) (B : J → JetKernel p) (C : K → JetKernel p)
    (h : ∀ n α x, Summable (fun a => ((Sum.elim A (Sum.elim B C)) a).value n α x)) :
    JetKernel.tsum (Sum.elim A (Sum.elim B C)) =
      (JetKernel.tsum A).add ((JetKernel.tsum B).add (JetKernel.tsum C)) := by
  apply JetKernel.ext_value
  funext n α x
  let a i := (A i).value n α x
  let b j := (B j).value n α x
  let c k := (C k).value n α x
  have he : (fun i => ((Sum.elim A (Sum.elim B C)) i).value n α x) =
      Sum.elim a (Sum.elim b c) := by
    funext i
    rcases i with i | j | k <;> rfl
  have hs := h n α x
  rw [he] at hs
  simp only [jetKernelTree_tsum_value, JetKernel.add]
  rw [he]
  exact coefficient_tsum_three_channels a b c hs

private theorem inheritedBranch_term {p : Fin 2 → ℝ × ℝ}
    (U : KernelRoots p) {g : JetKernelOneStepPairingData p}
    {I : Type} (K : I → JetKernel p) (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (i : Fin (r + 2)) (a : I) (u : Fin (r + 1) → U.Ix) :
    U.endpointMarkedContract g K (.inr (.inr ⟨r, d, i, a, u⟩)) =
      (JetKernel.oneStepColorContraction g (r + 2) d (Fin.insertNth i (K a) (U.term ∘ u))).smul
        ((r + 2).factorial : ℂ)⁻¹ := rfl

/-- Reassemble one prepared shell from the original ordered marked addresses.
The incoming norm is used for multilinearity of a fixed datum, and the
outgoing norm is used to regroup its signed coefficient series. -/
theorem KernelRoots.endpointMarkedContract_tsum_of_finiteMass {p : Fin 2 → ℝ × ℝ}
    (U : KernelRoots p) {g : JetKernelOneStepPairingData p} {κ b s t ρ c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b) (ht : 0 < t) (hρ : 0 < ρ)
    {I : Type} (K : I → JetKernel p)
    (hU : (∑' a, (U.term a).normAt κ b s) < ⊤) (hK : (∑' a, (K a).normAt κ b s) < ⊤)
    (hOut : (∑' a, (U.endpointMarkedContract g K a).normAt κ ρ t) < ⊤) :
    JetKernel.tsum (U.endpointMarkedContract g K) =
      canonicalChildVariation g (JetKernel.tsum U.term) (JetKernel.tsum K) := by
  let F : EndpointMarkStepIx U.Ix I → JetKernel p := U.endpointMarkedContract g K
  let A : JetKernelOneStepCanonicalSelfIndex × I → JetKernel p :=
    fun a => JetKernel.oneStepCanonicalSelf g a.1 (K a.2)
  let B : SingleMarkBranchIx U.Ix I → JetKernel p := fun a => F (.inr (.inr a))
  have h (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      Summable (fun a => (F a).value n α x) :=
    jetKernelTree_coefficient_summable_all F κ ρ t hρ ht hOut n α x
  let ea : JetKernelOneStepCanonicalSelfIndex × I → EndpointMarkStepIx U.Ix I :=
    fun a => .inr (.inl a)
  let eb : SingleMarkBranchIx U.Ix I → EndpointMarkStepIx U.Ix I :=
    fun a => .inr (.inr a)
  have hA n α x : Summable (fun a => (A a).value n α x) :=
    (h n α x).comp_injective (i := ea) (Sum.inr_injective.comp Sum.inl_injective)
  have hB n α x : Summable (fun a => (B a).value n α x) :=
    (h n α x).comp_injective (i := eb) (Sum.inr_injective.comp Sum.inr_injective)
  have hABC : F = Sum.elim K (Sum.elim A B) := by
    funext i
    rcases i with i | i | i <;> rfl
  have h' : ∀ n α x, Summable (fun a => ((Sum.elim K (Sum.elim A B)) a).value n α x) := by
    rw [← hABC]
    exact h
  have hS := inheritedThreeChannel_tsum K A B h'
  have hSelf : JetKernel.tsum A = _ := inheritedSelf_tsum_of_finiteMass S hb K hK hA
  have hBranch := inheritedBranch_tsum_of_finiteMass S hb U.term K hU hK B
    (fun r d i a u => inheritedBranch_term U K r d i a u) hB
  change JetKernel.tsum F = _
  rw [hABC, hS, hSelf, hBranch]
  rfl

end TiltedIsing.Impl.RG.Packet3
