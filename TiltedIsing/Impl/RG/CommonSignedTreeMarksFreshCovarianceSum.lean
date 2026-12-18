-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksCovarianceDatumReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksCovarianceTupleSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelfSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainBranchSum

import Mathlib.Tactic

/-! # Signed reassembly over the fresh shell addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Regroup an absolutely convergent signed series first by the outer
datum and then by the ordered child tuple. This applies to both complete
Wick marks and their finite sine component refinements. -/
theorem regroupCovarianceAddresses_of_summable
    {A : Type} {I : A → Type} {M : (a : A) → I a → Type}
    (F : (a : A) → (i : I a) → M a i → ℂ)
    (C : (a : A) → I a → ℂ) (L : A → ℂ)
    (hF : Summable (fun v : (a : A) × (i : I a) × M a i => F v.1 v.2.1 v.2.2))
    (hC : ∀ a i, (∑' w, F a i w) = C a i)
    (hL : ∀ a, (∑' i, C a i) = L a) :
    HasSum L (∑' v : (a : A) × (i : I a) × M a i, F v.1 v.2.1 v.2.2) := by
  have h := hF.sigma.hasSum
  have hval (a : A) :
      (∑' v : (i : I a) × M a i, F a v.1 v.2) = L a := by
    have hs := hF.sigma_factor a
    exact hs.tsum_sigma.trans (by simp only [hC, hL])
  have he := hF.tsum_sigma
  rw [← he] at h
  simpa only [hval] using h

/-- Summation over the original unary mark, child address and color datum
gives the signed canonical unary differential at the summed input.
The outgoing field conversion is independent of the regrouping. -/
theorem wickFreshSelf_hasSum_signedCovariance_of_finiteMass
    {p : Fin 2 → ℝ × ℝ} {I : Type}
    {g dg : JetKernelOneStepPairingData p} (Q : JetKernelTreeNormParameters)
    {c₁ cΓ d : ℝ} (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (K : I → JetKernel p) (hK : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤)
    (ζ : ℂ) (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt)
    (hF : Summable (fun w : FreshSelfMarkIndex I =>
      (wickFreshSelfRoot g dg Q.s ζ K w).value (n + 2) α x)) :
    HasSum (fun a : JetKernelOneStepCanonicalSelfIndex =>
      ζ⁻¹ ^ ((n + 2) / 2) * signedCovarianceDatumCoefficient a.datum g dg Q.s cΓ
        (fun _ => JetKernel.tsum K) (n + 2) α x)
      (∑' w : FreshSelfMarkIndex I, (wickFreshSelfRoot g dg Q.s ζ K w).value (n + 2) α x) := by
  let A := JetKernelOneStepCanonicalSelfIndex
  let F (a : A) (i : I) (w : WickMarkedRootIndex a.datum.family) :=
    (wickFreshSelfRoot g dg Q.s ζ K ⟨a, i, w⟩).value (n + 2) α x
  let c := ζ⁻¹ ^ ((n + 2) / 2)
  let C (a : A) (i : I) := c * signedCovarianceDatumCoefficient a.datum g dg Q.s cΓ
    (fun _ => K i) (n + 2) α x
  let e : ((a : A) × (_ : I) × WickMarkedRootIndex a.datum.family) ≃ FreshSelfMarkIndex I :=
    ⟨fun w => ⟨w.1, w.2.1, w.2.2⟩, fun w => ⟨w.1, w.2.1, w.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let f (w : FreshSelfMarkIndex I) := (wickFreshSelfRoot g dg Q.s ζ K w).value (n + 2) α x
  change HasSum _ (∑' w, f w)
  rw [← e.tsum_eq f]
  refine regroupCovarianceAddresses_of_summable F C _ (hF.comp_injective e.injective)
    (fun a i => ?_) (fun a => ?_)
  · exact wickMarkedRoot_sum_eq_signedCovarianceDatumCoefficient a.datum S T hd Q.rho_pos ζ
      (fun _ => K i) (fun _ => (ENNReal.le_tsum i).trans_lt hK) (n + 2) α x
  · let e : I ≃ (Fin 1 → I) :=
      { toFun := fun i _ => i
        invFun := fun u => u 0
        left_inv := fun _ => rfl
        right_inv := fun u => funext fun j => congrArg u (Subsingleton.elim 0 j) }
    let G (u : Fin 1 → I) :=
      c * signedCovarianceDatumCoefficient a.datum g dg Q.s cΓ (K ∘ u) (n + 2) α x
    change (∑' i : I, G (e i)) = _
    rw [e.tsum_eq, tsum_mul_left]
    have h := (signedCovarianceDatumCoefficient_tsum_children_of_finiteMass a.datum
      g dg Q c₁ cΓ d S T hd (fun _ => I) (fun _ => K) (fun _ => hK) n α x).2
    exact congrArg (c * ·) h

/-- The complete returning branching series on plain children gives the
signed covariance differential with each ordered child replaced by the
signed ordinary input sum. The root addresses retain the Wick multiplicity. -/
theorem wickMarkedPlainBranch_hasSum_signedCovariance_of_finiteMass
    {p : Fin 2 → ℝ × ℝ} {I : Type}
    {g dg : JetKernelOneStepPairingData p} (Q : JetKernelTreeNormParameters)
    {c₁ cΓ d : ℝ} (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (K : I → JetKernel p) (hK : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤)
    (ζ : ℂ) (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    let F (w : PlainBranchMarkIndex I) :=
      (wickMarkedRoot g dg Q.s ζ w.1.2.1.family w.1.2.1.mask
        (fun i => K (w.1.2.2 i)) w.2).value (n + 2) α x
    Summable F →
    HasSum (fun a : (r : ℕ) × JetKernelOneStepColorDatum (r + 2) =>
      ζ⁻¹ ^ ((n + 2) / 2) * signedCovarianceDatumCoefficient a.2 g dg Q.s cΓ
        (fun _ => JetKernel.tsum K) (n + 2) α x) (∑' w, F w) := by
  intro F hF
  let A := (r : ℕ) × JetKernelOneStepColorDatum (r + 2)
  let J (a : A) := Fin (a.1 + 2) → I
  let M (a : A) (_ : J a) := WickMarkedRootIndex a.2.family
  let e : ((a : A) × (i : J a) × M a i) ≃ PlainBranchMarkIndex I :=
    ⟨fun w => ⟨⟨w.1.1, w.1.2, w.2.1⟩, w.2.2⟩,
      fun w => ⟨⟨w.1.1, w.1.2.1⟩, w.1.2.2, w.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let c := ζ⁻¹ ^ ((n + 2) / 2)
  let C (a : A) (u : J a) := c * signedCovarianceDatumCoefficient a.2 g dg Q.s cΓ
    (fun i => K (u i)) (n + 2) α x
  rw [← e.tsum_eq F]
  refine regroupCovarianceAddresses_of_summable (fun a u w => F (e ⟨a, u, w⟩))
    C _ (hF.comp_injective e.injective) (fun a u => ?_) (fun a => ?_)
  · exact wickMarkedRoot_sum_eq_signedCovarianceDatumCoefficient a.2 S T hd Q.rho_pos ζ
      (fun i => K (u i)) (fun i => (ENNReal.le_tsum (u i)).trans_lt hK) (n + 2) α x
  · simp only [C, tsum_mul_left]
    exact congrArg (c * ·) (signedCovarianceDatumCoefficient_tsum_children_of_finiteMass a.2
      g dg Q c₁ cΓ d S T hd (fun _ => I) (fun _ => K) (fun _ => hK) n α x).2

end TiltedIsing.Impl.RG.Packet3
