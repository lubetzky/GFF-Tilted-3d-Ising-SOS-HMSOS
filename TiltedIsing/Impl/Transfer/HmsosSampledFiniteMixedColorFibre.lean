-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCommonFibre
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickTaylor

/-! # Retained-slot averaging on the absolute lifts of a planar colour datum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Reordering the retained quotient word reorders its absolute lifts
by the same permutation. -/
@[expose] def hmsosSampledShell_positionLifts_perm
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin n → Q[Γ]) (π : Equiv.Perm (Fin n)) :
    HmsosSampledShellPositionLifts Γ x ≃ HmsosSampledShellPositionLifts Γ (x ∘ π) where
  toFun z := ⟨z.val ∘ π, fun i => z.property (π i)⟩
  invFun z := ⟨z.val ∘ π.symm, fun i => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using z.property (π.symm i)⟩
  left_inv z := Subtype.ext (funext fun i => congrArg z.val (π.apply_symm_apply i))
  right_inv z := Subtype.ext (funext fun i => congrArg z.val (π.symm_apply_apply i))

/-- The periodized raw colour contraction is the signed average of
its Wick channels on lifted retained words. Before averaging, the
coefficient spends precisely the complete-input factorials. The field
multiplier and logarithmic factorial may be applied outside this
identity (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_periodizedColorContraction_eq_signedChannels
    (Γ : AddSubgroup (ℤ × ℤ))
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (D : JetKernelOneStepColorDatum (r + 1)) (K : Fin (r + 1) → SourceRGRawKernel)
    (phase : JetLeg → (ℤ × ℤ) → ℂ)
    (α : Fin D.external → JetLeg) (x : Fin D.external → Q[Γ]) :
    let X := HmsosSampledShellPositionLifts Γ x
    let I := (Fin (D.pairs + D.pairs) → JetLeg × (ℤ × ℤ)) ×
      JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex
    let χ (β : Fin D.external → JetLeg) (y : Fin D.external → ℤ × ℤ) :=
      ∏ i, phase (β i) (y i)
    let primitive (β : Fin D.external → JetLeg) (y : Fin D.external → ℤ × ℤ) (u : I) :=
      χ β y *
        (((∏ i, ((D.family.words i).length.factorial : ℂ))⁻¹) *
          (jetKernelOneStepInputProduct D.family (sourceRGRawMaskedInput D.family D.mask K)
            (jetKernelOneStepOccurrences u.1 β y) *
              renormalizedVertexBBFChannel D.family (jetKernelOneStepCovariance g.value u.1)
                u.2.1.val u.2.2.val))
    (∀ y : X, Summable (fun u => ‖sourceRGOutgoingWickTerm g D K α y.val u‖)) →
    (∀ π : Equiv.Perm (Fin D.external), Summable (fun u :
      HmsosSampledShellPositionLifts Γ (x ∘ π) × I => ‖primitive (α ∘ π) u.1.val u.2‖)) →
    (D.external.factorial : ℂ)⁻¹ *
      (∑' y : X, χ α y.val * sourceRGRawColorContraction g (r + 1) D K D.external α y.val) =
      (D.external.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin D.external), (π.sign : ℂ) *
        ∑' u : HmsosSampledShellPositionLifts Γ (x ∘ π) × I, primitive (α ∘ π) u.1.val u.2 := by
  classical
  intro X I χ primitive hWick hPrimitive
  let perm := hmsosSampledShell_positionLifts_perm Γ x
  let f (π : Equiv.Perm (Fin D.external)) (y : X) (u : I) :=
    primitive (α ∘ π) (perm π y).val u
  have hf (π : Equiv.Perm (Fin D.external)) : Summable (fun u : X × I => f π u.1 u.2) :=
    ((perm π).prodCongr (Equiv.refl I)).summable_iff.mpr (hPrimitive π).of_norm
  have hχ (π : Equiv.Perm (Fin D.external)) (y : X) :
      χ (α ∘ π) (perm π y).val = χ α y.val :=
    Equiv.prod_comp π (fun i => phase (α i) (y.val i))
  have hterm (y : X) (π : Equiv.Perm (Fin D.external)) (u : I) :
      χ α y.val * sourceRGOutgoingWickTerm g D K α y.val (π, u.1, u.2) =
        (π.sign : ℂ) * f π y u := by
    let n := (D.external.factorial : ℂ)
    let m : ℂ := ∏ i, (D.family.words i).length.factorial
    let base := jetKernelOneStepInputProduct D.family (sourceRGRawMaskedInput D.family D.mask K)
      (jetKernelOneStepOccurrences u.1 (α ∘ π) (y.val ∘ π)) *
        renormalizedVertexBBFChannel D.family (jetKernelOneStepCovariance g.value u.1)
          u.2.1.val u.2.2.val
    have hn : n ≠ 0 := by
      change (D.external.factorial : ℂ) ≠ 0
      exact_mod_cast Nat.factorial_ne_zero D.external
    change χ α y.val * ((n⁻¹ * (π.sign : ℂ)) * ((n / m) * base)) =
      (π.sign : ℂ) * (χ (α ∘ π) (perm π y).val * (m⁻¹ * base))
    rw [hχ]
    calc
      _ = (n⁻¹ * n) * ((π.sign : ℂ) * (χ α y.val * (m⁻¹ * base))) := by
        rw [div_eq_mul_inv]
        ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]
  have hrow (y : X) : χ α y.val * sourceRGRawColorContraction g (r + 1) D K D.external α y.val =
      ∑ π : Equiv.Perm (Fin D.external), (π.sign : ℂ) * ∑' u : I, f π y u := by
    rw [← (sourceRGRawColorContraction_hasSum_of_wickRows g D K α y.val (hWick y)).tsum_eq,
      ← tsum_mul_left]
    let F (π : Equiv.Perm (Fin D.external)) (u : I) :=
      χ α y.val * sourceRGOutgoingWickTerm g D K α y.val (π, u.1, u.2)
    have hF : Summable (fun u : Equiv.Perm (Fin D.external) × I => F u.1 u.2) :=
      (hWick y).of_norm.mul_left _
    change (∑' u : Equiv.Perm (Fin D.external) × I, F u.1 u.2) = _
    rw [hF.tsum_prod, tsum_fintype]
    apply Finset.sum_congr rfl
    intro π _
    rw [← tsum_mul_left]
    exact tsum_congr (hterm y π)
  apply congrArg ((D.external.factorial : ℂ)⁻¹ * ·)
  simp only [hrow]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro π _
    rw [tsum_mul_left, ← (hf π).tsum_prod]
    exact congrArg ((π.sign : ℂ) * ·)
      (((perm π).prodCongr (Equiv.refl I)).tsum_eq (fun u => primitive (α ∘ π) u.1.val u.2))
  · intro π _
    exact (hf π).prod.mul_left _

end TiltedIsing.Impl.Transfer

end
