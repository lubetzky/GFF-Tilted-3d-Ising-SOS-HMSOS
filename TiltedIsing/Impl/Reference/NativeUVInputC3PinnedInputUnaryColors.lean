-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputUnaryBlock

/-! # The color sum for the signed unary input change -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The single-child color sum absorbs the source-label permutation.
The occupied-family factorial cancels in the unary increment. -/
theorem nativeUVC3PinnedInputUnaryBlock_colors_le
    {r q d B f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (K J : NativeUVC3PinnedCoefficients)
    (hK : ∀ r q f χ β, IsFiniteMeasure (K r q f χ β).variation)
    (hJ : ∀ r q f χ β, IsFiniteMeasure (J r q f χ β).variation)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.card = 1)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (hf : ∀ i : S, i.val.2.val = f)
    (hR : ∀ i : S, layout.couplingOrder i = r) (hQ : ∀ i : S, layout.sourceOrder i = q)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let W := ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K r q f χ β - J r q f χ β).variation
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    let V (X : NativeUVC3PinnedCoefficients) l χ α :=
      let ι := (Fintype.equivFin S).symm
      nativeUVC3PinnedInputShellBlock L hL (M+1) l h S layout u α
        (fun β i => X (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
          (χ ∘ layout.sourceLabels (ι i)) (β i))
    (∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
      ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
          ((V K ((h : ℤ)-1) χ α - V J ((h : ℤ)-1) χ α) -
            (V K h χ α - V J h χ α))).variation))
      ≤ W * ENNReal.ofReal (if 2 ≤ f-u.card then (f.choose u.card : ℝ)*Γ^(f-u.card) else 0) := by
  classical
  intro W Γ V
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) := layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let χ' (χ : Fin q → Bool) (i : Fin b) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  have hRT (i : Fin b) : R i = r := hR (ι i)
  have hQT (i : Fin b) : Q i = q := hQ (ι i)
  have hFT (i : Fin b) : F i = f := hf (ι i)
  let i₀ : Fin b := ⟨0, by simp [b, Fintype.card_coe, hS]⟩
  have hcol (χ : Fin q → Bool) (k : Fin q) :
      χ' χ (T k).1 (T k).2 = χ k := by
    let read (x : Σ i : S, Fin (layout.sourceOrder i)) := χ (layout.sourceLabels x.1 x.2)
    let p := Equiv.sigmaCongrLeft (β := fun i : S => Fin (layout.sourceOrder i)) ι
    change read (p (T k)) = χ k
    have hk : p (T k) = layout.sourceSlots k := p.apply_symm_apply _
    rw [hk]
    exact congrArg χ (layout.sourceSlots_label k)
  let Bnd (c : Fin q → Bool) :=
    ∑ α : Fin u.card → Bool × Bool, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        ((V K ((h : ℤ)-1) c α - V J ((h : ℤ)-1) c α) -
          (V K h c α - V J h c α))).variation)
  let Mass (c : Fin (Q i₀) → Bool) :=
    ∑ β : Fin (F i₀) → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
      (K (R i₀) (Q i₀) (F i₀) c β - J (R i₀) (Q i₀) (F i₀) c β).variation
  have hpartial (c : Fin q → Bool) : Bnd c ≤
      ENNReal.ofReal (((R i₀).factorial : ℝ)*((Q i₀).factorial : ℝ) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) * Mass (χ' c i₀) *
        ENNReal.ofReal (if 2 ≤ F i₀-u.card then ((F i₀).choose u.card : ℝ) * Γ^(F i₀-u.card)
          else 0) :=
    nativeUVC3PinnedInputUnaryBlock_partialColors_le L hL hL₁ M h hM K J hK hJ
      S hS layout c u j δ hδ η hη
  change (∑ c, Bnd c) ≤ _
  have hb : b = 1 := by simpa only [b, Fintype.card_coe] using hS
  clear_value b ι R Q F T χ' i₀
  subst b
  have hi : i₀ = 0 := Subsingleton.elim _ _
  subst i₀
  have hR' : R = fun _ => r := funext hRT
  have hQ' : Q = fun _ => q := funext hQT
  have hF' : F = fun _ => f := funext hFT
  subst R Q F
  have hcol' : Function.Bijective (fun χ : Fin q → Bool => χ' χ 0) := by
    let p : (Σ _ : Fin 1, Fin q) ≃ Fin q :=
      { toFun := fun x => x.2
        invFun := fun i => ⟨0,i⟩
        left_inv := by rintro ⟨i,j⟩; rw [Subsingleton.elim i 0]
        right_inv := fun _ => rfl }
    let e := T.trans p
    have hχ (χ : Fin q → Bool) : χ' χ 0 = χ ∘ e.symm := by
      funext i
      have ht : T (e.symm i) = ⟨0,i⟩ := by
        apply p.injective
        exact e.apply_symm_apply i
      have hz := hcol χ (e.symm i)
      rw [ht] at hz
      exact hz
    simp_rw [hχ]
    exact (Equiv.arrowCongr e (Equiv.refl Bool)).bijective
  let he := Equiv.ofBijective _ hcol'
  refine (Finset.sum_le_sum fun χ _ => hpartial χ).trans ?_
  have hc : ((r.factorial : ℝ)*(q.factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ)) = 1 :=
    div_self (by positivity)
  simp only [hc, ENNReal.ofReal_one, one_mul, ← Finset.sum_mul]
  refine mul_le_mul' (le_of_eq ?_) le_rfl
  change (∑ χ, Mass (χ' χ 0)) = ∑ χ, Mass χ
  exact Fintype.sum_equiv he (fun χ => Mass (χ' χ 0)) Mass (fun _ => rfl)

end TiltedIsing.Impl.Reference
