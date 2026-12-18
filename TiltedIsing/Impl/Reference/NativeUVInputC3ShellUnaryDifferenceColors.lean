-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnaryDifferencePlacement

/-! # Source-color sum in the unary C.3 cutoff difference -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The difference of unary shell increments is controlled by the
variation of the actual incoming difference. Source and field colors
are summed with the original occupied-block normalization. -/
theorem nativeUVC3TopShellSingleBlock_cutoffDifference_colors_le
    {r q d B f : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hM : h ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.card = 1)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (hf : ∀ i : S, i.val.2.val = f)
    (hR : ∀ i : S, layout.couplingOrder i = r) (hQ : ∀ i : S, layout.sourceOrder i = q)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ η) :
    let W := if hj : 0 < f+q then
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (nativeUVC3TopCoefficient L width hL hw top' h M' r χ β
          (finSumFinEquiv.symm ⟨0,hj⟩) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ β
          (finSumFinEquiv.symm ⟨0,hj⟩)).variation
      else 0
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    let v := nativeUVTorusPotential L width hL hw
    let V t N l χ α := nativeUVC3TopShellBlockContraction L hL t N (M'+1) l h v S layout χ u α
    (∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
      ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
          ((V top' M' ((h : ℤ)-1) χ α - V top M ((h : ℤ)-1) χ α) -
            (V top' M' h χ α - V top M h χ α))).variation))
      ≤ W * ENNReal.ofReal (if 2 ≤ f-u.card then (f.choose u.card : ℝ)*Γ^(f-u.card) else 0) := by
  classical
  intro W Γ v V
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
        ((V top' M' ((h : ℤ)-1) c α - V top M ((h : ℤ)-1) c α) -
          (V top' M' h c α - V top M h c α))).variation)
  let Mass (c : Fin (Q i₀) → Bool) := if hpos : 0 < F i₀ + Q i₀ then
    ∑ β : Fin (F i₀) → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
       (nativeUVC3TopCoefficient L width hL hw top' h M' (R i₀) c β
          (finSumFinEquiv.symm ⟨0,hpos⟩) -
        nativeUVC3TopCoefficient L width hL hw top h M (R i₀) c β
          (finSumFinEquiv.symm ⟨0,hpos⟩)).variation
    else 0
  have hpartial (c : Fin q → Bool) : Bnd c ≤
      ENNReal.ofReal (((R i₀).factorial : ℝ)*((Q i₀).factorial : ℝ) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) * Mass (χ' c i₀) *
        ENNReal.ofReal (if 2 ≤ F i₀-u.card then ((F i₀).choose u.card : ℝ) * Γ^(F i₀-u.card)
          else 0) :=
    nativeUVC3TopUnaryBlockDifference_partialColors_le L width hL hw hL₁ top top' M M' h hM hv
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
  by_cases hpos : 0 < f+q
  · simp only [W, Mass, dite_eq_left hpos]
    let mass (c : Fin q → Bool) := ∑ β : Fin f → Bool × Bool, ∫⁻ x,
      referenceUV_torusSteinerWeight L δ x ∂
        (nativeUVC3TopCoefficient L width hL hw top' h M' r c β
          (finSumFinEquiv.symm ⟨0,hpos⟩) -
        nativeUVC3TopCoefficient L width hL hw top h M r c β
          (finSumFinEquiv.symm ⟨0,hpos⟩)).variation
    change (∑ χ, mass (χ' χ 0)) = ∑ χ, mass χ
    exact Fintype.sum_equiv he (fun χ => mass (χ' χ 0)) mass (fun _ => rfl)
  · simp only [W, Mass, dite_eq_right hpos, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference
