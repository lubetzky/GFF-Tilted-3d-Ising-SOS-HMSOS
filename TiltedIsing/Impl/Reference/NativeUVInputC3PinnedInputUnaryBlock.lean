-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellDegrees
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnaryDifferencePlacement

/-! # The signed unary input change in a native shell -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- For a single occupied child, the difference of unary increments uses
its signed input difference and the two-leg contraction reserve. -/
theorem nativeUVC3PinnedInputUnaryBlock_partialColors_le
    {r q d B : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (K J : NativeUVC3PinnedCoefficients)
    (hK : ∀ r q f χ β, IsFiniteMeasure (K r q f χ β).variation)
    (hJ : ∀ r q f χ β, IsFiniteMeasure (J r q f χ β).variation)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.card = 1)
    (layout : ReferenceUVIncomingBlockEnumeration S) (χ : Fin q → Bool)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let k := Fintype.card S
    let ι : Fin k ≃ S := (Fintype.equivFin S).symm
    let i₀ : Fin k := ⟨0, by simp [k, Fintype.card_coe, hS]⟩
    let R (i : Fin k) := layout.couplingOrder (ι i)
    let Q (i : Fin k) := layout.sourceOrder (ι i)
    let F (i : Fin k) := (ι i).val.2.val
    let V (X : NativeUVC3PinnedCoefficients) l α :=
      nativeUVC3PinnedInputShellBlock L hL (M+1) l h S layout u α
        (fun β i => X (R i) (Q i) (F i) (χ ∘ layout.sourceLabels (ι i)) (β i))
    let W := ∑ β : Fin (F i₀) → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (K (R i₀) (Q i₀) (F i₀) (χ ∘ layout.sourceLabels (ι i₀)) β -
          J (R i₀) (Q i₀) (F i₀) (χ ∘ layout.sourceLabels (ι i₀)) β).variation
    (∑ α : Fin u.card → Bool × Bool, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        ((V K ((h : ℤ)-1) α - V J ((h : ℤ)-1) α) -
          (V K h α - V J h α))).variation)) ≤
      ENNReal.ofReal (((R i₀).factorial : ℝ)*((Q i₀).factorial : ℝ) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) * W *
        ENNReal.ofReal (if 2 ≤ F i₀-u.card then ((F i₀).choose u.card : ℝ) *
          (Real.sqrt (1000 * (2 : ℝ)^h))^(F i₀-u.card) else 0) := by
  classical
  intro k ι i₀ R Q F V W
  by_cases ho : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · have hz (X l α) : V X l α = 0 := by
      unfold V nativeUVC3PinnedInputShellBlock
      dsimp only
      rw [if_neg ho]
    simp only [hz, sub_self, map_zero, smul_zero, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero, zero_le]
  let T : Fin q ≃ Σ i, Fin (Q i) := layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
  let χ' (i : Fin k) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  let C (X : NativeUVC3PinnedCoefficients) : NativeUVC3PinnedBlockInputs k F Q :=
    fun β i => X (R i) (Q i) (F i) (χ' i) (β i)
  let D : NativeUVC3PinnedBlockInputs k F Q := fun β i => C K β i - C J β i
  have hD (β i) : IsFiniteMeasure (D β i).variation := by
    letI := hK (R i) (Q i) (F i) (χ' i) (β i)
    letI := hJ (R i) (Q i) (F i) (χ' i) (β i)
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  let test := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
  let P (l : ℤ) (α : Fin u.card → Bool × Bool)
      (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then
        let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (D β i))
        let C (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) := (monomialBasis d).coord u
          (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL l h (M+1))
            (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ test i (x i)))
        (τ.withDensity C (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let c := (∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ)*(q.factorial : ℝ)*(u.card.factorial : ℝ))
  have hk : k = 1 := (Fintype.card_coe S).trans hS
  have his (i : Fin k) : i = i₀ := Fin.ext (by have hi := i.isLt; omega)
  have hcolors : (∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(D β i₀).variation) = W := by
    letI uniqueIndex : Unique (Fin k) := ⟨⟨i₀⟩, his⟩
    let e : (∀ i, Fin (F i) → Bool × Bool) ≃ (Fin (F i₀) → Bool × Bool) :=
      @Equiv.piUnique (Fin k) uniqueIndex (fun i => Fin (F i) → Bool × Bool)
    let mass (β : ∀ i, Fin (F i) → Bool × Bool) :=
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(D β i₀).variation
    calc
      _ = ∑ β : Fin (F i₀) → Bool × Bool, mass (e.symm β) :=
        Fintype.sum_equiv e mass (fun β => mass (e.symm β))
          (fun β => congrArg mass (e.symm_apply_apply β).symm)
      _ = _ := by
        refine Finset.sum_congr rfl fun β _ => ?_
        have he : e.symm β i₀ = β := e.apply_symm_apply β
        simp only [mass, D, C, χ', he]
  have hV (l α) : V K l α - V J l α = c • ∑ β, ∑ κ, P l α β κ := by
    have hh := nativeUVC3PinnedInputShellBlock_sub_eq_sum L hL (M+1) l h S layout u α
      (C K) (C J) (fun β i => hK (R i) (Q i) (F i) (χ' i) (β i))
      (fun β i => hJ (R i) (Q i) (F i) (χ' i) (β i))
    change V K l α - V J l α = _ at hh
    rw [hh, Finset.sum_eq_single i₀]
    · have hd : (fun β i => if i = i₀ then C K β i - C J β i
                             else if i < i₀ then C K β i else C J β i) = D := by
        funext β i
        rw [if_pos (his i)]
      rw [hd]
      unfold nativeUVC3PinnedInputShellBlock
      dsimp only
      rw [if_pos ho]
      rfl
    · exact fun i _ hi => (hi (his i)).elim
    · simp
  simp_rw [hV, ← smul_sub, ← Finset.sum_sub_distrib]
  clear hV V
  clear_value W D C χ' T F Q R i₀ ι k
  subst k
  have hi : i₀ = 0 := Subsingleton.elim _ _
  subst i₀
  have hcoef : c = (((R 0).factorial : ℝ)*((Q 0).factorial : ℝ) /
      ((r.factorial : ℝ)*(q.factorial : ℝ))) / (u.card.factorial : ℝ) := by
    unfold c
    rw [Fin.prod_univ_one, div_div]
  rw [hcoef]
  have hb := unaryDifferencePlacement_colors_le (r := r) L hL hL₁ M h hM
    R Q F ho D hD T u j δ hδ η hη
  dsimp only at hb
  rwa [hcolors] at hb

end TiltedIsing.Impl.Reference
