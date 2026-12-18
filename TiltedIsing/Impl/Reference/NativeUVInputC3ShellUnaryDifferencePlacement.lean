-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnaryBlock
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockCutoffDifference
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnaryBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient
import TiltedIsing.Impl.RG.ReferenceUVTorusShellSingleVariation

/-! # Unary C.3 cutoff differences on the larger carrier -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem unaryDifferencePlacement_colors_le
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (R Q F : Fin 1 → ℕ) (hocc : ∀ i, 0 < F i + Q i ∧ Even (F i))
    (K₀ : (∀ i, Fin (F i) → Bool × Bool) → ∀ i,
      VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ)
    (hK : ∀ β i, IsFiniteMeasure (K₀ β i).variation)
    (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let c := ((R 0).factorial : ℝ) * ((Q 0).factorial : ℝ) /
      ((r.factorial : ℝ) * (q.factorial : ℝ))
    let W := ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K₀ β 0).variation
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
    let P (l : ℤ) (α : Fin u.card → Bool × Bool)
        (β : ∀ i, Fin (F i) → Bool × Bool)
        (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
      if hk : referenceUV_hasUniquePlacementLabels κ then
        let e := referenceUV_placedSlotEquiv κ hk
        if ∀ j, α j = β (e j).1 (e j).2.val then
          let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K₀ β i))
          let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) := (monomialBasis d).coord u
            (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL l h (M+1))
              (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
          (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
            (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
        else 0
      else 0
    (∑ α : Fin u.card → Bool × Bool, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        ((c / (u.card.factorial : ℝ)) • ∑ β, ∑ κ,
          (P ((h : ℤ)-1) α β κ - P h α β κ))).variation)) ≤
        ENNReal.ofReal c * W * ENNReal.ofReal
          (if 2 ≤ F 0-u.card then ((F 0).choose u.card : ℝ)*Γ^(F 0-u.card) else 0) := by
  classical
  intro c W Γ E P
  have outputSlot : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  have occupied (i : Fin 1) : Nonempty (Fin (F i) ⊕ Fin (Q i)) :=
    ⟨finSumFinEquiv.symm ⟨0,(hocc i).1⟩⟩
  let K (β : ∀ i, Fin (F i) → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K₀ β 0).variation
  let V := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin q) L δ
  let B (s : Finset (Fin (F 0))) : ℝ≥0∞ :=
    if 2 ≤ F 0-s.card then ENNReal.ofReal (Γ^(F 0-s.card)) else 0
  let G (α : Fin u.card → Bool × Bool)
      (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool)
      (κ : ∀ i : Fin 1, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then K β * B (referenceUV_placedSlots κ 0) else 0
    else 0
  have ht α β κ : (∫⁻ y, V y ∂((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (P ((h : ℤ)-1) α β κ - P h α β κ)).variation)) ≤ G α β κ := by
    unfold P G
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      let e := referenceUV_placedSlotEquiv κ hk
      by_cases hc : ∀ j, α j = β (e j).1 (e j).2.val
      · have hc' := hc
        unfold e at hc'
        simp only [ite_eq_left hc']
        have finiteK (i : Fin 1) : IsFiniteMeasure (K₀ β i).variation := hK β i
        have hB := nativeUVC3ShellUnaryPlacement_increment_le L hL hL₁ M h hM
          Q F (K₀ β) β κ e T u (fun l => u.orderEmbOfFin rfl l) j (fun i => (hocc i).2) δ hδ η hη
        have hc : (referenceUV_placedSlots κ 0).card = u.card := by
          have he := Fintype.card_congr e
          simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe, Fin.sum_univ_one] using he.symm
        simpa only [B, K, V, Γ, hc, mul_ite, mul_zero] using hB
      · simp [hc, e]
    · simp [hk]
  let coef := c / (u.card.factorial : ℝ)
  have hcoef₀ : 0 ≤ coef := by unfold coef c; positivity
  let A (α : Fin u.card → Bool × Bool) (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool)
      (κ : ∀ i : Fin 1, Fin (F i) → Option (Fin u.card)) :=
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (P ((h : ℤ)-1) α β κ - P h α β κ)
  have hy α : (∫⁻ y, V y ∂((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (coef • ∑ β, ∑ κ, (P ((h : ℤ)-1) α β κ - P h α β κ)))).variation) ≤
        ENNReal.ofReal coef * ∑ β, ∑ κ, G α β κ := by
    have hreal (ν : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
        coef • ν = (coef : ℂ) • ν := by
      ext A hA
      simp only [smul_apply, Complex.real_smul, smul_eq_mul]
    have hpin (ν : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
        ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j (coef • ν) =
          coef • (((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j ν) := by
      rw [hreal, referenceUV_wrappedCoefficientReanchor_smul, smul_comm ((L : ℂ)^2)⁻¹ (coef : ℂ)]
      exact (hreal _).symm
    have hsum : ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (coef • ∑ β, ∑ κ, (P ((h : ℤ)-1) α β κ - P h α β κ)) =
        coef • ∑ β, ∑ κ, A α β κ := by
      rw [hpin]
      simp only [map_sum, Finset.smul_sum, A]
    rw [hsum]
    refine (referenceUV_weightedVariation_real_smul_sum_le coef hcoef₀ V (A α)).trans ?_
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun κ _ => ?_)
    exact ht α β κ
  refine (Finset.sum_le_sum (fun α _ => hy α)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [show ∀ β, (∑ α, ∑ κ, G α β κ) = ∑ κ, ∑ α, G α β κ from fun _ => Finset.sum_comm]
  -- Each retained subset has exactly the outgoing factorial many placements.
  have hG (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool) :
      (∑ κ, ∑ α, G α β κ) = (u.card.factorial : ℝ≥0∞) *
        ∑ s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card, K β * B s :=
    referenceUV_torusSinglePlacement_sum_colors β (fun s => K β * B s)
  simp_rw [hG]
  have hsum (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool) :
      (∑ s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card, K β * B s) =
        K β * ENNReal.ofReal (if 2 ≤ F 0-u.card then ((F 0).choose u.card : ℝ)*Γ^(F 0-u.card) else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold B
    have H (s : Finset (Fin (F 0))) (hs : s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card) :
        s.card = u.card := (Finset.mem_powersetCard.mp hs).2
    rw [Finset.sum_congr rfl (fun s hs => by rw [H s hs]), Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    split_ifs with hgc
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    · simp
  simp_rw [hsum]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hcoef₀, div_mul_cancel₀ _ (by positivity : (u.card.factorial : ℝ) ≠ 0)]
  exact le_of_eq (mul_assoc _ _ _).symm

/-- At arity one the cutoff difference of the shell increment uses
only the signed difference of the incoming coefficient. Its empty-shell
carry is subtracted on the same carrier. -/
theorem nativeUVC3TopUnaryBlockDifference_partialColors_le
    {r q d B : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hM : h ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.card = 1)
    (layout : ReferenceUVIncomingBlockEnumeration S) (χ : Fin q → Bool)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ η) :
    let k := Fintype.card S
    let ι : Fin k ≃ S := (Fintype.equivFin S).symm
    let i₀ : Fin k := ⟨0, by simp [k, Fintype.card_coe, hS]⟩
    let R (i : Fin k) := layout.couplingOrder (ι i)
    let Q (i : Fin k) := layout.sourceOrder (ι i)
    let F (i : Fin k) := (ι i).val.2.val
    let v := nativeUVTorusPotential L width hL hw
    let V (t N l) α := nativeUVC3TopShellBlockContraction L hL t N (M'+1) l h v S layout χ u α
    let W := if ho : 0 < F i₀ + Q i₀ then
      ∑ β : Fin (F i₀) → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (nativeUVC3TopCoefficient L width hL hw top' h M' (R i₀)
              (χ ∘ layout.sourceLabels (ι i₀)) β (finSumFinEquiv.symm ⟨0,ho⟩) -
            nativeUVC3TopCoefficient L width hL hw top h M (R i₀)
              (χ ∘ layout.sourceLabels (ι i₀)) β (finSumFinEquiv.symm ⟨0,ho⟩)).variation
      else 0
    (∑ α : Fin u.card → Bool × Bool, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        ((V top' M' ((h : ℤ)-1) α - V top M ((h : ℤ)-1) α) -
          (V top' M' h α - V top M h α))).variation)) ≤
      ENNReal.ofReal (((R i₀).factorial : ℝ)*((Q i₀).factorial : ℝ) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) * W *
        ENNReal.ofReal (if 2 ≤ F i₀-u.card then ((F i₀).choose u.card : ℝ) *
          (Real.sqrt (1000 * (2 : ℝ)^h))^(F i₀-u.card) else 0) := by
  classical
  intro k ι i₀ R Q F v V W
  by_cases ho : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · have hz (t N l α) : V t N l α = 0 := by
      unfold V nativeUVC3TopShellBlockContraction
      dsimp only
      rw [dite_eq_right ho]
    simp only [hz, sub_self, map_zero, smul_zero, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero, zero_le]
  let T : Fin q ≃ Σ i, Fin (Q i) := layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
  let χ' (i : Fin k) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  let test := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
  let K (t N) (β : ∀ i, Fin (F i) → Bool × Bool) (i : Fin k) :
      VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ :=
    nativeUVC3TopCoefficient L width hL hw t h N (R i) (χ' i) (β i)
      (finSumFinEquiv.symm ⟨0,(ho i).1⟩)
  let D β i := K top' M' β i - K top M β i
  have hfinite (t N β i) : IsFiniteMeasure (K t N β i).variation := by
    have labels : Nonempty (Fin (R i + Q i)) := ⟨⟨0,layout.occupied (ι i)⟩⟩
    exact topCoefficient_finiteVariation L hL width hw hv t h N (χ' i) (β i) _
  have hD (β i) : IsFiniteMeasure (D β i).variation := by
    have finiteUpper := hfinite top' M' β i
    have finiteLower := hfinite top M β i
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  let P (l : ℤ) (α : Fin u.card → Bool × Bool)
      (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then
        let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (D β i))
        let C (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) := (monomialBasis d).coord u
          (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL l h (M'+1))
            (fun i => referenceUV_torusPlacedWord L hL (M'+1) β κ test i (x i)))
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
        unfold W
        rw [dite_eq_left (ho i₀).1]
        refine Finset.sum_congr rfl fun β _ => ?_
        have he : e.symm β i₀ = β := e.apply_symm_apply β
        simp only [mass, D, K, χ', he] <;> rfl
  have hV (l α) : V top' M' l α - V top M l α = c • ∑ β, ∑ κ, P l α β κ := by
    have hh := nativeUVC3TopShellBlockContraction_sub_eq_sum_differenced
      L width hL hw hv top top' M M' (M'+1) h l S layout χ u α ho
    dsimp only at hh
    unfold V
    rw [hh]
    apply congrArg (fun μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => c • μ)
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => ?_
    unfold P
    by_cases hp : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hp]
      split
      · rw [Finset.sum_eq_single i₀]
        · simp only [D, K, χ', ite_eq_left (his _)] <;> rfl
        · intro i _ hi
          exact (hi (his i)).elim
        · simp
      · rfl
    · simp only [dite_eq_right hp]
  simp_rw [hV, ← smul_sub, ← Finset.sum_sub_distrib]
  clear hV
  clear_value k ι i₀ R Q F T χ' K D W
  subst k
  have hi : i₀ = 0 := Subsingleton.elim _ _
  subst i₀
  have hcoef : c = (((R 0).factorial : ℝ)*((Q 0).factorial : ℝ) /
      ((r.factorial : ℝ)*(q.factorial : ℝ))) / (u.card.factorial : ℝ) := by
    unfold c
    rw [Fin.prod_univ_one, div_div]
  rw [hcoef]
  have hb := unaryDifferencePlacement_colors_le (r := r) L hL hL₁ M' h hM
    R Q F ho D hD T u j δ hδ η hη
  dsimp only at hb
  rwa [hcolors] at hb

end TiltedIsing.Impl.Reference
