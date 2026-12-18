-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnaryBound
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient
import TiltedIsing.Impl.RG.ReferenceUVTorusShellSingleVariation

/-! # Factorial-normalized unary C.3 block increment -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private noncomputable def orderedC3BlockContraction
    {r q d b : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (h k : ℤ) (v : ReferenceUVSquareTorus L → ℂ)
    (R Q F : Fin b → ℕ) (χ' : ∀ i, Fin (Q i) → Bool)
    (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  exact if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
    w • ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
        if hκ : referenceUV_hasUniquePlacementLabels κ then
          let e := referenceUV_placedSlotEquiv κ hκ
          if ∀ a, α a = β (e a).1 (e a).2.val then
            let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
            let τ := referenceUV_coefficientProduct (fun i =>
              nativeUVC3TopFullCoefficient (r := R i) L hL v top k M (χ' i) (β i) (j i))
            let D := fun (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) =>
              (monomialBasis d).coord u (gaussianCovarianceJointCumulant
                (-nativeUVC3BandCovariance L hL h k (M+1))
                (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
            (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
              (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
          else 0
        else 0
  else 0

private theorem referenceUV_weightedVariation_real_smul_sum_le
    {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    (c : ℝ) (hc : 0 ≤ c) (w : X → ℝ≥0∞) (K : I → J → VectorMeasure X ℂ) :
    (∫⁻ x, w x ∂(c • ∑ i, ∑ j, K i j).variation) ≤
      ENNReal.ofReal c * ∑ i, ∑ j, ∫⁻ x, w x ∂(K i j).variation := by
  classical
  have hreal (ν : VectorMeasure X ℂ) : c • ν = (c : ℂ) • ν := by
    ext A hA
    simp only [smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hreal, VectorMeasure.variation_smul, lintegral_smul_measure]
  change ‖(c : ℂ)‖ₑ * _ ≤ _
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]
  refine mul_le_mul' le_rfl ((referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_)
  exact Finset.sum_le_sum fun i _ => referenceUV_weightedVariation_finsetSum_le _ _ _

private theorem orderedC3SingleIncrement_colors_le
    {r q d : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (R Q F : Fin 1 → ℕ) (hocc₀ : ∀ i, 0 < R i + Q i)
    (χ' : ∀ i, Fin (Q i) → Bool) (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let c := ((R 0).factorial : ℝ) * ((Q 0).factorial : ℝ) /
      ((r.factorial : ℝ) * (q.factorial : ℝ))
    let W := if hocc : 0 < F 0 + Q 0 then
      ∑ β : Fin (F 0) → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (nativeUVC3TopCoefficient L width hL hw top h M (R 0) (χ' 0) β
          (finSumFinEquiv.symm ⟨0,hocc⟩)).variation
      else 0
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    (∑ α : Fin u.card → Bool × Bool, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (orderedC3BlockContraction (r := r) L hL top M ((h : ℤ)-1) h (nativeUVTorusPotential L width hL hw) R Q F χ' T u α -
          orderedC3BlockContraction (r := r) L hL top M h h (nativeUVTorusPotential L width hL hw) R Q F χ' T u α))).variation)
        ≤ ENNReal.ofReal c * W * ENNReal.ofReal
          (if 2 ≤ F 0-u.card then ((F 0).choose u.card : ℝ)*Γ^(F 0-u.card) else 0) := by
  classical
  intro c W Γ
  haveI : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  unfold orderedC3BlockContraction
  dsimp only
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · simp only [dite_eq_right hocc, sub_self, map_zero, smul_zero, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero, zero_le]
  simp only [dite_eq_left hocc]
  have hocc' : 0 < F 0 + Q 0 := (hocc 0).1
  simp only [W, dite_eq_left hocc']
  haveI (i : Fin 1) : Nonempty (Fin (F i) ⊕ Fin (Q i)) := ⟨finSumFinEquiv.symm ⟨0,(hocc i).1⟩⟩
  haveI (i : Fin 1) : Nonempty (Fin (R i+Q i)) := ⟨⟨0,hocc₀ i⟩⟩
  let a (i : Fin 1) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(hocc i).1⟩
  let K (β : Fin (F 0) → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
      (nativeUVC3TopCoefficient L width hL hw top h M (R 0) (χ' 0) β (a 0)).variation
  let V := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin q) L δ
  let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
  let B (s : Finset (Fin (F 0))) : ℝ≥0∞ :=
    if 2 ≤ F 0-s.card then ENNReal.ofReal (Γ^(F 0-s.card)) else 0
  let P (l : ℤ) (α : Fin u.card → Bool × Bool)
      (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool)
      (κ : ∀ i : Fin 1, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then
        let τ := referenceUV_coefficientProduct (fun i =>
          nativeUVC3TopFullCoefficient (r := R i) L hL (nativeUVTorusPotential L width hL hw)
            top h M (χ' i) (β i) (a i))
        let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) := (monomialBasis d).coord u
          (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL l h (M+1))
            (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
        (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let G (α : Fin u.card → Bool × Bool)
      (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool)
      (κ : ∀ i : Fin 1, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then K (β 0) * B (referenceUV_placedSlots κ 0) else 0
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
        let K₀ (i : Fin 1) := nativeUVC3TopCoefficient L width hL hw top h M (R i) (χ' i) (β i) (a i)
        letI (i : Fin 1) : IsFiniteMeasure (K₀ i).variation :=
          topCoefficient_finiteVariation L hL width hw hv top h M (χ' i) (β i) (a i)
        have hrestore (i : Fin 1) := nativeUVC3TopFullCoefficient_eq_restoreCoefficient L hL width hw
          hv top h M (χ' i) (β i) (a i) (r := R i)
        simp_rw [hrestore]
        have hB := nativeUVC3ShellUnaryPlacement_increment_le L hL hL₁ M h hM
          Q F K₀ β κ e T u (fun l => u.orderEmbOfFin rfl l) j (fun i => (hocc i).2) δ hδ η hη
        have hc : (referenceUV_placedSlots κ 0).card = u.card := by
          have he := Fintype.card_congr e
          simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe, Fin.sum_univ_one] using he.symm
        simpa only [B, K, V, Γ, hc, K₀, mul_ite, mul_zero] using hB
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
  have hcoef : (∏ i : Fin 1, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ)) = coef := by
    rw [Fin.prod_univ_one]
    dsimp only [coef, c]
    rw [div_div]
  -- First remove the empty-shell term before passing to the placement majorant.
  simp only [hcoef]
  change (∑ α, ∫⁻ y, V y ∂((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
    (coef • (∑ β, ∑ κ, P ((h : ℤ)-1) α β κ) - coef • (∑ β, ∑ κ, P h α β κ)))).variation) ≤ _
  simp only [← smul_sub, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun α _ => hy α)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [show ∀ β, (∑ α, ∑ κ, G α β κ) = ∑ κ, ∑ α, G α β κ from fun _ => Finset.sum_comm]
  -- Each retained subset has exactly the outgoing factorial many placements.
  have hG (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool) :
      (∑ κ, ∑ α, G α β κ) = (u.card.factorial : ℝ≥0∞) *
        ∑ s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card, K (β 0) * B s :=
    referenceUV_torusSinglePlacement_sum_colors β (fun s => K (β 0) * B s)
  simp_rw [hG]
  have hsum (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool) :
      (∑ s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card, K (β 0) * B s) =
        K (β 0) * ENNReal.ofReal (if 2 ≤ F 0-u.card then ((F 0).choose u.card : ℝ)*Γ^(F 0-u.card) else 0) := by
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
  have hfields : (∑ β : ∀ i : Fin 1, Fin (F i) → Bool × Bool, K (β 0)) =
      ∑ β : Fin (F 0) → Bool × Bool, K β :=
    Fintype.sum_equiv (Equiv.piUnique (fun i => Fin (F i) → Bool × Bool)) _ _ (fun _ => rfl)
  rw [hfields]
  exact le_of_eq (mul_assoc _ _ _).symm

/-- One occupied block pays only the choices of its retained subset
and one Gram factor per contracted pair. The outgoing colors are
summed with the exterior factorial of the spatial contraction. -/
theorem nativeUVC3TopShellSingleBlock_increment_colors_le
    {r q d B f : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.card = 1)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (hf : ∀ i : S, i.val.2.val = f)
    (hR : ∀ i : S, layout.couplingOrder i = r) (hQ : ∀ i : S, layout.sourceOrder i = q)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let W := if hj : 0 < f+q then
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (nativeUVC3TopCoefficient L width hL hw top h M r χ β
          (finSumFinEquiv.symm ⟨0,hj⟩)).variation
      else 0
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    (∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
      ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
          (nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h (nativeUVTorusPotential L width hL hw) S layout χ u α -
            nativeUVC3TopShellBlockContraction L hL top M (M+1) h h (nativeUVTorusPotential L width hL hw) S layout χ u α))).variation)
      ≤ W * ENNReal.ofReal (if 2 ≤ f-u.card then (f.choose u.card : ℝ)*Γ^(f-u.card) else 0) := by
  classical
  intro W Γ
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
  have hocc (i : Fin b) : 0 < R i + Q i := layout.occupied (ι i)
  have hcol (χ : Fin q → Bool) (k : Fin q) :
      χ' χ (T k).1 (T k).2 = χ k := by
    let read (x : Σ i : S, Fin (layout.sourceOrder i)) := χ (layout.sourceLabels x.1 x.2)
    let p := Equiv.sigmaCongrLeft (β := fun i : S => Fin (layout.sourceOrder i)) ι
    change read (p (T k)) = χ k
    have hk : p (T k) = layout.sourceSlots k := p.apply_symm_apply _
    rw [hk]
    exact congrArg χ (layout.sourceSlots_label k)
  change (∑ χ, ∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (orderedC3BlockContraction (r := r) L hL top M ((h : ℤ)-1) h (nativeUVTorusPotential L width hL hw) R Q F (χ' χ) T u α -
          orderedC3BlockContraction (r := r) L hL top M h h (nativeUVTorusPotential L width hL hw) R Q F (χ' χ) T u α))).variation)
      ≤ _
  have hb : b = 1 := by simpa only [b, Fintype.card_coe] using hS
  clear_value b ι R Q F T χ'
  subst b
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
  refine (Finset.sum_le_sum fun χ _ => orderedC3SingleIncrement_colors_le (r := r) L width hL hw hL₁
    top M h hM hv _ _ _ hocc (χ' χ) T u j δ hδ η hη).trans ?_
  have hc : ((r.factorial : ℝ)*(q.factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ)) = 1 :=
    div_self (by positivity)
  simp only [hc, ENNReal.ofReal_one, one_mul, ← Finset.sum_mul]
  refine mul_le_mul' (le_of_eq ?_) le_rfl
  by_cases hpos : 0 < f+q
  · simp only [W, dite_eq_left hpos]
    let mass (c : Fin q → Bool) := ∑ β : Fin f → Bool × Bool, ∫⁻ x,
      referenceUV_torusSteinerWeight L δ x ∂
        (nativeUVC3TopCoefficient L width hL hw top h M r c β
          (finSumFinEquiv.symm ⟨0,hpos⟩)).variation
    change (∑ χ, mass (χ' χ 0)) = ∑ χ, mass χ
    exact Fintype.sum_equiv he (fun χ => mass (χ' χ 0)) mass (fun _ => rfl)
  · simp only [W, dite_eq_right hpos, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference
