-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputUnaryColors
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellArity
import all TiltedIsing.Impl.RG.ReferenceUVTorusSelfShellNorm

/-! # Degree-weighted unary input differences -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- In the selected degree norm, the unary change is bounded by the
incoming signed difference times the two-contraction reserve. -/
theorem nativeUVC3PinnedInputUnaryArity_steinerNorm_le
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (C P : NativeUVC3PinnedCoefficients)
    (hC : ∀ r q f χ β, IsFiniteMeasure (C r q f χ β).variation)
    (hP : ∀ r q f χ β, IsFiniteMeasure (P r q f χ β).variation)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η)
    (a A : ℝ) (ha : 0 ≤ a) (hA : 0 < A)
    (hsmall : a/A + Real.sqrt (1000*(2 : ℝ)^h)/A ≤ 4/5)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q)
    :
    let G := Real.sqrt (1000*(2 : ℝ)^h)
    let V (K : NativeUVC3PinnedCoefficients) l (u : U) χ α :=
      nativeUVC3PinnedInputShellArity (r := r) L hL M l h 1 K χ u.val α (j u)
    (∑ u : U, ENNReal.ofReal (a^u.val.card) *
      (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          ((V C ((h : ℤ)-1) u χ α - V P ((h : ℤ)-1) u χ α) -
            (V C h u χ α - V P h u χ α)).variation))
    ≤ ENNReal.ofReal (25 * (G/A)^2) * ∑' f,
        nativeUVC3PinnedInputMass L δ A (fun r q f χ β => C r q f χ β - P r q f χ β) r q f := by
  classical
  intro G V
  let Z := referenceUV_incomingFamilies (r := r) (q := q)
  let Z₁ := Z.attach.filter (fun S => S.val.card = 1)
  let deg (S : Z₁) := (firstBlockOfSingle S.val (Finset.mem_filter.mp S.property).2).val.2.val
  let W (f : ℕ) := ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(C r q f χ β - P r q f χ β).variation
  let B (f e : ℕ) := if 2 ≤ f-e then (f.choose e : ℝ)*G^(f-e) else 0
  let block (S : Z) (X : NativeUVC3PinnedCoefficients) l (u : U) (χ : Fin q → Bool) α :=
    let lay := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
    let ι := (Fintype.equivFin S.val).symm
    nativeUVC3PinnedInputShellBlock L hL (M+1) l h S.val lay u.val α
      (fun β i => X (lay.couplingOrder (ι i)) (lay.sourceOrder (ι i)) (ι i).val.2.val
        (χ ∘ lay.sourceLabels (ι i)) (β i))
  let K (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u)
      ((block S C ((h : ℤ)-1) u χ α - block S P ((h : ℤ)-1) u χ α) -
        (block S C h u χ α - block S P h u χ α))
  let Q (S : Z) (u : U) := ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K S u χ α).variation
  have ht (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
      (V C ((h : ℤ)-1) u χ α - V P ((h : ℤ)-1) u χ α) -
        (V C h u χ α - V P h u χ α) = ∑ S ∈ Z₁, K S u χ α := by
    unfold V nativeUVC3PinnedInputShellArity
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [K, block, ← smul_sub, ← map_sub]
  have hterm (S : Z₁) (u : U) : Q S.val u ≤ W (deg S) * ENNReal.ofReal (B (deg S) u.val.card) := by
    have hs : S.val.val.card = 1 := (Finset.mem_filter.mp S.property).2
    let lay := referenceUV_incomingBlockEnumeration S.val.val (referenceUV_incomingFamily_full S.val)
    have hF (i : S.val.val) : i.val.2.val = deg S := by
      let k := firstBlockOfSingle S.val hs
      have hi : i.val ∈ ({k.val} : Finset _) := by rw [← block_eq_single hs]; exact i.property
      rw [Finset.mem_singleton] at hi
      exact congrArg (fun t => t.2.val) hi
    have hO (i : S.val.val) := referenceUV_singleIncomingBlock_orders S.val.val
      (referenceUV_incomingFamily_full S.val) hs lay i
    exact nativeUVC3PinnedInputUnaryBlock_colors_le L hL hL₁ M h hM C P hC hP
      S.val.val hs lay hF (fun i => (hO i).2.1) (fun i => (hO i).2.2) u.val (j u) δ hδ η hη
  have hodd (S : Z₁) (ho : ¬ Even (deg S)) (u : U) : Q S.val u = 0 := by
    have hs : S.val.val.card = 1 := (Finset.mem_filter.mp S.property).2
    let k := firstBlockOfSingle S.val hs
    let e := (Fintype.equivFin S.val.val).symm
    have hb : 0 < Fintype.card S.val.val := by simp [Fintype.card_coe, hs]
    have he : e ⟨0, hb⟩ = k := by
      apply Subtype.ext
      have hm := (e ⟨0, hb⟩).property
      have hm' : (e ⟨0, hb⟩).val ∈ ({k.val} : Finset _) :=
        (block_eq_single hs) ▸ hm
      exact Finset.mem_singleton.mp hm'
    have hz (X l χ α) : block S.val X l u χ α = 0 := by
      unfold block nativeUVC3PinnedInputShellBlock
      dsimp only
      refine if_neg ?_
      intro hall
      exact ho (by simpa only [e, he] using (hall ⟨0, hb⟩).2)
    simp only [Q, K, hz, sub_self, map_zero, smul_zero, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero]
  have hpush (u : U) : (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (∑ S ∈ Z₁, K S u χ α).variation) ≤ ∑ S : Z₁, Q S.val u := by
    calc
      _ ≤ ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool, ∑ S ∈ Z₁,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K S u χ α).variation := by
        exact Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
          referenceUV_weightedVariation_finsetSum_le _ _ _
      _ = _ := by
        let T (S : Z) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K S u χ α).variation
        change (∑ χ, ∑ α, ∑ S ∈ Z₁, T S χ α) = ∑ S : Z₁, Q S.val u
        have hs (χ : Fin q → Bool) : (∑ α, ∑ S ∈ Z₁, T S χ α) = ∑ S ∈ Z₁, ∑ α, T S χ α :=
          Finset.sum_comm
        simp_rw [hs]
        rw [Finset.sum_comm]
        exact (Finset.sum_attach Z₁ (fun S => Q S u)).symm
  have hdegree (S : Z₁) :
      (∑ u : U, ENNReal.ofReal (a^u.val.card) * ENNReal.ofReal (B (deg S) u.val.card)) ≤
        ENNReal.ofReal (25 * (G/A)^2) * ENNReal.ofReal (A^(deg S)) := by
    have hC (e : ℕ) : 0 ≤ B (deg S) e := by unfold B; split <;> positivity
    simp_rw [← ENNReal.ofReal_mul (pow_nonneg ha _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => mul_nonneg (pow_nonneg ha _) (hC _)),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.attach_eq_univ, Finset.sum_attach U (fun u => a^u.card * B (deg S) u.card)]
    calc
      _ = ∑ e ∈ U.image Finset.card, a^e * B (deg S) e := by rw [Finset.sum_image hU]
      _ ≤ _ := referenceUV_singleInputDegreeWeight_le (deg S) (U.image Finset.card)
        a G A ha (by unfold G; positivity) hA hsmall
  let W₀ := nativeUVC3PinnedInputMass L δ A (fun r q f χ β => C r q f χ β - P r q f χ β) r q
  simp_rw [ht]
  calc
    _ ≤ ∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ S : Z₁, Q S.val u :=
      Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hpush u)
    _ = ∑ S : Z₁, ∑ u : U, ENNReal.ofReal (a^u.val.card) * Q S.val u := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ S : Z₁, ENNReal.ofReal (25 * (G/A)^2) * W₀ (deg S) := by
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases ho : Even (deg S)
      swap
      · simp only [hodd S ho, mul_zero, Finset.sum_const_zero, zero_le]
      calc
        _ ≤ ∑ u : U, ENNReal.ofReal (a^u.val.card) *
            (W (deg S) * ENNReal.ofReal (B (deg S) u.val.card)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hterm S u)
        _ ≤ _ := by
          by_cases hs : 2 ≤ deg S
          · simp_rw [mul_left_comm _ (W (deg S)), ← Finset.mul_sum]
            refine (mul_le_mul' le_rfl (hdegree S)).trans_eq ?_
            simp only [W₀, nativeUVC3PinnedInputMass, if_pos (And.intro hs ho), W]
            ac_rfl
          · have hz (u : U) : B (deg S) u.val.card = 0 := if_neg (by omega)
            simp [hz]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul' le_rfl
      let e (S : Z₁) : ℕ := deg S
      have hi : Function.Injective e := by
        intro S T hst
        apply Subtype.ext
        exact congrArg (fun a : {T : Z // T.val.card = 1} => a.val) (singleFamily_degree_injective
          (a₁ := ⟨S.val, (Finset.mem_filter.mp S.property).2⟩)
          (a₂ := ⟨T.val, (Finset.mem_filter.mp T.property).2⟩) hst)
      change (∑ S : Z₁, W₀ (e S)) ≤ ∑' f, W₀ f
      calc
        _ = ∑ f ∈ Finset.univ.image e, W₀ f := by rw [Finset.sum_image hi.injOn]
        _ ≤ _ := ENNReal.sum_le_tsum _

end TiltedIsing.Impl.Reference
