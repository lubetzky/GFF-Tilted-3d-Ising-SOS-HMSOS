-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputResidualArity
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputResidualVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIncrementNorm
import TiltedIsing.Impl.RG.ReferencePlanarActualArityBudget

/-! # Uniform sum of the native residual over occupied families -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

private theorem residualAritySum_le
    (Z : ℕ → ℝ≥0∞) (E P : ℝ≥0∞) (Γ μ A : ℝ) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ)
    (h₁ : 25*(Real.sqrt Γ/A)^2 ≤ 1)
    (hbranch : ENNReal.ofReal (μ/Γ) * P ≤ (2 : ℝ≥0∞)⁻¹)
    (H : ∀ b, 0 < b →
      (b.factorial : ℝ≥0∞) * Z b ≤ ENNReal.ofReal
        (if b = 1 then 25 * (Real.sqrt Γ/A)^2 else ((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)) *
        (E * P^b)) :
    (∑' b, Z (b+1)) ≤ 2 * (E*P) := by
  have hdiv : 0 ≤ μ/Γ := div_nonneg hμ (zero_le_one.trans hΓ)
  have hterm (b : ℕ) : Z (b+1) ≤ (E*P) * ((2 : ℝ≥0∞)⁻¹)^b := by
    have hd := H (b+1) (by omega)
    cases b with
    | zero =>
      norm_num only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, ite_true, pow_one, pow_zero, mul_one, one_mul] at hd ⊢
      refine hd.trans ?_
      have hh := mul_le_mul' (ENNReal.ofReal_le_ofReal h₁) (le_refl (E*P))
      simpa only [ENNReal.ofReal_one, one_mul] using hh
    | succ b =>
      let k := b+1+1
      have hk : k ≠ 1 := by unfold k; omega
      let c := ((k-2).factorial : ℝ) / (4 : ℝ)^k
      have hc : 0 ≤ c := by unfold c; positivity
      have hc₀ : c ≤ (k.factorial : ℝ) := by
        refine (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans ?_
        exact_mod_cast Nat.factorial_le (Nat.sub_le k 2)
      change (k.factorial : ℝ≥0∞) * Z k ≤ ENNReal.ofReal
        (if k = 1 then 25*(Real.sqrt Γ/A)^2 else c*(μ/Γ)^(k-1)) * (E*P^k) at hd
      rw [ite_eq_right hk, ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hdiv] at hd
      have hp : ENNReal.ofReal (μ/Γ)^(k-1) * (E*P^k) ≤ (E*P) * ((2 : ℝ≥0∞)⁻¹)^(k-1) := by
        calc
          _ = (E*P) * (ENNReal.ofReal (μ/Γ)*P)^(k-1) := by
            have hpow : P^k = P^(k-1)*P := by
              rw [← pow_succ P, Nat.sub_add_cancel (show 1 ≤ k by unfold k; omega)]
            rw [mul_pow, hpow]
            ac_rfl
          _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hbranch _)
      have hc₀' : ENNReal.ofReal c ≤ (k.factorial : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hc₀
      rw [mul_assoc] at hd
      have hh := hd.trans (mul_le_mul' hc₀' hp)
      have hk₀ : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      have hktop : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hcancel := mul_le_mul' (le_refl ((k.factorial : ℝ≥0∞)⁻¹)) hh
      simpa only [← mul_assoc, ENNReal.inv_mul_cancel hk₀ hktop, one_mul, k, Nat.add_sub_cancel] using hcancel
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- The selected source-free residual sum uses the common absolute plane
mass at the upper scale and keeps the period factor outside the sums. -/
theorem nativeUVC3PinnedInputShellIncrement_selectedResidual_le (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ c ≤ cmax ∧
    ∀ (a L : ℝ) [Fact (0 < L)] (ha : 0 < a) (hL : 0 < L), 1 ≤ L →
    ∀ (top : NativeUVC3TopDilation) (M h : ℕ), h < M →
    ∀ (κ : ℝ), 0 ≤ κ → κ ≤ δ →
    ∀ (γ : ℝ≥0∞) (f A : ℝ) (hf : 0 ≤ f) (hA : 0 < A),
    let Γ := 10800 * (2 : ℝ)^(h+1)
    let μ := C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ))
    let P := ∑' r, ∑' l, γ^r * unwrappedPlaneInputMass a top M (h+1) (κ+c/2) A r l
    (f + 4 * Real.sqrt Γ ≤ A) → (f/A + Real.sqrt Γ/A ≤ 4/5) →
    (25*(Real.sqrt Γ/A)^2 ≤ 1) →
    (ENNReal.ofReal (μ/Γ) * P ≤ (2 : ℝ≥0∞)⁻¹) →
    (∀ (r q l : ℕ) (hp : 0 < l+q), 0 < r → q = 0 → Even l →
      ∀ (χ : Fin q → Bool) (β : Fin l → Bool × Bool),
        (∫⁻ x, referencePlanar_steinerWeight (κ+c/2) x ∂
          (nativeUVC3TopPlaneCoefficient (r := r) top a (h+1) M χ β (finSumFinEquiv.symm ⟨0,hp⟩)).variation) < ⊤) →
    ∀ (d : ℕ) (U : Finset (Finset (Fin (2*d))))
      (hU : Set.InjOn Finset.card (↑U : Set (Finset (Fin (2*d)))))
      (j : ∀ u : U, Fin u.val.card ⊕ Fin 0),
    let W := nativeUVC3PinnedWrappedPlaneInputs L a top (h+1) M
    let Q (l : ℕ) (u : U) (α : Fin u.val.card → Bool × Bool) (r : ℕ) :=
      nativeUVC3TopPlaneCoefficient (r := r) top a l M Fin.elim0 α (j u)
    (∑' r, γ^(r+2) * referenceUV_torusSelectedSteinerMass L κ f U (q := 0)
      (fun u _ α => nativeUVC3PinnedInputShellIncrement (r := r+2) L hL M h W Fin.elim0 u.val α (j u) -
        referenceUV_wrappedCoefficientReanchor L (j u) (Q h u α (r+2) - Q (h+1) u α (r+2)))) ≤
        2 * (ENNReal.ofReal (B * Real.exp (-c*√(L/4))) * P) := by
  classical
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, H⟩ :=
    nativeUVC3PinnedInputShellIncrement_variationError_le cmax hcmax
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, ?_⟩
  intro a L _ ha hL hside top M h hM κ hκ hsmall γ f A hf hA Γ μ P hres hres₁ h₁ hbranch hmass d U hU j W Q
  let E := ENNReal.ofReal (B * Real.exp (-c*√(L/4)))
  let Z (r b : ℕ) := nativeUVC3PlanarResidualArityBudget a top M h r b U (κ+c/2) Γ μ f E
  have hpoint (r : ℕ) :
      referenceUV_torusSelectedSteinerMass L κ f U (q := 0)
        (fun u _ α => nativeUVC3PinnedInputShellIncrement (r := r+2) L hL M h W Fin.elim0 u.val α (j u) -
          referenceUV_wrappedCoefficientReanchor L (j u) (Q h u α (r+2) - Q (h+1) u α (r+2))) ≤
        ∑' b, Z (r+2) (b+1) := by
    letI : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
    let I := referenceUV_incomingFamilies (r := r+2) (q := 0)
    let F (S : I) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :=
      nativeUVC3PlanarResidualBlockBudget a top M h S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
        u α (κ+c/2) Γ (ENNReal.ofReal μ) E
    have hmeas (S : I) (i : S.val) (β : Fin i.val.2.val → Bool × Bool) :
        let layout := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
        ∀ (hp : 0 < i.val.2.val + layout.sourceOrder i), Even i.val.2.val →
        (∫⁻ x, referencePlanar_steinerWeight (κ+c/2) x ∂
          (nativeUVC3TopPlaneCoefficient (r := layout.couplingOrder i) top a (h+1) M
            (Fin.elim0 ∘ layout.sourceLabels i) β (finSumFinEquiv.symm ⟨0, hp⟩)).variation) < ⊤ := by
      intro layout hp he
      have hq : layout.sourceOrder i = 0 := by
        by_contra hh
        exact Fin.elim0 (layout.sourceLabels i ⟨0, Nat.pos_of_ne_zero hh⟩)
      have hr := layout.occupied i
      rw [hq, Nat.add_zero] at hr
      exact hmass _ _ _ hp hr hq he _ _
    unfold referenceUV_torusSelectedSteinerMass
    simp only [Fintype.sum_unique, Finset.attach_eq_univ]
    calc
      _ ≤ ∑ u : U, ENNReal.ofReal (f^u.val.card) * ∑ α, ∑ S : I, F S u.val α := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => ?_)
        have hh := H (r := r+2) a L ha hL hside top M h hM κ hκ hsmall u.val α (j u) hmeas
        dsimp only at hh
        simpa only [Finset.attach_eq_univ, F, Γ, μ, E] using hh
      _ = ∑ S : I, ∑ u ∈ U, ENNReal.ofReal (f^u.card) * ∑ α, F S u α := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin _ → Bool × Bool))), Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        exact Finset.sum_attach U (fun u => ENNReal.ofReal (f^u.card) * ∑ α, F S u α)
      _ = ∑' b, Z (r+2) (b+1) := by
        unfold Z nativeUVC3PlanarResidualArityBudget
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        apply Finset.sum_congr Finset.attach_eq_univ.symm
        intro S _
        have hs : 0 < S.val.card := Finset.card_pos.mpr
          (referencePlanar_p115_fullIncomingFamily_nonempty (referenceUV_incomingFamily_full S))
        rw [tsum_eq_single (S.val.card-1)]
        · simp only [show S.val.card-1+1 = S.val.card by omega, ite_true, F]
        · intro b hb
          rw [ite_eq_right (by omega)]
  calc
    _ ≤ ∑' r, γ^(r+2) * ∑' b, Z (r+2) (b+1) :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hpoint r)
    _ ≤ ∑' r, γ^r * ∑' b, Z r (b+1) :=
      ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h)
        (fun r => γ^r * ∑' b, Z r (b+1))
    _ ≤ _ := by
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      have hΓ : 1 ≤ Γ := by
        have hh : 1 ≤ (2 : ℝ)^(h+1) := one_le_pow₀ (by norm_num)
        unfold Γ
        linarith
      apply residualAritySum_le (fun b => ∑' r, γ^r * Z r b) E P Γ μ A hΓ
        (by unfold μ; positivity) h₁ hbranch
      intro b hb
      exact nativeUVC3PlanarResidualArityBudget_orderSum_le a top M h b hb U hU (κ+c/2)
        Γ μ f A γ E hΓ (by unfold μ; positivity) hf hA hres hres₁

end TiltedIsing.Impl.Reference
