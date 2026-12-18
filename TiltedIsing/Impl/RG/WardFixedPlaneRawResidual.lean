-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawStepFromShell
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputResidualSum
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison

/-! # Uniform unit-dilation residual on the actual plane children -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

private theorem residualFugacity_reserves
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 10800 * ε ≤ 1/128) (h : ℕ) :
    let Γ := 10800 * (2 : ℝ)^(h+1)
    let f := referenceUV_fermionFugacity ε h
    let A := referenceUV_fermionFugacity ε (h+1 : ℕ)
    0 ≤ f ∧ 0 < A ∧ f + 4 * √Γ ≤ A ∧ f/A + √Γ/A ≤ 4/5 ∧ 25*(√Γ/A)^2 ≤ 1 := by
  intro Γ f A
  have hA : 0 < A := by unfold A referenceUV_fermionFugacity; positivity
  have hf₀ : f = A/√2 := by
    have hs : (h : ℤ) = ((h+1 : ℕ) : ℤ)-1 := by omega
    unfold f A
    rw [hs, referenceUV_fermionFugacity_pred]
  have hf : 0 ≤ f := by rw [hf₀]; positivity
  have hr : f/A ≤ 3/4 := by
    have hs : (4/3 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [hf₀, div_div, mul_comm (√2) A, ← div_div, div_self hA.ne']
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hΓ : √Γ/A = √10800 * ε := by
    unfold Γ A referenceUV_fermionFugacity
    rw [zpow_natCast, Real.sqrt_mul (by norm_num), div_div_eq_mul_div, mul_right_comm,
      mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨hf, hA, ?_, ?_, ?_⟩
  · rw [← one_mul A]
    apply (div_le_iff₀ hA).mp
    rw [add_div, mul_div_assoc, hΓ]
    linarith
  · rw [hΓ]
    linarith
  · rw [hΓ]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ √10800 * ε) hsmall 2
    nlinarith

private theorem unwrappedPlaneInputMass_mono
    (a : ℝ) (top : NativeUVC3TopDilation) (n h : ℕ) (κ δ A : ℝ) (hκ : κ ≤ δ) (r l : ℕ) :
    unwrappedPlaneInputMass a top n h κ A r l ≤ unwrappedPlaneInputMass a top n h δ A r l := by
  unfold unwrappedPlaneInputMass
  split
  · rename_i hl
    letI : Nonempty (Fin l ⊕ Fin 0) := ⟨.inl ⟨0, by have hh := hl.1; omega⟩⟩
    split
    · exact mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ =>
        lintegral_mono (referencePlanar_steinerWeight_mono_parameter δ κ hκ))
    · exact le_rfl
  · exact le_rfl

private theorem unwrappedPlaneInputTerm_lt_top
    (a : ℝ) (top : NativeUVC3TopDilation) (n h : ℕ) (κ A R : ℝ) (hA : 0 < A) (hR : 0 < R)
    (H : (∑' r, ∑' l, (ENNReal.ofReal R)^r * unwrappedPlaneInputMass a top n h κ A r l) < ⊤)
    (r q l : ℕ) (hp : 0 < l+q) (hr : 0 < r) (hq : q = 0) (he : Even l)
    (χ : Fin q → Bool) (β : Fin l → Bool × Bool) :
    (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (nativeUVC3TopPlaneCoefficient (r := r) top a h n χ β (finSumFinEquiv.symm ⟨0,hp⟩)).variation) < ⊤ := by
  have hl : 2 ≤ l := by
    obtain ⟨b,hb⟩ := he
    omega
  have hrow := (ENNReal.le_tsum l (f := fun l =>
    (ENNReal.ofReal R)^r * unwrappedPlaneInputMass a top n h κ A r l)).trans (ENNReal.le_tsum r (f := fun r => ∑' l,
      (ENNReal.ofReal R)^r * unwrappedPlaneInputMass a top n h κ A r l))
  rw [unwrappedPlaneInputMass_eq_of_noSources a top n h κ A hr hq ⟨hl, he⟩ χ hp] at hrow
  let z := (ENNReal.ofReal R)^r * ENNReal.ofReal (A^l)
  have hz : z ≠ 0 := by unfold z; positivity
  have hf := hrow.trans_lt H
  rw [← mul_assoc, ENNReal.mul_lt_top_iff] at hf
  let W (α : Fin l → Bool × Bool) := ∫⁻ x, referencePlanar_steinerWeight κ x ∂
    (nativeUVC3TopPlaneCoefficient (r := r) top a h n χ α (finSumFinEquiv.symm ⟨0,hp⟩)).variation
  change W β < ⊤
  refine (Finset.single_le_sum (f := W) (fun _ _ => zero_le) (Finset.mem_univ β)).trans_lt ?_
  rcases hf with hh | hh | hh
  · exact hh.2
  · exact (hz hh).elim
  · exact hh ▸ ENNReal.zero_lt_top

set_option backward.isDefEq.respectTransparency false in
/-- Uniformly sum the same-input residual in the selected norm used
by the native unit-shell recursion. The exponent is in physical period. -/
theorem unitResidual_le_on_compact
    (K : Set ℝ) (hK : IsCompact K) (ha : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 10800 * ε ≤ 1/128) :
    ∃ δ > 0, ∃ R₀ > 0, ∃ C > 0, ∃ c > 0,
    ∀ κ R : ℝ, 0 ≤ κ → κ ≤ δ → 0 ≤ R → R ≤ R₀ →
    ∀ (a : ℝ) (hak : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ a*L →
    ∀ (n h : ℕ), h < n →
      let T := a*L
      let ht := mul_pos (ha hak) hL
      letI : Fact (0 < T) := ⟨ht⟩
      let P := nativeUVC3PinnedWrappedPlaneInputs T a unitTop (h+1) n
      let F := referenceUV_fermionFugacity ε h
      let Y := wrap T (diff (pl a unitTop h n) (pl a unitTop (h+1) n))
      ∀ d : ℕ,
        let S := (Finset.range (d+1)).filter (fun f => 2 ≤ f)
        let U := S.image (referenceUV_exteriorPrefix d)
        ∀ hf : ∀ u : U, 2 ≤ u.val.card,
          referenceUV_uvNormScale h * (∑' r, (ENNReal.ofReal R)^(r+2) *
            referenceUV_torusSelectedSteinerMass T κ F U (q := 0)
              (fun u χ β => nativeUVC3PinnedInputShellIncrement (r := r+2) T ht n h P χ u.val β
                (.inl ⟨0, by have hh := hf u; omega⟩) - Y u.val.card (hf u) β r)) ≤
            ENNReal.ofReal (C*Real.exp (-c*√L)) := by
  classical
  have hsmall₀ : √1000 * ε ≤ 1/64 :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) he.le).trans
      (hsmall.trans (by norm_num))
  obtain ⟨δp, hδp, R₀, hR₀, N, hN, Hcap⟩ := unitUnwrappedPlaneInputCap_on_compact
    K hK ha ε he hsmall₀
  obtain ⟨δg, B, C, c, hδg, hB, hC, hc, hcap, H⟩ :=
    nativeUVC3PinnedInputShellIncrement_selectedResidual_le δp hδp
  obtain ⟨amin, hamin, Hmin⟩ : ∃ x > 0, ∀ a ∈ K, x ≤ a := by
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
      exact ⟨x, ha hx, fun _ hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun a hm => (hne ⟨a,hm⟩).elim⟩
  let θ := 1/(1+C*N)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ₁ : θ ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  refine ⟨min δg (δp/2), lt_min hδg (half_pos hδp), θ*R₀, mul_pos hθ hR₀,
    8*B*N, by positivity, c*√(amin/4), by positivity, ?_⟩
  intro κ R hκ hκδ hR hRR a hak L hL hside n h hn T ht P f Y d S U hf
  letI : Fact (0 < T) := ⟨ht⟩
  let Γ := 10800 * (2 : ℝ)^(h+1)
  let μ := C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ))
  let τ := referenceUV_uvNormScale (h+1 : ℕ)
  let γ := ENNReal.ofReal R
  let A := referenceUV_fermionFugacity ε (h+1 : ℕ)
  let W (r l : ℕ) := unwrappedPlaneInputMass a unitTop n (h+1) (κ+c/2) A r l
  let J (z : ℝ≥0∞) := ∑' r, ∑' l, z^r * W r l
  have hτ₀ : τ ≠ 0 := by unfold τ referenceUV_uvNormScale; positivity
  have hκp : κ+c/2 ≤ δp := by
    have hh := hκδ.trans (min_le_right _ _)
    linarith
  have hcap' (R : ℝ) (hR : 0 ≤ R) (hRR : R ≤ R₀) (z : ℝ≥0∞) (hz : z ≤ 1) :
      τ * J (z*ENNReal.ofReal R) ≤ z * ENNReal.ofReal N := by
    refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun l => ?_)).trans
      (Hcap R hR hRR z hz a hak n (h+1) (by omega))
    exact mul_le_mul' le_rfl (unwrappedPlaneInputMass_mono a unitTop n (h+1) _ _ A hκp r l)
  have hcap₀ : J (ENNReal.ofReal R₀) < ⊤ := by
    have hh := hcap' R₀ hR₀.le le_rfl 1 le_rfl
    rw [one_mul, one_mul] at hh
    exact ENNReal.lt_top_of_mul_ne_top_right (hh.trans_lt ENNReal.ofReal_lt_top).ne hτ₀
  have hcapγ : τ * J γ ≤ ENNReal.ofReal θ * ENNReal.ofReal N := by
    have hh := hcap' (R/θ) (div_nonneg hR hθ.le)
      ((div_le_iff₀ hθ).mpr (by simpa only [mul_comm] using hRR)) (ENNReal.ofReal θ)
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hθ₁)
    rwa [← ENNReal.ofReal_mul hθ.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hθ.ne'] at hh
  have hbranch : ENNReal.ofReal (μ/Γ) * J γ ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hs := referenceUV_shellBranchingParameter_eq_scaled (C * (1000/10800)) ((h+1 : ℕ) : ℤ)
    have hs' : ENNReal.ofReal (μ/Γ) = ENNReal.ofReal (C/10800) * τ := by
      rw [show C*(1000/10800)/1000 = C/10800 by ring] at hs
      rw [← hs]
      congr 1
      unfold μ Γ
      rw [zpow_natCast]
      ring
    rw [hs', mul_assoc]
    refine (mul_le_mul' le_rfl hcapγ).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul (by positivity)]
    have hh : C/10800 * (θ*N) ≤ 1/2 := by
      rw [show C/10800 * (θ*N) = (C*N/10800)/(1+C*N) by unfold θ; ring]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg hC.le hN.le]
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])
  obtain ⟨hf₀, hA, hres, hres₁, hunary⟩ := residualFugacity_reserves ε he hsmall h
  let j (u : U) : Fin u.val.card ⊕ Fin 0 := .inl ⟨0, by have hh := hf u; omega⟩
  have hU : Set.InjOn Finset.card (↑U : Set (Finset (Fin (2*d)))) := by
    intro x hx y hy hxy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
    have hc (k : ℕ) (hk : k ∈ S) : (referenceUV_exteriorPrefix d k).card = k :=
      referenceUV_exteriorPrefix_card (by have hh := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)
    rw [hc f hf, hc g hg] at hxy
    rw [hxy]
  have hh := H a T (ha hak) ht hside unitTop n h hn κ hκ (hκδ.trans (min_le_left _ _))
    γ f A hf₀ hA hres hres₁ hunary hbranch
    (unwrappedPlaneInputTerm_lt_top a unitTop n (h+1) (κ+c/2) A R₀ hA hR₀ hcap₀)
    d U hU j
  dsimp only at hh
  have heq (r : ℕ) (u : U) (χ : Fin 0 → Bool) (β : Fin u.val.card → Bool × Bool) :
      nativeUVC3PinnedInputShellIncrement (r := r+2) T ht n h P χ u.val β (j u) -
        Y u.val.card (hf u) β r =
      nativeUVC3PinnedInputShellIncrement (r := r+2) T ht n h P Fin.elim0 u.val β (j u) -
        referenceUV_wrappedCoefficientReanchor T (j u)
          (nativeUVC3TopPlaneCoefficient (r := r+2) unitTop a h n Fin.elim0 β (j u) -
            nativeUVC3TopPlaneCoefficient (r := r+2) unitTop a (h+1) n Fin.elim0 β (j u)) := by
    rw [show χ = Fin.elim0 from Subsingleton.elim _ _]
    rfl
  change referenceUV_uvNormScale h * (∑' r, γ^(r+2) *
    referenceUV_torusSelectedSteinerMass T κ f U (q := 0)
      (fun u χ β => nativeUVC3PinnedInputShellIncrement (r := r+2) T ht n h P χ u.val β (j u) -
        Y u.val.card (hf u) β r)) ≤ _
  simp_rw [heq]
  have hscale : referenceUV_uvNormScale h = 4 * τ := by
    have hs : (h : ℤ) = ((h+1 : ℕ) : ℤ) - 1 := by omega
    rw [hs, referenceUV_uvNormScale_pred]
  rw [hscale]
  refine (mul_le_mul' le_rfl hh).trans ?_
  calc
    _ = 8 * (ENNReal.ofReal (B*Real.exp (-c*√(T/4))) * (τ * J γ)) := by
      change (4*τ) * (2 * (ENNReal.ofReal (B*Real.exp (-c*√(T/4))) * J γ)) = _
      rw [show (8 : ℝ≥0∞) = 4*2 by norm_num]
      ac_rfl
    _ ≤ 8 * (ENNReal.ofReal (B*Real.exp (-c*√(T/4))) * ENNReal.ofReal N) := by
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (hcapγ.trans ?_))
      simpa only [one_mul, ENNReal.ofReal_one] using
        mul_le_mul' (ENNReal.ofReal_le_ofReal hθ₁) (le_refl (ENNReal.ofReal N))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hs : √(amin/4) * √L ≤ √(T/4) := by
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        unfold T
        nlinarith [mul_le_mul_of_nonneg_right (Hmin a hak) hL.le]
      have hExp : Real.exp (-c*√(T/4)) ≤ Real.exp (-(c*√(amin/4))*√L) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hs hc.le])
      nlinarith [mul_le_mul_of_nonneg_left hExp (show 0 ≤ 8*B*N by positivity)]

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
