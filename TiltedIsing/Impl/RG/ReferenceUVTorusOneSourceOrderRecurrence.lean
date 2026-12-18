-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceProductMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceDerivativePinned
import TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerTrace
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # The actual marked one-source order recurrence -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The orderwise mass of the three-source quadratic trace input. -/
@[expose] noncomputable def referenceUV_torusThreeSourceQuadraticOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 3 → Bool, ∑ α : Fin 2 → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inl 0)).variation

set_option backward.isDefEq.respectTransparency false in
/-- The exact one-source derivative identity bounds each marked order by a trace
input and a convolution with the smoothed scalar family. -/
theorem referenceUV_torusOneSourceOrderMass_succ_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let t (k : ℕ) := referenceUV_torusOneSourceOrderMass k L hL M h n v κ
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    t (r+1) ≤ 1024*ENNReal.ofReal C*referenceUV_torusThreeSourceQuadraticOrderMass r L hL M h n v κ +
      128 * ∑ k ∈ Finset.range (r+1), t k*y (r-k) := by
  classical
  intro t y
  let j : Fin 2 ⊕ Fin 1 := .inl 0
  let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
  let T := referenceUV_torusThreeSourceQuadraticOrderMass r L hL M h n v κ
  let E := ∑ k ∈ Finset.range (r+1), t k*y (r-k)
  have hswap : (∑ k ∈ Finset.range (r+1), y k*t (r-k)) = E := by
    unfold E
    let F (k : ℕ) := y k*t (r-k)
    rw [← Finset.sum_range_reflect F (r+1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    change y (r+1-1-k)*t (r-(r+1-1-k)) = _
    rw [Nat.add_sub_cancel, show r-(r-k) = k by omega, mul_comm]
  have hx (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
      (∫⁻ x, w x ∂(referenceUV_torusCoefficient (r := r+1) L hL v χ α M h n (.inr 0)).variation) ≤
        32*ENNReal.ofReal C*T+4*E := by
    let U := referenceUV_torusCoefficient (r := r+1) L hL v χ α M h n j
    let A := referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n j
    let P := referenceUV_torusPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L hL M h n v χ α j
    let Q := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L hL M h n v χ α j
    let m (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂μ.variation
    let c : ℂ := (↑(r+1) : ℂ)
    letI : Nonempty (Fin ((r+1)+1)) := ⟨⟨0,by omega⟩⟩
    have hframe := referenceUV_torusCoefficient_steinerMass_reanchor (r := r+1) L hL v hv χ α
      M h n κ (.inr 0) j
    change _ = m U at hframe
    rw [hframe]
    have he : c • U = A+(2 : ℂ) • (P+Q) :=
      referenceUV_torusOneSource_couplingDerivative r L hL M h n hM v hv hev χ α j
    have hadd (S R : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) : m (S+R) ≤ m S+m R :=
      (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
    have hs (d : ℕ) (S : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) :
        m ((d : ℂ) • S) = (d : ℝ≥0∞) * m S := by
      unfold m
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
      rfl
    have hPQ := referenceUV_torusOneSourceProduct_mass_le r L hL M h n v hv hev κ hκ χ α 0
    change m P ≤ E ∧ m Q ≤ _ at hPQ
    rw [hswap] at hPQ
    have hA : m A ≤ 32*ENNReal.ofReal C*T := by
      let χ' : Fin 3 → Bool := fun i => Fin.addCases χ (fun j : Fin 2 => decide (j = 0)) i
      let b := (3 : ℕ).choose (Finset.univ.filter fun i => χ' i = true).card
      let Z := referenceUV_torusCoefficient (r := r) L hL v χ' α M h n (.inl 0)
      let F (c' : Fin 3 → Bool) (d' : Fin 2 → Bool × Bool) :=
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x
          ∂(referenceUV_torusCoefficient (r := r) L hL v c' d' M h n (.inl 0)).variation
      let qp := (Finset.univ.filter fun i => χ i = true).card
      let qn := (Finset.univ.filter fun i => χ i = false).card
      have hp : qp ≤ 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
      have hn : qn ≤ 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
      have hB : b ≤ 8 := Nat.choose_le_two_pow _ _
      have hZ : F χ' α ≤ T := calc
        _ ≤ ∑ d', F χ' d' := Finset.single_le_sum (f := F χ') (fun _ _ => zero_le) (Finset.mem_univ α)
        _ ≤ ∑ c', ∑ d', F c' d' :=
          Finset.single_le_sum (f := fun c' => ∑ d', F c' d') (fun _ _ => zero_le) (Finset.mem_univ χ')
      have hC' : ENNReal.ofReal ((qp+1 : ℝ)*(qn+1 : ℝ)*C) ≤ 4*ENNReal.ofReal C := by
        have hp' : (qp : ℝ)+1 ≤ 2 := by exact_mod_cast (show qp+1 ≤ 2 by omega)
        have hn' : (qn : ℝ)+1 ≤ 2 := by exact_mod_cast (show qn+1 ≤ 2 by omega)
        have h : (qp+1 : ℝ)*(qn+1 : ℝ) ≤ 4 := by
          calc
            _ ≤ (2 : ℝ)*2 := mul_le_mul hp' hn' (by positivity) (by norm_num)
            _ = _ := by norm_num
        exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hC)).trans_eq
          (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num)
      have hFin : IsFiniteMeasure Z.variation :=
        referenceUV_torusCoefficient_finiteVariation (r := r) L hL v χ' α M h n _
      have : IsFiniteMeasure ((b : ℂ) • Z).variation := by
        rw [VectorMeasure.variation_smul]
        infer_instance
      have hTr := referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hbound
        χ j κ hκ ((b : ℂ) • Z)
      change m A ≤ ENNReal.ofReal ((qp+1 : ℝ)*(qn+1 : ℝ)*C) *
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂((b : ℂ) • Z).variation at hTr
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast] at hTr
      have hm : (4*ENNReal.ofReal C)*(8*T) = 32*ENNReal.ofReal C*T := by
        rw [show (32 : ℝ≥0∞) = 4*8 by norm_num]
        ac_rfl
      exact hTr.trans ((mul_le_mul' hC' (mul_le_mul' (by exact_mod_cast hB) hZ)).trans_eq hm)
    have h1 : (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ r+1 by omega)
    calc
      m U ≤ (↑(r+1 : ℕ) : ℝ≥0∞)*m U := le_mul_of_one_le_left' h1
      _ = m (A+(2 : ℂ) • (P+Q)) := (hs (r+1) U).symm.trans (congrArg m he)
      _ ≤ m A+m ((2 : ℂ) • (P+Q)) := hadd _ _
      _ ≤ _ := by
        rw [show m ((2 : ℂ) • (P+Q)) = 2*m (P+Q) from hs 2 _]
        exact add_le_add hA (((mul_le_mul' le_rfl (hadd P Q)).trans
          (mul_le_mul' le_rfl (add_le_add hPQ.1 hPQ.2))).trans_eq (by ring))
  unfold t referenceUV_torusOneSourceOrderMass
  calc
    _ ≤ ∑ _χ : Fin 1 → Bool, ∑ _α : Fin 2 → Bool × Bool, (32*ENNReal.ofReal C*T+4*E) :=
      Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => hx χ α
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_prod, nsmul_eq_mul, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat]
      change 2*(16*(32*ENNReal.ofReal C*T+4*E)) = _
      change 2*(16*(32*ENNReal.ofReal C*T+4*E)) = 1024*ENNReal.ofReal C*T+128*E
      ring

end TiltedIsing.Impl.RG
