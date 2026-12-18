-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCanonicalDefect
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # The carry term of the source-free quotient defect norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The source-free joint norm of the actual weighted quotient defect. -/
@[expose] noncomputable def referencePlanar_p115_sourceFreeDefectNorm
    (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (N : ℕ)
    (σ δ ε : ℝ) [Fact (0 < σ*L)] (γ : ℝ≥0∞) : ℝ≥0∞ :=
  referenceUV_uvNormScale h * referenceUV_uvJointMass γ 0
    (referencePlanar_p115_inputMass (referenceUV_fermionFugacity ε h)
      (referencePlanar_p115_defectVariation w L hL v M h N σ δ))

/-- Changing the shell scale costs at most the factor four of the
degree-independent normalization on the carried defect. The single
shell increment is added with the new fermion fugacity. -/
theorem referencePlanar_p115_sourceFree_carry_le
    (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (N : ℕ)
    (σ σ' δ ε : ℝ) [Fact (0 < σ*L)] [Fact (0 < σ'*L)]
    (hσ : 0 < σ) (hσ' : 0 < σ') (hσle : σ' ≤ σ)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (γ : ℝ≥0∞) :
    let A := referenceUV_fermionFugacity ε h
    let a := referenceUV_fermionFugacity ε (h-1)
    let X (k : ℤ) (m : ℕ) (s : ℝ) [Fact (0 < s*L)] :=
      referencePlanar_p115_defectVariation w L hL v M k m s δ
    let D (k : ℤ) (m : ℕ) (s : ℝ) [Fact (0 < s*L)] :=
      referencePlanar_p115_sourceFreeDefectNorm w L hL v M k m s δ ε γ
    let χ : Fin 0 → Bool := Fin.elim0
    let K (r f : ℕ) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) (k : ℤ) (m : ℕ) :=
      referenceUV_torusCoefficient (r := r) L hL v χ α M k m j -
        referenceUV_wrappedCoefficientReanchor L j (referencePlanar_widthCoefficient (r := r) w χ α k m j)
    let U := referencePlanar_p115_canonicalExteriors
    let E := ∑' r, γ^r * ∑ u : U r, ENNReal.ofReal (a^u.val.card) *
      ∑ α : Fin u.val.card → Bool × Bool,
        let j := referencePlanar_p115_canonicalPin r u
        ∫⁻ x, referenceUV_torusSteinerWeight (σ*L) δ (fun i => σ • x i)
          ∂(K r u.val.card α j (h-1) (1+N) - K r u.val.card α j h N).variation
    D (h-1) (1+N) σ' ≤ 4 * (D h N σ + referenceUV_uvNormScale h * E) := by
  classical
  intro A a X D χ K U E
  let τ := referenceUV_uvNormScale h
  have hA : 0 ≤ A := by dsimp [A, referenceUV_fermionFugacity]; positivity
  have ha : 0 ≤ a := by dsimp [a, referenceUV_fermionFugacity]; positivity
  have haA : a ≤ A := by
    change referenceUV_fermionFugacity ε (h-1) ≤ A
    rw [referenceUV_fermionFugacity_pred]
    exact div_le_self hA (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num))
  have collapse (Y : ℕ → ℕ → ℕ → ℝ≥0∞) :
      referenceUV_uvJointMass γ 0 Y = ∑' r, γ^r * ∑' f, Y r 0 f := by
    unfold referenceUV_uvJointMass
    apply tsum_congr
    intro r
    rw [tsum_eq_single 0]
    · simp only [pow_zero, mul_one, ENNReal.tsum_mul_left]
    · intro q hq
      simp [zero_pow hq]
  let norm (k : ℤ) (m : ℕ) (s F : ℝ) [Fact (0 < s*L)] (r : ℕ) :=
    ∑ u : U r, ENNReal.ofReal (F^u.val.card) *
      ∑ α : Fin u.val.card → Bool × Bool,
        X k m s r 0 u.val.card χ α (referencePlanar_p115_canonicalPin r u)
  have hnorm (k : ℤ) (m : ℕ) (s : ℝ) [Fact (0 < s*L)] :
      D k m s = referenceUV_uvNormScale k *
        ∑' r, γ^r * norm k m s (referenceUV_fermionFugacity ε k) r := by
    dsimp only [D, referencePlanar_p115_sourceFreeDefectNorm]
    rw [collapse]
    congr 1
    apply tsum_congr
    intro r
    exact congrArg (fun y => γ^r * y)
      (referencePlanar_p115_canonicalDefectMass_eq w L hL v M k m s δ
        (referenceUV_fermionFugacity ε k) r).symm
  let err (r : ℕ) := ∑ u : U r, ENNReal.ofReal (a^u.val.card) *
    ∑ α : Fin u.val.card → Bool × Bool,
      let j := referencePlanar_p115_canonicalPin r u
      ∫⁻ x, referenceUV_torusSteinerWeight (σ*L) δ (fun i => σ • x i)
        ∂(K r u.val.card α j (h-1) (1+N) - K r u.val.card α j h N).variation
  have hnormStep (r : ℕ) :
      norm (h-1) (1+N) σ' a r ≤ norm h N σ A r + err r := by
    dsimp only [norm, err]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    let j := referencePlanar_p115_canonicalPin r u
    let F := u.val.card
    let old (α : Fin F → Bool × Bool) := K r F α j h N
    let new (α : Fin F → Bool × Bool) := K r F α j (h-1) (1+N)
    let W (x : (Fin F ⊕ Fin 0) → ℝ × ℝ) :=
      referenceUV_torusSteinerWeight (σ*L) δ (fun i => σ • x i)
    let W' (x : (Fin F ⊕ Fin 0) → ℝ × ℝ) :=
      referenceUV_torusSteinerWeight (σ'*L) δ (fun i => σ' • x i)
    have hpt (α : Fin F → Bool × Bool) :
        (∫⁻ x, W' x ∂(new α).variation) ≤
          (∫⁻ x, W x ∂(old α).variation) + ∫⁻ x, W x ∂(new α - old α).variation := by
      let : Nonempty (Fin F ⊕ Fin 0) := ⟨j⟩
      have hw : W' ≤ W := referencePlanar_scaledTorusSteinerWeight_mono L σ' σ δ
        hL hσ' hσ hσle hδ
      calc
        _ ≤ ∫⁻ x, W x ∂(new α).variation := lintegral_mono hw
        _ ≤ ∫⁻ x, W x ∂((old α).variation + (new α - old α).variation) := by
          apply lintegral_mono' _ le_rfl
          have he : new α = old α + (new α - old α) := by abel
          nth_rw 1 [he]
          exact VectorMeasure.variation_add_le
        _ = _ := lintegral_add_measure _ _ _
    change ENNReal.ofReal (a^F) * (∑ α, ∫⁻ x, W' x ∂(new α).variation) ≤
      ENNReal.ofReal (A^F) * (∑ α, ∫⁻ x, W x ∂(old α).variation) +
        ENNReal.ofReal (a^F) * ∑ α, ∫⁻ x, W x ∂(new α - old α).variation
    calc
      _ ≤ ENNReal.ofReal (a^F) * ∑ α, ((∫⁻ x, W x ∂(old α).variation) +
          ∫⁻ x, W x ∂(new α - old α).variation) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => hpt α)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, mul_add]
        exact add_le_add (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha haA F)) le_rfl) le_rfl
  rw [hnorm, hnorm, referenceUV_uvNormScale_pred]
  calc
    _ ≤ (4*τ) * ∑' r, γ^r * (norm h N σ A r + err r) :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hnormStep r))
    _ = _ := by
      simp only [mul_add, ENNReal.tsum_add, ← mul_assoc]
      rfl

end TiltedIsing.Impl.RG
