-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarComparisonBounds
public import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarCutoff
import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarCutoff
import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.Tactic

/-! # Coefficient bounds for the tested quadratic scalar

The absolute series estimate in the proof of the quadratic analyticity
gives a geometric coefficient bound for the vacuum trace.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace TiltedIsing.Impl.RG

/-- The tested quadratic coefficient admits an absolute geometric majorant
on a coupling disc whose radius is fixed before the volume. -/
theorem referenceUV_torusQuadraticPairing_coeffBound
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∀ vInf v₁ v₂ : ℝ, 0 ≤ vInf → 0 ≤ v₁ → 0 ≤ v₂ →
      ∃ R : ℝ≥0, 0 < R ∧
        ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
          ∀ (v : ReferenceUVSquareTorus L → ℂ),
            ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v →
            ∀ F : ReferenceUVSquareTorus L → ℂ, Continuous F →
              ContDiff ℝ 2 (F ∘ referenceUV_toSquareTorus L) →
              ∀ (A₀ : ℝ), 0 ≤ A₀ →
                (∀ x, ‖iteratedFDeriv ℝ 2 (F ∘ referenceUV_toSquareTorus L) x‖ ≤ A₀) →
                ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ N,
                  (∑' r, (R : ℝ≥0∞)^r *
                    referenceUV_torusTestedScalarOrderMass r L hL N 0 N v F) ≤ A := by
  obtain ⟨κ,hκ,ρ,hρ,C,hC,A,hA,hEdge,hBubble,H⟩ := referenceUV_torusUniformComparison ε hε hsmall
  refine ⟨κ,hκ,?_⟩
  intro vInf v₁ v₂ hInf h₁ h₂
  obtain ⟨γ₀,hγ₀,K,hK,d,hd,hlam,hcmp⟩ := H vInf v₁ v₂ hInf h₁ h₂
  let B := ENNReal.ofReal (K+d)
  let T := ENNReal.ofReal (ρ⁻¹^4)*(4*B)
  let E := ENNReal.ofReal (v₂*A)
  let V := ENNReal.ofReal v₁
  let Y := 2*(4*E+576*ENNReal.ofReal vInf*V*T)
  have hYt : Y ≠ ⊤ := by unfold Y E V T B; finiteness
  let U := min 1 (min γ₀ ((256*(1+Y.toReal))⁻¹))
  have hU : 0 < U := by unfold U; positivity
  let R : ℝ≥0 := ⟨U,hU.le⟩
  let γ := (R : ℝ≥0∞)
  have hγ : ENNReal.ofReal U = γ := @ENNReal.ofReal_coe_nnreal R
  have hU₁ : U ≤ 1 := min_le_left _ _
  have hU₂ : U ≤ γ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₁ : γ ≤ 1 := hγ ▸ ((ENNReal.ofReal_le_ofReal hU₁).trans_eq ENNReal.ofReal_one)
  have hγY : γ*128*Y ≤ 1/2 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    have hX : U ≤ (256*(1+Y.toReal))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have hx := mul_le_mul_of_nonneg_right hX (show 0 ≤ 256*(1+Y.toReal) by positivity)
    rw [inv_mul_cancel₀ (by positivity : 256*(1+Y.toReal) ≠ 0)] at hx
    rw [← hγ]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hU.le,
      ENNReal.toReal_ofNat, ENNReal.toReal_one]
    nlinarith only [hx,hU]
  have hl : ENNReal.ofReal (C/1000)*B ≤ 1/16 :=
    (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
      ((mul_assoc _ _ _).ge.trans hlam)
  refine ⟨R,hU,?_⟩
  intro L _ hL hL₁ v hv F hF hF' A₀ hA₀ hess
  have Pack (M : ℕ) := hcmp L hL hL₁ M v hv U hU.le hU₂
  simp only [hγ] at Pack
  have hDelta (M : ℕ) (k : ℤ) (i p : ℕ) (hk : 0 ≤ k) (hm : k+((i+p:ℕ):ℤ) ≤ M) :
      referenceUV_torusNormalizedCutoffDifference L hL M k (i+p) i v κ ε ρ γ ≤
        (2*B)*(3/4 : ℝ≥0∞)^i := by
    have H := (Pack M).2 k i p hk hm
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at H
    have hc : ENNReal.ofReal (3/4 : ℝ) = (3/4 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num
    simpa [B, hc] using H
  have hf (M n p : ℕ) (hm : n+p ≤ M) (c : Bool) :=
    hBubble L hL hL₁ M 0 n p (by norm_num)
      (by simpa using (show ((n+p:ℕ):ℤ) ≤ M by exact_mod_cast hm)) v vInf v₁ v₂ hv c
  have hFour (M n : ℕ) (hn : n ≤ M) :=
    referenceUV_torusHigherScalarBounds_of_uniformComparison L hL hL₁ M n hn
      v hv.continuous κ ε ρ C hκ.le hε hρ hC.le hsmall γ B hl (hEdge L hL hL₁ M)
      (fun k i hk hi => ((Pack M).1 k i hk hi).2) (hDelta M) (by decide : 3 ≤ 4) (1 : Fin 4)
  have hα (G : (Fin 0 → Bool × Bool) → ℝ≥0∞) : (∑ a, G a) = G Fin.elim0 :=
    Fintype.sum_eq_single Fin.elim0 (fun a ha => (ha (Subsingleton.elim a Fin.elim0)).elim)
  have hT (M n : ℕ) (hn : n ≤ M) :
      (∑' r, γ^r*referenceUV_torusFourSourceOrderMass r L hL M 0 n v κ) ≤ T := by
    simpa only [referenceUV_uvScalarSeries, referenceUV_torusFourSourceOrderMass, T, hα] using (hFour M n hn).1
  have hSm (M n : ℕ) (hm : n ≤ M) :
      (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M 0 n v hv.continuous κ) ≤ Y := by
    have hb (c : Bool) := hf M 0 n (by simpa using hm) c
    simp only [Nat.zero_add, Nat.cast_zero, add_zero, referenceUV_smoothBubble_empty, sub_zero,
      referenceUV_uvNormScale, mul_zero, zpow_zero, ENNReal.ofReal_one, mul_one] at hb
    have H := referenceUV_torusSmoothedScalarOrderSeries_le_of_fourSourceMass L hL M 0 n
      (by simpa using (show (n:ℤ) ≤ M by exact_mod_cast hm)) v hv.continuous hv.even
      vInf hInf hv.supNorm κ hκ.le γ E T hb (hT M n hm)
    dsimp only at H
    have hY : 2*(4*E+γ*(576*ENNReal.ofReal vInf*
        (∫⁻ x, referenceUV_torusScalarEdgeWeight L κ x ∂(volume.withDensityᵥ v).variation)*T)) ≤ Y := by
      unfold Y
      grw [hv.variation, hγ₁]
      rw [one_mul]
    have hm' : γ*64*(2*(4*E+γ*(576*ENNReal.ofReal vInf*
        (∫⁻ x, referenceUV_torusScalarEdgeWeight L κ x ∂(volume.withDensityᵥ v).variation)*T))) ≤ 1/2 := (mul_le_mul' (le_rfl (a := γ*64)) hY).trans
      ((mul_le_mul' (mul_le_mul' (le_rfl (a := γ)) (by norm_num : (64:ℝ≥0∞) ≤ 128)) le_rfl).trans hγY)
    exact (H hm').trans hY
  obtain ⟨C₀,hC₀,hfree⟩ := referenceUV_torusTestedScalarDifferenceOrderMass_zero_le 1 (by norm_num)
  obtain ⟨z,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.norm.continuousOn
  let K₀ := ‖F z‖ₑ
  have hK₀ (x : ReferenceUVSquareTorus L) : ‖F x‖ₑ ≤ K₀ := by
    unfold K₀
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hz.2 (Set.mem_univ x))
  let β := 4*ENNReal.ofReal (A₀*C₀)
  let b := 576*ENNReal.ofReal vInf*K₀*T
  refine ⟨2*(β+γ*b), by unfold β b T B K₀; finiteness, fun N => ?_⟩
  have hp := hfree L hL N 0 0 N (by norm_num) (by simp) (by simpa using hL₁)
    v F hv.continuous hv.even hF hF' A₀ hA₀ hess
  have hp' : referenceUV_torusTestedScalarDifferenceOrderMass 0 L hL N 0 N 0 v F ≤ β := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add, zpow_zero, inv_one, one_pow,
      mul_one, β] using hp
  have hs : γ*64*Y ≤ 1/2 := by
    exact (mul_le_mul' (mul_le_mul' (le_rfl (a := γ)) (by norm_num : (64 : ℝ≥0∞) ≤ 128))
      le_rfl).trans hγY
  exact referenceUV_torusTestedScalarSeries_le_of_fourSourceMass L hL N 0 N
    (by simp) v F hv.continuous hF hv.even vInf hInf hv.supNorm K₀ hK₀ κ hκ.le γ β T Y hp'
    (hT N N le_rfl) (hSm N N le_rfl) hs

/-- A twice continuously differentiable lift of a periodic test has
bounded second derivative at each fixed torus side. -/
theorem referenceUV_torusLift_hessian_bounded (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (F : ReferenceUVSquareTorus L → ℂ)
    (hF : ContDiff ℝ 2 (F ∘ referenceUV_toSquareTorus L)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖iteratedFDeriv ℝ 2 (F ∘ referenceUV_toSquareTorus L) x‖ ≤ A := by
  let Q := referenceUV_toSquareTorus L
  let G := F ∘ Q
  have hG : Continuous (iteratedFDeriv ℝ 2 G) := hF.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (L/2)).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun x => ?_⟩
  let y := referenceUV_squareCellLift L (Q x)
  have hy : Q y = Q x := referenceUV_squareCellLift_quotient L (Q x)
  have hshift (z : ℝ × ℝ) : G (z+(x-y)) = G z := by
    have ha : Q (z+(x-y)) = Q z + (Q x-Q y) := by
      exact Prod.ext
        ((AddCircle.coe_add L z.1 (x.1-y.1)).trans (congrArg ((z.1 : AddCircle L) + ·)
          (AddCircle.coe_sub L x.1 y.1)))
        ((AddCircle.coe_add L z.2 (x.2-y.2)).trans (congrArg ((z.2 : AddCircle L) + ·)
          (AddCircle.coe_sub L x.2 y.2)))
    unfold G
    simp only [Function.comp_apply, ha, hy, sub_self, add_zero]
  have hd : iteratedFDeriv ℝ 2 G x = iteratedFDeriv ℝ 2 G y := by
    have H := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := G) 2 (x-y) y
    rw [show (fun z => G (z+(x-y))) = G from funext hshift,
      show y+(x-y) = x by abel] at H
    exact H.symm
  rw [hd]
  apply (hA y ?_).trans (le_max_left _ _)
  rw [Metric.mem_closedBall, dist_zero_right, referenceUV_squareCellLift_norm L hL, Prod.norm_def]
  rw [max_le_iff]
  exact ⟨by simpa [abs_of_pos hL] using AddCircle.norm_le_half_period L hL.ne' (x := (Q x).1),
    by simpa [abs_of_pos hL] using AddCircle.norm_le_half_period L hL.ne' (x := (Q x).2)⟩

end TiltedIsing.Impl.RG
