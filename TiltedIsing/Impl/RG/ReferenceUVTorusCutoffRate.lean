-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCutoffInduction
public import TiltedIsing.Impl.RG.ReferenceUVTorusCutoffAbsoluteInputs
import Mathlib.Tactic

/-! # Cutoff comparison for the actual full fermion norm -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A uniform absolute norm bound and the free bubble estimates give
the full ((3/4)^{N-h}) cutoff comparison. The radius of the comparison
disc is chosen from the numerical bounds before the volume or cutoffs. -/
theorem referenceUV_torusCutoffDecay_of_uniformNorm
    (κ ε ρ C C₀ B E V E₀ F : ℝ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hB : 0 < B) (hE : 0 ≤ E) (hV : 0 ≤ V) (hE₀ : 0 ≤ E₀) (hF : 0 ≤ F)
    (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (hLam' : 4*ENNReal.ofReal (C/1000)*ENNReal.ofReal B ≤ (1/16 : ℝ≥0∞)) :
    ∃ γ₀ > 0,
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
        (M N p : ℕ), N+p ≤ M →
        ∀ (v : ReferenceUVSquareTorus L → ℂ), Continuous v →
        (∀ z, v (-z) = v z) → (∀ z, ‖v z‖ ≤ C₀) →
        (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
          ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ ENNReal.ofReal E →
        (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ ENNReal.ofReal V →
        (∀ k : ℤ, 0 < k → k ≤ M → ∀ ω,
          (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k ω κ x ∂volume) ≤ ENNReal.ofReal (C*(2 : ℝ)^(-k))) →
        (∀ (k : ℤ) (i : ℕ), 0 ≤ k → k+(i:ℤ) ≤ M → ∀ ω,
          (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
            ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M k i ω) z‖ₑ) ≤
              ENNReal.ofReal E₀*referenceUV_uvNormScale k) →
        (∀ (h : ℤ) (n : ℕ), 0 ≤ h → h+(n:ℤ) = N → ∀ ω,
          (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
            ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) ω) z -
              referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n ω) z‖ₑ) ≤
                ENNReal.ofReal F*referenceUV_uvNormScale (N:ℤ)) →
        ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
        (∀ (k : ℤ) (i : ℕ), 0 ≤ k → k+(i:ℤ) ≤ M →
          referenceUV_uvNormScale k*referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ k)
            (referenceUV_torusSteinerInputMass L hL v M k i κ (referenceUV_fermionFugacity ε k)) ≤
              ENNReal.ofReal B) →
        ∀ (h : ℤ) (n : ℕ), 0 ≤ h → h+(n:ℤ) = N →
          referenceUV_torusNormalizedCutoffDifference L hL M h (n+p) n v κ ε ρ (ENNReal.ofReal γ) ≤
            ENNReal.ofReal ((2*B)*(3/4 : ℝ)^n) := by
  let φ := ENNReal.ofReal
  let b := φ B
  let c := φ C₀
  let H := φ (ρ⁻¹^4)*b
  let S := 8*φ F+1152*c*φ V*(H+φ (ρ⁻¹^4))
  let Y := 2*(4*φ E₀+576*c*φ V*H)
  let a := φ ((ρ*ε⁻¹^2)⁻¹)*b
  let a₂ := 2*c*φ ((ρ^2/ε^2)⁻¹)
  let a₄ := 2*c*φ ((ρ^2/ε^4)⁻¹)
  let a₃ := 1024*c*φ ((ρ^3/ε^2)⁻¹)
  let T := 2*(a₃+128*a)
  let K := φ (ε⁻¹^2)*a₂+φ (ε⁻¹^4)*(a₄+256*φ E*(T*a+a*T))+φ (ρ*ε⁻¹^2)*T
  let D := K*(1+S)
  have hYt : Y ≠ ⊤ := by unfold Y φ c H b; finiteness
  have hDt : D ≠ ⊤ := by
    have hft : S ≠ ⊤ := by unfold S H b c φ; finiteness
    have hTt : T ≠ ⊤ := by unfold T a a₃ b c φ; finiteness
    have ht : a ≠ ⊤ := by unfold a b φ; finiteness
    unfold D
    apply ENNReal.mul_ne_top _ (ENNReal.add_ne_top.mpr ⟨by norm_num,hft⟩)
    unfold K a₂ a₄ c φ
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by finiteness, by finiteness⟩, by finiteness⟩
  let B' := 2*B
  let R := 1+(35/16)*B'
  let γ₀ := min 1 (min ((256*(1+Y.toReal))⁻¹) (B'/(16*(1+D.toReal)*R)))
  have hγ₀ : 0 < γ₀ := by unfold γ₀ R B'; positivity
  refine ⟨γ₀,hγ₀,?_⟩
  intro L _ hL hL₁ M N p hM v hv hev hpot hedge hV' hEdge hFree hΔfree γ hγ hγ' hAbs
  have hγ₁ : γ ≤ 1 := hγ'.trans (min_le_left _ _)
  have hγ₁' : φ γ ≤ 1 := by exact (ENNReal.ofReal_le_ofReal hγ₁).trans_eq ENNReal.ofReal_one
  have hy : φ γ*128*Y ≤ 1/2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by unfold φ; finiteness) hYt) (by finiteness)).mp
    simp only [φ, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hγ]
    have hY : γ ≤ (256*(1+Y.toReal))⁻¹ := hγ'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h := mul_le_mul_of_nonneg_right hY (show 0 ≤ 256*(1+Y.toReal) by positivity)
    rw [inv_mul_cancel₀ (by positivity : 256*(1+Y.toReal) ≠ 0)] at h
    nlinarith only [h,hγ]
  have hRate : (γ*D.toReal)*(1+(35/16)*B') ≤ B'/16 := by
    have hR : γ ≤ B'/(16*(1+D.toReal)*R) := hγ'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hR' := (le_div_iff₀ (show 0 < 16*(1+D.toReal)*R by unfold R B'; positivity)).mp hR
    have hγR : 0 ≤ γ*R := by unfold R B'; positivity
    change (γ*D.toReal)*R ≤ B'/16
    nlinarith only [hR',hγR]
  let lam := ENNReal.ofReal (C/1000)
  have hLam₀ : lam*b ≤ 1/16 := by
    have h := (le_mul_of_one_le_left' (show (1 : ℝ≥0∞) ≤ 4 by norm_num) :
      lam*b ≤ 4*(lam*b))
    exact h.trans ((mul_assoc _ _ _).ge.trans hLam')
  have hLam : lam*b ≤ 1 := hLam₀.trans (by norm_num)
  have hLam₁ : (1/32 : ℝ≥0∞)+lam*b ≤ 1 := by
    apply (add_le_add le_rfl hLam₀).trans
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hA (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hn : h+(n:ℤ) ≤ M) :
      (∑' r, φ γ^r*referenceUV_torusOneSourceOrderMass r L hL M h n v κ) ≤ a :=
    referenceUV_torusOneSourceSeries_le_of_jointMass L hL M h n v hv κ ε ρ hε hρ (φ γ) b (hAbs h n hh hn)
  have hInputs (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hn : h+(n:ℤ) ≤ M) :
      (∑' r, φ γ^r*referenceUV_torusFourSourceOrderMass r L hL M h n v κ) ≤ referenceUV_uvNormScale h*H ∧
      (∑' r, φ γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ Y :=
    referenceUV_torusScalarAbsoluteInputs_of_jointMass L hL hL₁ M h n hh hn
      v hv hev κ ε ρ C C₀ hκ hε hρ hC hC₀ hpot hsmall (φ γ) b (φ V) (φ E₀)
      hγ₁' hLam hV' hEdge (fun k i hk hi => hAbs k i (hh.trans hk.le) (hi.le.trans hn)) (hFree h n hh hn) hy
  refine referenceUV_torusCutoffDecay_of_dangerousStep L hL hL₁ M N p hM v hv
    κ ε ρ C hκ hε hC hsmall (φ γ) B B' (γ*D.toReal) hB.le le_rfl (by positivity)
    hLam hLam' hRate hEdge hAbs ?_
  intro h n hh he
  have hn : h+(n:ℤ) ≤ M := by omega
  have hp : h+((n+p:ℕ):ℤ) ≤ M := by omega
  have hTail := (hInputs (N:ℤ) p (by positivity) (by omega)).1
  have heq : ENNReal.ofReal (γ*D.toReal) = φ γ*D := by
    unfold φ
    rw [ENNReal.ofReal_mul hγ, ENNReal.ofReal_toReal hDt]
  rw [heq]
  have HH := referenceUV_torusDangerousDifference_le_of_shellMemory L hL hL₁ M h n p hh hp v hv hev
    κ ε ρ C C₀ hκ hε hρ hC hC₀ hpot hsmall (φ γ) (φ E) (φ V) a Y H (φ F) b hγ₁'
    hLam₁ hLam hy hedge hV' (fun k hk hkM => hEdge k (hh.trans_lt hk) hkM)
    (fun k i hk hi => hAbs k i (hh.trans hk.le) hi)
    (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with e | e
      · rw [e]
        exact hA h n hh hn
      · rw [e]
        exact hA h (n+p) hh hp)
    (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with e | e
      · rw [e]
        exact (hInputs h n hh hn).2
      · rw [e]
        exact (hInputs h (n+p) hh hp).2)
    (by simpa only [he] using hΔfree h n hh he)
    (by simpa only [he] using hTail)
  dsimp only at HH ⊢
  rw [he] at HH
  exact HH

end TiltedIsing.Impl.RG
