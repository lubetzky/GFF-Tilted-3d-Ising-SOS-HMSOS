-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformComparison
import TiltedIsing.Impl.RG.ReferenceUVTorusBareQuarticEndpoint
import Mathlib.Tactic

/-! # Fixed spatial exponent for the torus comparison -/

public section
open MeasureTheory
open scoped ENNReal NNReal ContDiff
namespace TiltedIsing.Impl.RG

/-- The spatial exponent comes from shell and bubble budgets and is fixed
before the auxiliary degree reserve is chosen. -/
theorem referencePlanar_torusComparison_fixedExponent :
    ∃ κ > 0, ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000*ε ≤ 1/64 →
    ∃ ρ > 0, ∃ C > 0, ∃ A > 0,
      (∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (M : ℕ) (k : ℤ), 0 < k → k ≤ M →
        ∀ c, (∫⁻ x, referenceUV_torusShellEdgeMass L hL M k c κ x ∂volume) ≤
          ENNReal.ofReal (C*(2 : ℝ)^(-k))) ∧
      (∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (M : ℕ) (h : ℤ) (n p : ℕ),
        0 ≤ h → h+((n+p : ℕ):ℤ) ≤ M → ∀ (v : ReferenceUVSquareTorus L → ℂ) (vInf v₁ v₂ : ℝ),
        ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v → ∀ c,
          (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
            ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) c) z -
              referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n c) z‖ₑ) ≤
            ENNReal.ofReal (v₂*A)*referenceUV_uvNormScale (h+(n:ℤ))) ∧
      ∀ vInf v₁ v₂ : ℝ, 0 ≤ vInf → 0 ≤ v₁ → 0 ≤ v₂ →
        ∃ γ₀ > 0, ∃ K ≥ 0, ∃ d > 0,
          4*ENNReal.ofReal (C/1000)*ENNReal.ofReal (K+d) ≤ (1/16 : ℝ≥0∞) ∧
          ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (M : ℕ) (v : ReferenceUVSquareTorus L → ℂ),
            ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v → ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
            (∀ (h : ℤ) (n : ℕ), 0 ≤ h → h+(n:ℤ) ≤ M →
              let m := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
              let ζ := referenceUV_sourceFugacity ρ h
              let τ := referenceUV_uvNormScale h
              τ*referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ) ζ m ≤ ENNReal.ofReal K ∧
                τ*referenceUV_uvJointMass (ENNReal.ofReal γ) ζ m ≤ ENNReal.ofReal (K+d)) ∧
            (∀ (h : ℤ) (n p : ℕ), 0 ≤ h → h+((n+p:ℕ):ℤ) ≤ M →
              referenceUV_torusNormalizedCutoffDifference L hL M h (n+p) n v κ ε ρ (ENNReal.ofReal γ) ≤
                ENNReal.ofReal (2*(K+d)*(3/4 : ℝ)^n)) := by
  obtain ⟨κ,hκ,C,hC,A,hA,hs,hb⟩ := referenceUV_torusShellAndBubbleBudgets
  refine ⟨κ, hκ, ?_⟩
  intro ε hε hsmall
  obtain ⟨B₂,h₂⟩ := referenceUV_torusOneSourceOrderMass_zero_uniform
  obtain ⟨B₄,h₄⟩ := referenceUV_torusCoefficient_bareQuartic_summedNorm_le
  let ρ := referenceUV_sourceRadius ε (C/1000) (B₂ : ℝ)
  have hρ : 0 < ρ := by unfold ρ referenceUV_sourceRadius; positivity
  have hbub (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (n p : ℕ)
      (hh : 0 ≤ h) (hM : h+((n+p : ℕ):ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ)
      (vInf v₁ v₂ : ℝ) (H : ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v) (c : Bool) :
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
        ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h (n+p) c) z -
          referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n c) z‖ₑ) ≤
        ENNReal.ofReal (v₂*A)*referenceUV_uvNormScale (h+(n:ℤ)) := by
    obtain ⟨hd,D,hm,hD,hD₂⟩ := H.hessian
    have h := hb L hL hL₁ M h n p hh hM v H.continuous hd D hm hD c
    rw [mul_comm v₂ A, ENNReal.ofReal_mul hA.le, mul_comm (ENNReal.ofReal A)]
    exact h.trans (mul_le_mul' (mul_le_mul' hD₂ le_rfl) le_rfl)
  refine ⟨ρ,hρ,C,hC,A,hA,hs,?_,?_⟩
  · intro L _ hL hL₁ M h n p hh hM v vInf v₁ v₂ H c
    exact hbub L hL hL₁ M h n p hh hM v vInf v₁ v₂ H c
  · intro vInf v₁ v₂ hInf h₁ h₂'
    let F := v₂*A
    have hF : 0 ≤ F := mul_nonneg h₂' hA.le
    obtain ⟨_,γa,hγa,K,hK,d,hd,hlam,ha⟩ :=
      referenceUV_torusUniformCutoffBounds_of_potentialBounds κ ε C vInf v₁ F v₁ (B₂ : ℝ) ((B₄ : ℝ)*v₁)
        hκ.le hε hC.le hInf h₁ hF h₁ B₂.coe_nonneg (mul_nonneg B₄.coe_nonneg h₁) hsmall
    have hlam' : 4*ENNReal.ofReal (C/1000)*ENNReal.ofReal (K+d) ≤ (1/16 : ℝ≥0∞) := by
      rwa [ENNReal.ofReal_add hK hd.le]
    obtain ⟨γb,hγb,hb⟩ := referenceUV_torusCutoffDecay_of_uniformNorm κ ε ρ C vInf (K+d) v₁ v₁ F F
      hκ.le hε hρ hC.le hInf (by linarith) h₁ h₁ hF hF hsmall hlam'
    refine ⟨min γa γb,lt_min hγa hγb,K,hK,d,hd,hlam',?_⟩
    intro L _ hL hL₁ M v H γ hγ hγ₀
    have hv := H.continuous
    have he := H.even
    have hedge := (referenceUV_torusPotentialEdgeBudget_eq L κ v hv he).le.trans H.variation
    have hfree (h : ℤ) (m : ℕ) (hh : 0 ≤ h) (hM : h+(m:ℤ) ≤ M) (c : Bool) :
        (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
          ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h m c) z‖ₑ) ≤
          ENNReal.ofReal F*referenceUV_uvNormScale h := by
      simpa only [Nat.zero_add, Nat.cast_zero, add_zero, referenceUV_smoothBubble_empty, sub_zero] using
        hbub L hL hL₁ M h 0 m hh (by simpa using hM) v vInf v₁ v₂ H c
    have hBare4 (h : ℤ) (m : ℕ) (_ : 0 ≤ h) (hM : h+(m:ℤ) ≤ M) :
        referenceUV_torusNoSourceOrderMass 1 L hL M h m v κ (0 : Fin 4) ≤
          ENNReal.ofReal ((B₄ : ℝ)*v₁) := by
      unfold referenceUV_torusNoSourceOrderMass
      rw [ENNReal.ofReal_mul B₄.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact (h₄ L hL κ hκ.le M h m hM v hv he (.inl 0)).trans (mul_le_mul' le_rfl hedge)
    have hAbs (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h+(n:ℤ) ≤ M) :=
      ha L hL hL₁ M v hv he H.supNorm H.variation hedge (hs L hL hL₁ M) hfree
        (fun k m _ _ => by simpa using h₂ L hL M k m v κ) hBare4 γ hγ
        (hγ₀.trans (min_le_left _ _)) n h hh hM
    refine ⟨?_,?_⟩
    · intro h n hh hM
      simpa only [ENNReal.ofReal_add hK hd.le] using hAbs h n hh hM
    · intro h n p hh hp
      let N := (h+(n:ℤ)).toNat
      have hN : (N : ℤ) = h+(n:ℤ) := Int.toNat_of_nonneg (by omega)
      have hNp : N+p ≤ M := by omega
      have H' := hb L hL hL₁ M N p hNp v hv he H.supNorm hedge H.variation (hs L hL hL₁ M) hfree
        (fun k m hk hkm c => by
          have hm : k+((m+p:ℕ):ℤ) ≤ M := by omega
          simpa only [hkm] using hbub L hL hL₁ M k m p hk hm v vInf v₁ v₂ H c)
        γ hγ (hγ₀.trans (min_le_right _ _))
        (fun k m hk hm => by simpa only [ENNReal.ofReal_add hK hd.le] using (hAbs k m hk hm).2)
        h n hh hN.symm
      exact H'

end TiltedIsing.Impl.RG
