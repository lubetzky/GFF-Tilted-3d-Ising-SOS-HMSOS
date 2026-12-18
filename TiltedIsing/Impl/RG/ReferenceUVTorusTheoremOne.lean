-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformComparison
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceFreeSmallness
public import TiltedIsing.Impl.RG.ReferenceUVTorusImprovedScaleBounds
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarComparisonBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarScaleBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusCutoffAbsoluteInputs
import Mathlib.Tactic

/-! # The reference bounds on the actual reference torus coefficients

The reference bounds are four uniform estimates on the coefficients of the reference effective
action: item 1 bounds the irrelevant, dangerous and source-free parts of the joint coefficient norm,
item 2 the improved kernels, item 3 the scalar increments, and item 4 the cutoff differences.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- Item 1 of the reference bounds on the common uniform cutoff disc. The three
bounds are the irrelevant, dangerous, and source-free parts of the
actual joint coefficient norm. -/
theorem referenceUV_theoremOne_item1
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∃ ρ > 0, ∀ vInf v₁ v₂ : ℝ, 0 ≤ vInf → 0 ≤ v₁ → 0 ≤ v₂ →
      ∃ γ₀ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
        ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
          ∀ (v : ReferenceUVSquareTorus L → ℂ),
            ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v →
            ∀ (M : ℕ) (h : ℤ) (n : ℕ), 0 ≤ h → h+(n:ℤ) ≤ M →
              ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
                let g := ENNReal.ofReal γ
                let m := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
                let ζ := referenceUV_sourceFugacity ρ h
                let τ := referenceUV_uvNormScale h
                τ*referenceUV_uvIrrelevantJointMass g ζ m ≤ A*(ENNReal.ofReal ρ)^2 ∧
                  τ*referenceUV_uvDangerousJointMass g ζ m ≤ A*ENNReal.ofReal ρ ∧
                  τ*referenceUV_uvJointMass g 0 m ≤ A*g := by
  obtain ⟨κ,hκ,ρ,hρ,C,hC,E,hE,hEdge,hBubble,H⟩ := referenceUV_torusUniformComparison ε hε hsmall
  refine ⟨κ,hκ,ρ,hρ,?_⟩
  intro vInf v₁ v₂ hInf h₁ h₂
  obtain ⟨R,hR,K,hK,d,hd,hlam,hcmp⟩ := H vInf v₁ v₂ hInf h₁ h₂
  let B := ENNReal.ofReal (K+d)
  let a := ENNReal.ofReal ρ
  let b := ENNReal.ofReal R
  let A := ENNReal.ofReal K*(a^2)⁻¹+B*a⁻¹+B*b⁻¹
  have ha : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hρ)
  have hb : b ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hR)
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hAt : A ≠ ⊤ := by
    have h₁ : (a^2)⁻¹ ≠ ⊤ := by simpa using pow_ne_zero 2 ha
    have h₂ : a⁻¹ ≠ ⊤ := by simpa using ha
    have h₃ : b⁻¹ ≠ ⊤ := by simpa using hb
    unfold A B
    finiteness
  refine ⟨R,hR,A,hAt,?_⟩
  intro L _ hL hL₁ v hv M h n hh hM γ hγ hγR g m ζ τ
  have H := (hcmp L hL hL₁ M v hv γ hγ hγR).1 h n hh hM
  change τ*referenceUV_uvIrrelevantJointMass g ζ m ≤ ENNReal.ofReal K ∧
    τ*referenceUV_uvJointMass g ζ m ≤ B at H
  have hB : τ*referenceUV_uvDangerousJointMass g ζ m ≤ B := by
    refine le_trans ?_ H.2
    rw [referenceUV_uvJointMass_eq_irrelevant_add_dangerous]
    exact mul_le_mul' le_rfl (le_add_left le_rfl)
  have hA₁ : ENNReal.ofReal K ≤ A*a^2 := by
    have h := mul_le_mul' (show ENNReal.ofReal K*(a^2)⁻¹ ≤ A from (le_add_right le_rfl).trans (le_add_right le_rfl))
      (le_rfl (a := a^2))
    rwa [mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ ha) (ENNReal.pow_ne_top hat), mul_one] at h
  have hA₂ : B ≤ A*a := by
    have h := mul_le_mul' (show B*a⁻¹ ≤ A from (le_add_left le_rfl).trans (le_add_right le_rfl)) (le_rfl (a := a))
    rwa [mul_assoc, ENNReal.inv_mul_cancel ha hat, mul_one] at h
  have hA₃ : B*b⁻¹ ≤ A := le_add_left le_rfl
  have HR := (hcmp L hL hL₁ M v hv R hR.le le_rfl).1 h n hh hM
  have HS := referenceUV_torusSourceFreeJointMass_le_of_jointBudget L hL M h n v κ ε ρ g b B
    (ENNReal.ofReal_le_ofReal hγR) hb hbt HR.2
  refine ⟨H.1.trans hA₁,hB.trans hA₂,HS.trans ?_⟩
  rw [mul_assoc, mul_comm b⁻¹ B, mul_comm A g]
  exact mul_le_mul' le_rfl hA₃

/-- Item 2 of the reference bounds at all volumes, scales and cutoffs. The
bare quartic and bare marked source are removed by taking the
series at orders at least two and at least one, respectively. -/
theorem referenceUV_theoremOne_item2
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∀ vInf v₁ v₂ : ℝ, 0 ≤ vInf → 0 ≤ v₁ → 0 ≤ v₂ →
      ∃ γ₀ > 0, ∃ U : ℝ≥0∞, U ≠ ⊤ ∧
        ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
          ∀ (v : ReferenceUVSquareTorus L → ℂ),
            ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v →
            ∀ (M : ℕ) (h : ℤ) (n : ℕ), 0 ≤ h → h+(n:ℤ) ≤ M →
              ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
                let g := ENNReal.ofReal γ
                (∑' r, g^(r+1)*referenceUV_torusNoSourceOrderMass (r+1) L hL M h n v κ (0 : Fin 2)) ≤
                  (g*U)*ENNReal.ofReal ((2 : ℝ)^(-h)) ∧
                (∑' r, g^(r+2)*referenceUV_torusNoSourceOrderMass (r+2) L hL M h n v κ (0 : Fin 4)) ≤
                  (g*U)*referenceUV_uvNormScale h ∧
                (∑' r, g^(r+1)*referenceUV_torusOneSourceOrderMass (r+1) L hL M h n v κ) ≤
                  (g*U)*referenceUV_uvNormScale h := by
  obtain ⟨κ,hκ,ρ,hρ,C,hC,A,hA,hEdge,hBubble,H⟩ := referenceUV_torusUniformComparison ε hε hsmall
  obtain ⟨B₂,hB₂⟩ := referenceUV_torusOneSourceOrderMass_zero_uniform
  refine ⟨κ,hκ,?_⟩
  intro vInf v₁ v₂ hInf h₁ h₂
  obtain ⟨R,hR,K,hK,d,hd,hlam,hcmp⟩ := H vInf v₁ v₂ hInf h₁ h₂
  let B := ENNReal.ofReal (K+d)
  let V := ENNReal.ofReal v₁
  let F := ENNReal.ofReal (v₂*A)
  let a := ENNReal.ofReal vInf
  let S := ENNReal.ofReal (ρ⁻¹^4)*B
  let Y := 2*(4*F+576*a*V*S)
  let T₂ := ENNReal.ofReal (K/(ρ^2/ε^2))
  let T₄ := ENNReal.ofReal (K/(ρ^2/ε^4))
  let T₃ := ENNReal.ofReal (K/(ρ^3/ε^2))
  let W := 2*((B₂ : ℝ≥0∞)+1024*a*T₃)
  let E := 1024*a*T₃+128*W*Y
  let U := (2*a*T₂)+(2*a*T₄+256*V*(2*W*E))+E
  have hYt : Y ≠ ⊤ := by unfold Y a F V S B; finiteness
  have hUt : U ≠ ⊤ := by unfold U E W a V T₂ T₃ T₄; finiteness
  let γ₀ := min 1 (min R ((256*(1+Y.toReal))⁻¹))
  have hγ₀ : 0 < γ₀ := by unfold γ₀; positivity
  refine ⟨γ₀,hγ₀,U,hUt,?_⟩
  intro L _ hL hL₁ v hv M h n hh hM γ hγ hγ₀'
  let g := ENNReal.ofReal γ
  have hg : g ≤ 1 := (ENNReal.ofReal_le_ofReal (hγ₀'.trans (min_le_left _ _))).trans_eq ENNReal.ofReal_one
  have hgY : g*128*Y ≤ 1/2 := by
    apply (ENNReal.toReal_le_toReal (by unfold g; finiteness) (by finiteness)).mp
    have hX : γ ≤ (256*(1+Y.toReal))⁻¹ := hγ₀'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hx := mul_le_mul_of_nonneg_right hX (show 0 ≤ 256*(1+Y.toReal) by positivity)
    rw [inv_mul_cancel₀ (by positivity : 256*(1+Y.toReal) ≠ 0)] at hx
    simp only [g, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hγ,
      ENNReal.toReal_ofNat, ENNReal.toReal_one]
    nlinarith only [hx,hγ]
  have ha := (hcmp L hL hL₁ M v hv γ hγ (hγ₀'.trans ((min_le_right _ _).trans (min_le_left _ _)))).1
  have hLam : ENNReal.ofReal (C/1000)*B ≤ 1 := by
    exact ((le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
      ((mul_assoc _ _ _).ge.trans hlam)).trans (by norm_num)
  have hres : (1/32 : ℝ≥0∞)*B+ENNReal.ofReal (C/1000)*B^2/2 ≤ ENNReal.ofReal ρ^4*S := by
    have hρ₀ : ENNReal.ofReal ρ^4*ENNReal.ofReal (ρ⁻¹^4) = 1 := by
      rw [← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        mul_inv_cancel₀ hρ.ne', one_pow, ENNReal.ofReal_one]
    unfold S
    rw [← mul_assoc, hρ₀, one_mul]
    exact referenceUV_scalarReservedIncrement_le _ B hLam
  have hFree (c : Bool) :
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z*
        ‖referenceUV_smoothBubble L v (referenceUV_spatialBubble L hL M h n c) z‖ₑ) ≤
        F*referenceUV_uvNormScale h := by
    simpa only [Nat.zero_add, Nat.cast_zero, add_zero, referenceUV_smoothBubble_empty, sub_zero] using
      hBubble L hL hL₁ M h 0 n hh (by simpa using hM) v vInf v₁ v₂ hv c
  let V₀ := ∫⁻ x, referenceUV_torusScalarEdgeWeight L κ x ∂(volume.withDensityᵥ v).variation
  have hV₀ : V₀ ≤ V := hv.variation
  have hY : 2*(4*F+g*(576*a*V₀*S)) ≤ Y := by
    unfold Y
    refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
    exact (mul_le_mul' hg (mul_le_mul' (mul_le_mul' le_rfl hV₀) le_rfl)).trans_eq (one_mul _)
  have hSm := referenceUV_torusSmoothedScalarSeries_le_of_jointMassBudget L hL hL₁ M h hh n hM
    v hv.continuous hv.even κ ε ρ C vInf hκ.le hε hρ hC.le hInf hv.supNorm hsmall g B S F
    (hEdge L hL hL₁ M) (fun k i hk hi => (ha k i (hh.trans hk.le) (hi.le.trans hM)).2) hLam hres hFree
    ((mul_le_mul' (le_rfl (a := g*64)) hY).trans
      ((mul_le_mul' (mul_le_mul' (le_rfl (a := g)) (by norm_num : (64:ℝ≥0∞) ≤ 128)) le_rfl).trans hgY))
  have hT (b : ℝ) (hb : 0 < b) : ENNReal.ofReal K ≤ ENNReal.ofReal b*ENNReal.ofReal (K/b) := by
    rw [← ENNReal.ofReal_mul hb.le, mul_div_cancel₀ _ hb.ne']
  have hE : (∫⁻ x, referenceUV_torusProductEdgeWeight L κ x*
        ‖v (referenceUV_toSquareTorus L (-x))‖ₑ ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ V :=
    (referenceUV_torusPotentialEdgeBudget_eq L κ v hv.continuous hv.even).le.trans hV₀
  obtain ⟨H₂,H₄,H₃⟩ := referenceUV_torusImprovedSeries_le_of_scaleBudgets L hL M h n hh hM
    v hv.continuous hv.even vInf hInf hv.supNorm κ ε ρ hκ.le hε hρ
    g (B₂ : ℝ≥0∞) T₂ T₄ T₃ Y V (hB₂ L hL M h n v κ) hE
    (hSm.trans (mul_le_mul' hY le_rfl)) hgY
    ((ha h n hh hM).1.trans (hT _ (by positivity)))
    ((ha h n hh hM).1.trans (hT _ (by positivity)))
    ((ha h n hh hM).1.trans (hT _ (by positivity)))
  have hW : 2*((B₂ : ℝ≥0∞)+g*1024*a*T₃) ≤ W := by
    unfold W
    grw [hg]
    rw [one_mul]
  have hE' : g*(1024*a*T₃+128*(2*((B₂ : ℝ≥0∞)+g*1024*a*T₃))*Y) ≤ g*E :=
    mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hW) le_rfl))
  have hgE : g*E ≤ E := mul_le_of_le_one_left' hg
  have h₂U : 2*a*T₂ ≤ U := by unfold U; exact (le_add_right le_rfl).trans (le_add_right le_rfl)
  have h₄U : 2*a*T₄+256*V*(2*W*E) ≤ U := by unfold U; exact (le_add_left le_rfl).trans (le_add_right le_rfl)
  have h₃U : E ≤ U := by unfold U; exact le_add_left le_rfl
  refine ⟨H₂.trans (mul_le_mul' (mul_le_mul' le_rfl h₂U) le_rfl), ?_, ?_⟩
  · refine H₄.trans (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl)
    exact (add_le_add le_rfl
      (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hW) (hE'.trans hgE)))).trans h₄U
  · exact H₃.trans (mul_le_mul' (hE'.trans (mul_le_mul' le_rfl h₃U)) le_rfl)

/-- Item 3 of the reference bounds with volume-independent constants and all
positive source orders on the same disc. Here h is the integrated
shell, so the output action has lower scale h-1. -/
theorem referenceUV_theoremOne_item3
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∃ ρ > 0, ∀ vInf v₁ v₂ : ℝ, 0 ≤ vInf → 0 ≤ v₁ → 0 ≤ v₂ →
      ∃ γ₀ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
        ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
          ∀ (v : ReferenceUVSquareTorus L → ℂ),
            ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v →
            ∀ (M : ℕ) (h : ℤ) (n : ℕ), 0 < h → h+(n:ℤ) ≤ M →
              ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ → ∀ (q : ℕ) (j : Fin q),
                let g := ENNReal.ofReal γ
                referenceUV_uvScalarSeries L κ g
                  (fun r χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) (.inr j) -
                    referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)) ≤
                  ENNReal.ofReal (ρ⁻¹^q*(2 : ℝ)^((2-(q:ℤ))*h))*A := by
  obtain ⟨κ,hκ,ρ,hρ,C,hC,E,hE,hEdge,hBubble,H⟩ := referenceUV_torusUniformComparison ε hε hsmall
  refine ⟨κ,hκ,ρ,hρ,?_⟩
  intro vInf v₁ v₂ hInf h₁ h₂
  obtain ⟨R,hR,K,hK,d,hd,hlam,hcmp⟩ := H vInf v₁ v₂ hInf h₁ h₂
  let B := ENNReal.ofReal (K+d)
  refine ⟨R,hR,B,ENNReal.ofReal_ne_top,?_⟩
  intro L _ hL hL₁ v hv M h n hh hM γ hγ hγR q j
  have hn := ((hcmp L hL hL₁ M v hv γ hγ hγR).1 h n hh.le hM).2
  have hLam : ENNReal.ofReal (C/1000)*B ≤ 1 := by
    exact ((le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
      ((mul_assoc _ _ _).ge.trans hlam)).trans (by norm_num)
  exact referenceUV_torusScalarIncrementSeries_le_of_jointBudget L hL hL₁ M h hh.le n hM v hv.continuous
    κ ε ρ C hκ.le hε hρ hC.le hsmall (hEdge L hL hL₁ M h hh (by omega)) _ B B hn hLam
    (referenceUV_scalarReservedIncrement_le _ B hLam) q j

/-- Item 4 of the reference bounds, including the higher-source scalar cutoff
difference at the matching scale. Both differences are taken
before variation and use the same reference coupling disc. -/
theorem referenceUV_theoremOne_item4
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∃ ρ > 0, ∀ vInf v₁ v₂ : ℝ, 0 ≤ vInf → 0 ≤ v₁ → 0 ≤ v₂ →
      ∃ γ₀ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
        ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
          ∀ (v : ReferenceUVSquareTorus L → ℂ),
            ReferenceUVTorusPotentialBounds L κ vInf v₁ v₂ v →
            ∀ (M : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ γ₀ →
              let g := ENNReal.ofReal γ
              (∀ (h : ℤ) (n p : ℕ), 0 ≤ h → h+((n+p:ℕ):ℤ) ≤ M →
                referenceUV_torusNormalizedCutoffDifference L hL M h (n+p) n v κ ε ρ g ≤ A*(3/4 : ℝ≥0∞)^n) ∧
              ∀ (n p q : ℕ), n+p ≤ M → 3 ≤ q → ∀ j : Fin q,
                referenceUV_uvScalarSeries L κ g
                  (fun r χ α => referenceUV_torusCoefficient (r := r) L hL v χ α M 0 (n+p) (.inr j) -
                    referenceUV_torusCoefficient (r := r) L hL v χ α M 0 n (.inr j)) ≤
                  ENNReal.ofReal (ρ⁻¹^q)*A*(3/4 : ℝ≥0∞)^n := by
  obtain ⟨κ,hκ,ρ,hρ,C,hC,E,hE,hEdge,hBubble,H⟩ := referenceUV_torusUniformComparison ε hε hsmall
  refine ⟨κ,hκ,ρ,hρ,?_⟩
  intro vInf v₁ v₂ hInf h₁ h₂
  obtain ⟨R,hR,K,hK,d,hd,hlam,hcmp⟩ := H vInf v₁ v₂ hInf h₁ h₂
  let B := ENNReal.ofReal (K+d)
  refine ⟨R,hR,4*B,(by unfold B; finiteness),?_⟩
  intro L _ hL hL₁ v hv M γ hγ hγR g
  have Pack := hcmp L hL hL₁ M v hv γ hγ hγR
  have hl : ENNReal.ofReal (C/1000)*B ≤ 1/16 :=
    (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans ((mul_assoc _ _ _).ge.trans hlam)
  have hΔ (h : ℤ) (n p : ℕ) (hh : 0 ≤ h) (hM : h+((n+p:ℕ):ℤ) ≤ M) :
      referenceUV_torusNormalizedCutoffDifference L hL M h (n+p) n v κ ε ρ g ≤ (2*B)*(3/4 : ℝ≥0∞)^n := by
    have J := Pack.2 h n p hh hM
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at J
    have hc : ENNReal.ofReal (3/4 : ℝ) = (3/4 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num
    simpa [B,hc] using J
  refine ⟨fun h n p hh hM => (hΔ h n p hh hM).trans
    (mul_le_mul' (mul_le_mul' (by norm_num) le_rfl) le_rfl),?_⟩
  intro n p q hM hq j
  exact (referenceUV_torusHigherScalarBounds_of_uniformComparison L hL hL₁ M n (by omega)
    v hv.continuous κ ε ρ C hκ.le hε hρ hC.le hsmall g B hl (hEdge L hL hL₁ M)
    (fun k i hk hi => (Pack.1 k i hk hi).2) hΔ hq j).2 p hM

end TiltedIsing.Impl.RG
