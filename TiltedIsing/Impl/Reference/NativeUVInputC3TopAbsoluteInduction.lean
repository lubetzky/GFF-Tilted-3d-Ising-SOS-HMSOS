-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3OneStep
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBareComparison
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarSeries
import Mathlib.Tactic

/-! # The absolute scale induction on the transported C.3 band -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The absolute bootstrap of the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. The uniform scalar gain
at a given scale uses only the absolute budgets at higher scales and
the partial-top four-source coefficient. The estimates return the
actual normalized irrelevant and full masses throughout the band. -/
theorem nativeUVC3TopUniformMass_of_scaleBudgets :
    ∃ bare : ℝ≥0, ∀ (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width),
      1 ≤ L → ∀ (top : NativeUVC3TopDilation) (M : ℕ),
      ∀ (hv : Continuous (nativeUVTorusPotential L width hL hw)),
      (∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z) →
      ∀ (κ ε ρ C C₀ : ℝ), 0 ≤ κ → 0 < ε → 0 < ρ → 0 ≤ C → 0 ≤ C₀ →
      (∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C₀) → Real.sqrt 1000*ε ≤ 1/64 →
      (∀ k : ℕ, 1 ≤ k → k ≤ M → ∀ ω,
        (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) k ω κ z ∂volume) ≤
          ENNReal.ofReal (C*(2 : ℝ)^(-(k : ℤ)))) →
      ∀ (γ gap N B₀ T₀ E V Base : ℝ≥0∞),
      let v := nativeUVTorusPotential L width hL hw
      let lam := ENNReal.ofReal (C/1000)
      let unitTop : NativeUVC3TopDilation := ⟨1, by norm_num⟩
      let τ (h : ℕ) := referenceUV_uvNormScale (h : ℤ)
      let ζ (h : ℕ) := referenceUV_sourceFugacity ρ (h : ℤ)
      let F (h : ℕ) := referenceUV_fermionFugacity ε (h : ℤ)
      let W h := nativeUVC3TopSteinerInputMass L width hL hw top M h κ (F h)
      let J h := τ h * referenceUV_uvJointMass γ (ζ h) (W h)
      let I h := τ h * referenceUV_uvIrrelevantJointMass γ (ζ h) (W h)
      let y h := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top unitTop h M h κ
      let T := T₀+ENNReal.ofReal (ρ⁻¹^4)*((1/32 : ℝ≥0∞)*N+lam*N^2/2)
      let Y := 2*(B₀+γ*((576*ENNReal.ofReal C₀*V)*T))
      let R := 2*γ*((1024*ENNReal.ofReal C₀)*(ENNReal.ofReal (ρ^3/ε^2))⁻¹*gap+128*bare*Y)
      let Q := γ*((4*ENNReal.ofReal C₀*(ENNReal.ofReal ρ ^ 2)⁻¹)*gap +
        ENNReal.ofReal (ε⁻¹^4)*(256*E*(R*(bare+R)+bare*R)))
      lam*N ≤ 1 → (5/8 : ℝ≥0∞)*gap+2*lam*N^2 ≤ gap →
      J M ≤ N → I M ≤ gap → γ*128*Y ≤ 1/2 →
      Base+gap+Q+ENNReal.ofReal (ρ*ε⁻¹^2)*R ≤ N →
      (∀ h ≤ M, y h 0 ≤ B₀*τ h) →
      (∀ h ≤ M, τ h*referenceUV_uvJointMass γ (ζ h)
        (nativeUVC3TopSteinerInputMass L width hL hw unitTop h h κ (F h)) ≤ Base) →
      referenceUV_uvScalarSeries L κ γ (fun r (χ : Fin 4 → Bool) α =>
        nativeUVC3TopCoefficient L width hL hw top M M r χ α (.inr 1)) ≤ τ M*T₀ →
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ V →
      (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
        ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ E →
      ∀ h ≤ M, I h ≤ gap ∧ J h ≤ N := by
  obtain ⟨bare, hJoint⟩ := nativeUVC3TopJointMass_le_of_irrelevant_and_smoothedMass
  refine ⟨bare, ?_⟩
  intro L width _ hL hw hside top M hv hev κ ε ρ C C₀ hκ hε hρ hC hC₀ hbound hsmall hEdge
    γ gap N B₀ T₀ E V Base v lam unitTop τ ζ F W J I y T Y R Q
    hLam hIstep hJtop hItop hYsmall hN hFree hBase hTop hV hE h hh
  have hySmall : γ*64*Y ≤ 1/2 := by
    have hc : (64 : ℝ≥0∞) ≤ 128 := by norm_num
    exact (mul_le_mul' (mul_le_mul' le_rfl hc) le_rfl).trans hYsmall
  have hRec (n : ℕ) (hn : n ≤ M) : I (M-n) ≤ gap ∧ J (M-n) ≤ N := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hz : n = 0
      · simpa [hz] using And.intro hItop hJtop
      · let k := M-n
        have hk : k < M := by unfold k; omega
        have hIncoming (j : ℕ) (hj : k < j) (hjM : j ≤ M) : I j ≤ gap ∧ J j ≤ N := by
          have hm : M-j < n := by unfold k at hj; omega
          simpa only [Nat.sub_sub_self hjM] using ih (M-j) hm (Nat.sub_le _ _)
        have hn' := hIncoming (k+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt hk)
        have hI : I k ≤ gap := by
          have H := (nativeUVC3Input_oneStep_of_shellBudget L width hL hw hside top M (k+1)
            (by omega) (Nat.succ_le_of_lt hk) hv κ ε ρ C hκ hε hρ hC hsmall
            (hEdge (k+1) (by omega) (Nat.succ_le_of_lt hk)) γ
            ((mul_le_mul' (le_refl lam) hn'.2).trans hLam)).1
          change I (k+1-1) ≤ (5/8 : ℝ≥0∞)*I (k+1)+2*lam*(J (k+1))^2 at H
          rw [Nat.add_sub_cancel] at H
          exact H.trans ((add_le_add (mul_le_mul' le_rfl hn'.1)
            (mul_le_mul' le_rfl (pow_le_pow_left' hn'.2 2))).trans hIstep)
        have hT : (∑' r, γ^r*nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top unitTop
            k M k κ r) ≤ T*τ k := by
          have H := nativeUVC3TopFourSourceSeries_le_of_shellMass_and_partialTop L width hL hw hside
            top M k hk.le hv κ ε ρ C hκ hε hρ hC hsmall
            (fun j hj hjM => hEdge j (by omega) hjM) γ N T₀ hLam
            (fun j hj hjM => (hIncoming j hj hjM).2) hTop
          exact H.trans_eq (mul_comm _ _)
        have hY : (∑' r, γ^r*y k r) ≤ Y := by
          have H := nativeUVC3TopSmoothedScalarSeries_le_of_scaledMasses L width hL hw
            top k M (by omega) hv hev C₀ hC₀ hbound κ hκ γ B₀ T V hV (hFree k hk.le) hT hySmall
          exact H.trans (mul_le_of_le_one_right' (show τ k ≤ 1 from by
            unfold τ referenceUV_uvNormScale
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))))
        have hJ : J k ≤ N :=
          (hJoint L width hL hw hside top k M (by omega) hv hev C₀ hC₀ hbound κ ε ρ
            hκ hε hρ γ gap Y E Base hE hI hY hYsmall (hBase k hk.le)).trans hN
        exact ⟨hI, hJ⟩
  simpa only [Nat.sub_sub_self hh] using hRec (M-h) (Nat.sub_le _ _)

end TiltedIsing.Impl.Reference
