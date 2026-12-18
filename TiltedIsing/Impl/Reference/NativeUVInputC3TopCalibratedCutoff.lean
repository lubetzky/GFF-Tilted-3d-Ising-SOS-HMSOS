-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCutoffInduction
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusPotentialBudgets
import Mathlib.Tactic

/-! # Selecting the cutoff-comparison radius on a compact C.3 band -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem cutoffRadius (N : ℝ) (hN : 0 < N) (U : ℝ≥0∞) (hU : U ≠ ⊤) :
    ∃ rate > (0 : ℝ), ∃ η > (0 : ℝ),
      rate*(1+(35/16)*(2*N)) ≤ (2*N)/16 ∧
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ η →
        ENNReal.ofReal γ ≤ 1 ∧ ENNReal.ofReal γ*U ≤ ENNReal.ofReal rate ∧
          ENNReal.ofReal γ*U ≤ 1/2 := by
  let rate := (2*N)/(16*(1+(35/16)*(2*N)))
  have hrate : 0 < rate := by unfold rate; positivity
  let u := U.toReal+1
  have hu : 0 < u := by unfold u; positivity
  let η := min 1 (min (rate/u) ((1/2)/u))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (div_pos hrate hu) (div_pos (by norm_num) hu))
  refine ⟨rate,hrate,η,hη,?_,?_⟩
  · unfold rate
    have hden : 1+35/16*(2*N) ≠ 0 := by positivity
    field_simp <;> norm_num
  · intro γ hγ hγη
    have hg₁ : γ ≤ 1 := hγη.trans (min_le_left _ _)
    have hmul : ENNReal.ofReal γ*U ≤ ENNReal.ofReal (γ*u) := by
      rw [ENNReal.ofReal_mul hγ]
      apply mul_le_mul' le_rfl
      exact (ENNReal.ofReal_toReal hU).ge.trans
        (ENNReal.ofReal_le_ofReal (by dsimp [u]; linarith))
    have hgr : γ*u ≤ rate := (le_div_iff₀ hu).mp
      (hγη.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hgh : γ*u ≤ 1/2 := (le_div_iff₀ hu).mp
      (hγη.trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨by simpa using ENNReal.ofReal_le_ofReal hg₁, hmul.trans (ENNReal.ofReal_le_ofReal hgr), ?_⟩
    exact (hmul.trans (ENNReal.ofReal_le_ofReal hgh)).trans_eq
      (by norm_num [ENNReal.ofReal_div_of_pos])

/-- The signed cutoff induction can use one coupling threshold computed
from the uniform absolute cap, potential, and upper-band bounds. This
threshold is chosen independently of the actual period, width and cutoffs. -/
theorem nativeUVC3Top_cutoffRadius_of_absoluteBudgets
    (κ ε ρ C C₀ V Bh B B' N : ℝ) (P : ℝ≥0∞) (hP : P ≠ ⊤)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hN : 0 < N) (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (hLam : ENNReal.ofReal (C/1000)*ENNReal.ofReal N ≤ 1/64) :
    ∃ η > 0, ∀ γ : ℝ, 0 ≤ γ → γ ≤ η →
      ∀ (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width), 1 ≤ L →
      let v := nativeUVTorusPotential L width hL hw
      ∀ (hp : ReferenceUVTorusPotentialBounds L κ C₀ V Bh v),
      let G := ENNReal.ofReal γ
      let τ (h : ℕ) := referenceUV_uvNormScale (h : ℤ)
      let ζ (h : ℕ) := referenceUV_sourceFugacity ρ (h : ℤ)
      let F (h : ℕ) := referenceUV_fermionFugacity ε (h : ℤ)
      let absMass (t : NativeUVC3TopDilation) (cut h : ℕ) := τ h * referenceUV_uvJointMass G (ζ h)
        (nativeUVC3TopSteinerInputMass L width hL hw t cut h κ (F h))
      (∀ (k cut : ℕ), 1 ≤ k → k ≤ cut → ∀ ω,
        (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (cut+1) k ω κ z ∂volume) ≤
          ENNReal.ofReal (C*(2 : ℝ)^(-(k : ℤ)))) →
      (∀ (t : NativeUVC3TopDilation) (h M : ℕ), h ≤ M → absMass t M h ≤ ENNReal.ofReal N) →
      (∀ (t : NativeUVC3TopDilation) (M : ℕ),
        referenceUV_uvScalarSeries L κ G (fun r (χ : Fin 4 → Bool) α =>
          nativeUVC3TopCoefficient L width hL hw t M M r χ α (.inr 1)) ≤ τ M*P) →
      (∀ (t t' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
        nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hp.continuous
          t ⟨1, by norm_num⟩ h M h κ 0 ≤ ENNReal.ofReal B * τ h ∧
        nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hp.continuous
          t t' h M M' κ 0 ≤ ENNReal.ofReal B' * τ M) →
      ∀ (top top' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
      τ h*referenceUV_uvJointMass G (ζ h)
        (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ (F h)) ≤
          ENNReal.ofReal ((2*N)*(3/4 : ℝ)^(M-h)) := by
  let cap := ENNReal.ofReal N
  let lam := ENNReal.ofReal (C/1000)
  let D := ENNReal.ofReal (ρ⁻¹^4)*((1/32 : ℝ≥0∞)*cap+lam*cap^2/2)
  let Y := 2*(ENNReal.ofReal B+(576*ENNReal.ofReal C₀*ENNReal.ofReal V)*(P+D))
  let A := (ENNReal.ofReal (ρ/ε^2))⁻¹*cap
  let R := 2*(1024*ENNReal.ofReal C₀*(ENNReal.ofReal (ρ^3/ε^2))⁻¹+128*A)
  let K := 4*ENNReal.ofReal C₀*(ENNReal.ofReal ρ ^ 2)⁻¹ +
    ENNReal.ofReal (ε⁻¹^4)*(256*ENNReal.ofReal V*(R*A+A*R)) + ENNReal.ofReal (ρ*ε⁻¹^2)*R
  let S := 2*(ENNReal.ofReal B'+576*ENNReal.ofReal C₀*ENNReal.ofReal V*
    ((2*P+D)+ENNReal.ofReal (ρ⁻¹^4)))
  let U := K*(1+S)+128*Y
  have hi₂ : (ENNReal.ofReal (ρ/ε^2))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hi₃ : (ENNReal.ofReal (ρ^3/ε^2))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hi₀ : (ENNReal.ofReal ρ ^ 2)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hU : U ≠ ⊤ := by unfold U K S Y R A D cap lam; finiteness
  obtain ⟨rate,hrate,η,hη,hRate,H⟩ := cutoffRadius N hN U hU
  refine ⟨η,hη,?_⟩
  intro γ hγ hγη L width _ hL hw hside v hp G τ ζ F absMass hLine hAbs hTop hFree top top' h M M' hh hh'
  obtain ⟨hG,hKr,hYr⟩ := H γ hγ hγη
  have hK : G*(K*(1+S)) ≤ ENNReal.ofReal rate :=
    (mul_le_mul' le_rfl (show K*(1+S) ≤ U from le_add_right le_rfl)).trans hKr
  have hY : G*128*Y ≤ 1/2 := by
    rw [mul_assoc]
    exact (mul_le_mul' le_rfl (show 128*Y ≤ U from le_add_left le_rfl)).trans hYr
  have hLam₁ : lam*cap ≤ 1 := hLam.trans (by norm_num)
  have hLam₄ : 4*lam*cap ≤ (1/16 : ℝ≥0∞) := by
    rw [mul_assoc]
    refine (mul_le_mul' le_rfl hLam).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]
  have hLamM : (1/32 : ℝ≥0∞)+lam*cap ≤ 1 := by
    refine (add_le_add le_rfl hLam).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add, ENNReal.toReal_div]
  have hedge (cut k : ℕ) (hk : 0 < k) (hk' : k ≤ cut) := hLine k cut (by omega) hk'
  have hE := (referenceUV_torusPotentialEdgeBudget_eq L κ _ hp.continuous hp.even).le.trans hp.variation
  have hScalar (t : NativeUVC3TopDilation) (k cut : ℕ) (hk : k ≤ cut) :
      (∑' r, G^r*nativeUVC3TopSmoothedScalarDifferenceOrderMass
        L width hL hw hp.continuous t ⟨1, by norm_num⟩ k cut k κ r) ≤ Y := by
    have hT := nativeUVC3TopFourSourceSeries_le_of_shellMass_and_partialTop
      L width hL hw hside t cut k hk hp.continuous κ ε ρ C hκ hε hρ hC hsmall
      (fun j hj hj' => hedge cut j (by omega) hj') G cap P hLam₁
      (fun j _ hj => hAbs t j cut hj) (hTop t cut)
    let U' := 2*(ENNReal.ofReal B+G*((576*ENNReal.ofReal C₀*ENNReal.ofReal V)*(P+D)))
    have hU' : U' ≤ Y := mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_of_le_one_left' hG))
    have hSmall' : G*64*U' ≤ 1/2 :=
      (mul_le_mul' (mul_le_mul' le_rfl (by norm_num : (64 : ℝ≥0∞) ≤ 128)) hU').trans hY
    have hb := (hFree t t k cut cut hk le_rfl).1
    have HY := nativeUVC3TopSmoothedScalarSeries_le_of_scaledMasses
      L width hL hw t k cut (by omega) hp.continuous hp.even C₀ hC₀ hp.supNorm κ hκ
      G (ENNReal.ofReal B) (P+D) (ENNReal.ofReal V) hp.variation hb
      (hT.trans_eq (mul_comm _ _)) hSmall'
    have hτ : τ k ≤ 1 := by
      unfold τ referenceUV_uvNormScale
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    exact HY.trans ((mul_le_of_le_one_right' hτ).trans hU')
  have hTrace := nativeUVC3TopFourSourceBoundary_le_of_mass_and_partialTops
    L width hL hw hside top top' M M' hh' hp.continuous κ ε ρ C hκ hε hρ hC hsmall
    (fun k hk hk' => hedge M' k (by omega) hk') G cap P 1 hLam₁
    (fun k _ hk => hAbs top' k M' hk) (hTop top M) (hTop top' M')
  refine nativeUVC3TopCutoffDecay_of_shellBudgets L width hL hw hside top top' M M' hh'
    hp.continuous hp.even κ ε ρ C C₀ hκ hε hρ hC hC₀ hp.supNorm hsmall G hG N (2*N) rate
    hN.le le_rfl hrate.le hLam₁ hLam₄ hLamM hRate
    (fun k hk hk' => hedge M' k (by omega) (hk'.trans hh'))
    A Y (ENNReal.ofReal B') (2*P+D) (ENNReal.ofReal V) (ENNReal.ofReal V) hY hK
    (fun k hk => ⟨hAbs top k M hk, hAbs top' k M' (hk.trans hh')⟩) ?_
    (fun k hk => ⟨hScalar top k M hk, hScalar top' k M' (hk.trans hh')⟩)
    (fun k hk => (hFree top top' k M M' hk hh').2) ?_ hp.variation hE h hh
  · intro k hk
    exact ⟨nativeUVC3Top_oneSourceSeries_le_of_jointMass L width hL hw top k M hp.continuous
      κ ε ρ hε hρ G cap (hAbs top k M hk),
      nativeUVC3Top_oneSourceSeries_le_of_jointMass L width hL hw top' k M' hp.continuous
        κ ε ρ hε hρ G cap (hAbs top' k M' (hk.trans hh'))⟩
  · rw [nativeUVC3TopFourSourceDifferenceOrderMass_series]
    exact hTrace.trans_eq (mul_comm _ _)

end TiltedIsing.Impl.Reference
