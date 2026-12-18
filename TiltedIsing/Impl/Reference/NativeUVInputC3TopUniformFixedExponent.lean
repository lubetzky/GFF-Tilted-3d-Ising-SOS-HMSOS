-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopAbsoluteInduction
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCompactFixedExponent
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScaleBudgetChoice
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCalibratedCutoff
import TiltedIsing.Impl.RG.ReferenceUVTorusPotentialBudgets
import Mathlib.Tactic

/-! # Uniform absolute bounds on the compact-width C.3 band -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem uvIrrelevantJointMass_le_jointMass (γ ζ : ℝ≥0∞) (W : ℕ → ℕ → ℕ → ℝ≥0∞) :
    referenceUV_uvIrrelevantJointMass γ ζ W ≤ referenceUV_uvJointMass γ ζ W := by
  unfold referenceUV_uvIrrelevantJointMass referenceUV_uvJointMass
  exact ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun q =>
    ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl (by dsimp only; split_ifs <;> simp)

/-- Absolute scale and signed cutoff bounds for the actual C.3 coefficients on
a compact positive width family (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). Choose the fermion
weight first, then the spatial exponent and source fugacity, and finally
the coupling radius. The caps are independent of width, period, upper
dilation, and both scale indices. -/
theorem nativeUVC3Top_uniformComparison_on_compact_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (κ : ℝ) (hκ : 0 < κ)
    (hshell : κ ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose)
    (htf : κ ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : κ ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∃ ρ > 0, ∃ γ₀ > 0, ∃ N > 0,
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      let τ (h : ℕ) := referenceUV_uvNormScale (h : ℤ)
      let ζ (h : ℕ) := referenceUV_sourceFugacity ρ (h : ℤ)
      let F (h : ℕ) := referenceUV_fermionFugacity ε (h : ℤ)
      let W (top : NativeUVC3TopDilation) (M h : ℕ) :=
        nativeUVC3TopSteinerInputMass L width hL (hpos hw) top M h κ (F h)
      (∀ (top : NativeUVC3TopDilation) (M h : ℕ), h ≤ M →
        τ h * referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ) (ζ h) (W top M h) ≤
          ENNReal.ofReal (N/4) ∧
        τ h * referenceUV_uvJointMass (ENNReal.ofReal γ) (ζ h) (W top M h) ≤ ENNReal.ofReal N) ∧
      (∀ (top top' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
        τ h * referenceUV_uvJointMass (ENNReal.ofReal γ) (ζ h)
          (nativeUVC3TopSteinerInputDifferenceMass L width hL (hpos hw) top top' M M' h κ (F h)) ≤
          ENNReal.ofReal ((2*N)*(3/4 : ℝ)^(M-h))) := by
  obtain ⟨C,hC,B,hB,B',hB',K₄,hK₄,hEdge,hStart,hFree⟩ :=
    nativeUVC3Top_spatialBudgets_on_compact_of_exponent K hK hpos κ hκ hshell htf htt hbf hbt
  obtain ⟨C₀,V,D,hC₀,hV,hD,hPotential⟩ :=
    nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  obtain ⟨N,hN,hLam,hIstep⟩ := nativeUVC3Top_chooseScaleCap C hC.le
  obtain ⟨η,hη,hTop⟩ := hStart ε (N/4) hε (by positivity)
  let ρ := η/2
  have hρ : 0 < ρ := half_pos hη
  have hρη : ρ ≤ η := by unfold ρ; linarith
  obtain ⟨bare,hInd⟩ := nativeUVC3TopUniformMass_of_scaleBudgets
  obtain ⟨η',hη',hCoupling⟩ := nativeUVC3Top_chooseScaleCouplingRadius C C₀ V B K₄.toReal N ε ρ
    bare hC.le hC₀ hV hB.le ENNReal.toReal_nonneg hN hε hρ
  obtain ⟨η'',hη'',hCutoff⟩ := nativeUVC3Top_cutoffRadius_of_absoluteBudgets κ ε ρ C C₀ V D
    B B' N K₄ hK₄ hκ.le hε hρ hC.le hC₀ hN hsmall hLam
  refine ⟨ρ,hρ,min η (min η' η''),lt_min hη (lt_min hη' hη''),N,hN,?_⟩
  intro γ hγ hγη width hw L _ hL hside τ ζ F W
  have hγη₁ := hγη.trans (min_le_left _ _)
  have hγη₂ := hγη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγη₃ := hγη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp := hPotential width hw L hL hside
  have htop (t : NativeUVC3TopDilation) (k : ℕ) :=
    hTop γ ρ hγ hγη₁ hρ.le hρη width hw L hL hside t k
  have hsmallLam : ENNReal.ofReal (C/1000)*ENNReal.ofReal N ≤ 1 :=
    hLam.trans (by norm_num)
  have hLine (cut k : ℕ) (_ : 1 ≤ k) (hk : k ≤ cut) (ω : Bool) :=
    hEdge L hL hside (cut+1) (k : ℤ) (by omega) (by omega) ω
  have hV' := (referenceUV_torusPotentialEdgeBudget_eq L κ _ hp.continuous hp.even).le.trans hp.variation
  obtain ⟨hY,hP⟩ := hCoupling γ hγ hγη₂
  rw [ENNReal.ofReal_toReal hK₄] at hY hP
  have hAbs (top : NativeUVC3TopDilation) (M h : ℕ) (hh : h ≤ M) :
      τ h * referenceUV_uvIrrelevantJointMass (ENNReal.ofReal γ) (ζ h) (W top M h) ≤
        ENNReal.ofReal (N/4) ∧
      τ h * referenceUV_uvJointMass (ENNReal.ofReal γ) (ζ h) (W top M h) ≤ ENNReal.ofReal N := by
    have htopI :=
      (mul_le_mul' (le_refl (τ M)) (uvIrrelevantJointMass_le_jointMass (ENNReal.ofReal γ) (ζ M)
        (W top M M))).trans (htop top M).1
    have hquarter : N/4 ≤ N := by linarith
    have htopJ := (htop top M).1.trans (ENNReal.ofReal_le_ofReal hquarter)
    have hFree' (k : ℕ) (hk : k ≤ M) :=
      (hFree width hw L hL hside top top k M M hk le_rfl hp.continuous).1
    exact hInd L width hL (hpos hw) hside top M hp.continuous hp.even κ ε ρ C C₀ hκ.le hε hρ
      hC.le hC₀ hp.supNorm hsmall (hLine M) (ENNReal.ofReal γ) (ENNReal.ofReal (N/4)) (ENNReal.ofReal N)
      (ENNReal.ofReal B) K₄ (ENNReal.ofReal V) (ENNReal.ofReal V) (ENNReal.ofReal (N/4))
      hsmallLam hIstep htopJ htopI hY hP hFree'
      (fun k _ => (htop ⟨1, by norm_num⟩ k).1) ((htop top M).2 1) hp.variation hV' h hh
  exact ⟨hAbs, hCutoff γ hγ hγη₃ L width hL (hpos hw) hside hp
    (fun k cut hk hk' => hLine cut k hk hk')
    (fun t h M hh => (hAbs t M h hh).2) (fun t M => (htop t M).2 1)
    (fun t t' h M M' hh hh' => hFree width hw L hL hside t t' h M M' hh hh' hp.continuous)⟩

end TiltedIsing.Impl.Reference
