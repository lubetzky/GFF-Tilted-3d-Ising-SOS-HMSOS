-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIrrelevantDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedShell

/-! # The scale-dependent irrelevant C.3 cutoff difference -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The transported C.3 irrelevant cutoff estimate in the scale-dependent norm. -/
theorem nativeUVC3TopNormalizedShell_difference_irrelevant_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-(h : ℤ)))) (γ B : ℝ≥0∞) :
    let lam := ENNReal.ofReal (C/1000)
    let mass (k : ℕ) (t : NativeUVC3TopDilation) (p : ℕ) := nativeUVC3TopSteinerInputMass L width hL hw t p k κ
      (referenceUV_fermionFugacity ε k)
    let diff (k : ℕ) := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' k κ
      (referenceUV_fermionFugacity ε k)
    let N (t : NativeUVC3TopDilation) (p : ℕ) := referenceUV_uvNormScale h * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ h) (mass h t p)
    let D := referenceUV_uvNormScale h * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ h) (diff h)
    let DI := referenceUV_uvNormScale h * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ h) (diff h)
    lam*B ≤ 1 → N top' M' ≤ B → N top M ≤ B →
    referenceUV_uvNormScale ((h-1 : ℕ) : ℤ) * referenceUV_uvIrrelevantJointMass γ
      (referenceUV_sourceFugacity ρ ((h-1 : ℕ) : ℤ)) (diff (h-1)) ≤
      (5/8 : ℝ≥0∞)*DI + 4*lam*B*D := by
  classical
  intro lam mass diff N D DI hB hn hn'
  let A := referenceUV_fermionFugacity ε h
  let ζ := referenceUV_sourceFugacity ρ h
  let μ := C * (2 : ℝ)^(-(h : ℤ))
  let τ := referenceUV_uvNormScale h
  let Nraw (t : NativeUVC3TopDilation) (cut : ℕ) := referenceUV_uvJointMass γ ζ (mass h t cut)
  let Draw := referenceUV_uvJointMass γ ζ (diff h)
  let DIraw := referenceUV_uvIrrelevantJointMass γ ζ (diff h)
  let Braw := max (Nraw top' M') (Nraw top M)
  let Out := referenceUV_uvIrrelevantJointMass γ (ζ/2)
    (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' (h-1) κ (A/Real.sqrt 2))
  have hBN : τ*Braw ≤ B := by
    unfold Braw
    rcases le_total (Nraw top' M') (Nraw top M) with h | h
    · rw [max_eq_right h]
      exact hn'
    · rw [max_eq_left h]
      exact hn
  have hlam : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h)) = lam*τ := by
    simpa only [zpow_natCast] using referenceUV_shellBranchingParameter_eq_scaled C h
  obtain ⟨hA,hr,hs,hl⟩ := referenceUV_uvReserves_of_small ε hε h hsmall
  have hraw : 4*Out ≤ (5/8 : ℝ≥0∞)*DIraw + 4*(lam*τ)*Braw*Draw := by
    have h₀ : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))*Braw ≤ 1 := by
      rw [hlam, mul_assoc]
      exact (mul_le_mul' le_rfl hBN).trans hB
    have H := nativeUVC3TopCanonicalIrrelevantShell_difference_summedNorm_le L width hL hw hL₁
      top top' M M' h hh hM hcut hv κ μ A hκ (by dsimp [μ]; positivity) hA
      (by simpa only [zpow_natCast] using hr) (by simpa only [zpow_natCast] using hs)
      (by simpa only [zpow_natCast] using hl) hEdge γ ζ Braw h₀
      (le_max_left _ _) (le_max_right _ _)
    rw [hlam] at H
    have hO : (∑' r, ∑' q, γ^r * (ζ/2)^q * ∑' f, (if referenceUV_uvIrrelevantPair q f then
        nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' (h-1) κ (A/Real.sqrt 2) r q f else 0)) = Out := by
      unfold Out referenceUV_uvIrrelevantJointMass referenceUV_uvJointMass
      simp_rw [ENNReal.tsum_mul_left]
    rw [hO] at H
    simpa only [DIraw, Draw, referenceUV_uvIrrelevantJointMass,
      referenceUV_uvJointMass, ENNReal.tsum_mul_left, diff] using H
  change referenceUV_uvNormScale ((h-1 : ℕ) : ℤ) * referenceUV_uvIrrelevantJointMass γ
    (referenceUV_sourceFugacity ρ ((h-1 : ℕ) : ℤ))
    (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' (h-1) κ
      (referenceUV_fermionFugacity ε ((h-1 : ℕ) : ℤ))) ≤ _
  have hpred : ((h-1 : ℕ) : ℤ) = (h : ℤ)-1 := by omega
  have hscale : referenceUV_uvNormScale ((h-1 : ℕ) : ℤ) = 4*τ := by
    rw [hpred, referenceUV_uvNormScale_pred]
  have hsource : referenceUV_sourceFugacity ρ ((h-1 : ℕ) : ℤ) = ζ/2 := by
    rw [hpred, referenceUV_sourceFugacity_pred]
  have hfield : referenceUV_fermionFugacity ε ((h-1 : ℕ) : ℤ) = A/Real.sqrt 2 := by
    rw [hpred, referenceUV_fermionFugacity_pred]
  rw [hscale, hsource, hfield]
  change (4*τ)*Out ≤ (5/8 : ℝ≥0∞)*(τ*DIraw) + 4*lam*B*(τ*Draw)
  calc
    _ = τ*(4*Out) := by ac_rfl
    _ ≤ τ*((5/8 : ℝ≥0∞)*DIraw + 4*(lam*τ)*Braw*Draw) := mul_le_mul' le_rfl hraw
    _ = (5/8 : ℝ≥0∞)*(τ*DIraw) + 4*lam*(τ*Braw)*(τ*Draw) := by rw [mul_add]; ac_rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hBN) le_rfl)

end TiltedIsing.Impl.Reference
