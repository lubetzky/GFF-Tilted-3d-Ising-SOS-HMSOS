-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPreparedPrefix
public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass
import all TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass

/-! # The word price of the ordinary prepared table -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- On one physical window the actual ordinary prepared mass bounds the
sum of its incoming word prices, including the factor two used in the
connected estimate. Every individual word price is finite. -/
theorem finiteWindowOrdinary_wordEnvelope_of_preparedRows
    (w : Window) (g : ℝ) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (κ ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) {B A : ℝ≥0∞} (hB : B < ⊤) (hA : A < ⊤)
    (v : ∀ y : SectorWord 0, VM y.1 0)
    (hv : FiniteWindowOrdinaryPreparedRows w g J κ ρ j B A v) :
    let T := packet7InitialRadius w.D/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
      (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
    let M := torusReceivingWordMass T κ j (finiteWindowOrdinaryAsPlaneWords v)
    (∀ p, M p < ⊤) ∧ (∑' p, 2 * envelopeActivity ρ 1 j M p) ≤ 2 * (B+A) := by
  classical
  intro T R hRT M
  let : Fact (0 < R*T) := hRT
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let mass (y : SectorWord 0) :=
    nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ y.2.1) (v y)
  have hMass : (∑' y, mass y) ≤ B+A := by
    have hRT' : 0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius w.D/2*w.L) := hRT.out
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT', nativeJetFamilyMass, mass] using hv.1
  have hS (f m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin (m+1) → Fin 3)) :
      M ⟨f,m+1,z⟩ = 0 := by
    simp only [M, torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords,
      VectorMeasure.variation_zero, lintegral_zero_measure]
  constructor
  · rintro ⟨f,m,z⟩
    cases m with
    | zero =>
      rcases z with ⟨β,χ⟩
      have h := (ENNReal.le_tsum (f := mass) ⟨f,β,χ⟩).trans_lt
        (hMass.trans_lt (ENNReal.add_lt_top.mpr ⟨hB,hA⟩))
      let c := ENNReal.ofReal (ρ^f * (Real.sqrt R)^f *
        R^(ordinaryJetOrder (selectedPlaneDirections ∘ β)) / R^2)
      have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have h' : c * M ⟨f,0,β,χ⟩ < ⊤ := by
        have hSmul (x : Pos f 0) : (fun i => R • x i) = R • x := by
          funext i
          rfl
        have h'' : c * (∫⁻ x : Pos f 0, referenceUV_torusSteinerWeight (R*T) κ
            (fun i => R • x i) ∂(v ⟨f,β,χ⟩).variation) < ⊤ := by
          simpa only [mass, nativeJetMass, add_zero, c] using h
        simp_rw [hSmul] at h''
        exact h''
      exact ENNReal.lt_top_of_mul_ne_top_right h'.ne hc
    | succ m => rw [hS]; exact ENNReal.zero_lt_top
  · rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl (le_trans ?_ hMass)
    simp_rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro f
    rw [tsum_eq_zero_add' ENNReal.summable]
    have hTail (m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin (m+1) → Fin 3)) :
        envelopeActivity ρ 1 j M ⟨f,m+1,z⟩ = 0 := by
      simp only [envelopeActivity, hS, mul_zero, ite_self]
    simp only [hTail, tsum_zero, add_zero]
    apply ENNReal.tsum_le_tsum
    intro z
    by_cases hf : Even f ∧ 0 < f
    · have h := torusReceivingActivity_eq_nativeJetMass T κ ρ j
        (finiteWindowOrdinaryAsPlaneWords v) z.1 z.2 hf.1 hf.2 (Nat.zero_le 2)
      simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, ENNReal.ofReal_one, one_mul,
        finiteWindowOrdinaryAsPlaneWords, M, mass, R] using h.le
    · simp [envelopeActivity, hf]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
