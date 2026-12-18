-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedTests
import Mathlib.Tactic

/-! # Exact loop row with the two marked low tests -/

public section
open Classical
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- A matched loop with a fixed flavor is the sum of the two routed
marked tests. The formula also applies to labels outside that flavor,
with both sides projected by the same label indicators. -/
theorem jetWickMarkedLoop_hasSum
    {R : ℝ} (hR : R ≤ Real.pi) (F : Fin 2 → ℝ × ℝ → ℂ)
    (w : Fin 2) (hF : ContDiff ℝ ∞ (F w))
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ q : ℂ, F w (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    (slices : JetShellSlicesAt R (fun v => jetShellInverseDensity 1 (F v)))
    {n : ℕ} (φ : JetLowFamily R n) (l m : JetLeg) (x y : ℤ × ℤ) :
    HasSum (fun z : Fin 2 → ℤ =>
      let t := (-z 0, -z 1)
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        (((JetWickMarkedLeg.splitBlack w t).low slices φ l.1).jet l.2).value (jetShellSite x) *
        (((JetWickMarkedLeg.splitWhite w t).low slices φ m.1).jet m.2).value (jetShellSite y))
      (if jetBlackLabel w = l.1 ∧ m.1 = jetWhiteLabel w then
        jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (F v))
          l.2 m.2 w (x - y) else 0) := by
  simp only [JetWickMarkedLeg.low_jet]
  by_cases hb : jetBlackLabel w = l.1 <;> by_cases hw : m.1 = jetWhiteLabel w
  · simpa only [hb, hw, and_self, if_true] using
      jetShellMultiplierJets_hasSum_ballSlices R hR F w hF hz hsupp l.2 m.2 x y
  all_goals simp [hb, hw]

/-- The routed pair rows are absolutely summable with a uniform bound
on the split sites. The bound concerns the same split tests used in
the signed Wick expression. -/
theorem jetWickMarkedLoop_absMass
    {R : ℝ} (f : Fin 2 → ℂ → ℂ) (w : Fin 2) (l m : JetLeg)
    (hG1 : Summable (fun v => ‖jetShellMultiplierJets f JetMultiIndex.zero m.2 w v‖))
    (slices : JetShellSlicesAt R f) {n : ℕ} (φ : JetLowFamily R n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℤ × ℤ,
      let row := fun z : Fin 2 → ℤ =>
        let t := (-z 0, -z 1)
        ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
          (((JetWickMarkedLeg.splitBlack w t).low slices φ l.1).jet l.2).value (jetShellSite x) *
          (((JetWickMarkedLeg.splitWhite w t).low slices φ m.1).jet m.2).value (jetShellSite y)‖
      Summable row ∧ (∑' z, row z) ≤ B := by
  obtain ⟨B, hB, hb⟩ := jetShellMultiplierJets_ballSlice_absMass R f w l.2 m.2 hG1
  refine ⟨B, hB, ?_⟩
  intro x y
  simp only [JetWickMarkedLeg.low_jet]
  by_cases h₁ : jetBlackLabel w = l.1 <;> by_cases h₂ : m.1 = jetWhiteLabel w
  · simpa only [if_pos h₁, if_pos h₂] using hb x y
  all_goals simp [h₁, h₂, hB]

/-- Summing the loop's intermediate positions and its two possible
flavors recovers the original color-ordered covariance, including the
zero entries. -/
theorem jetWickMarkedLoop_hasSum_pairing
    {R : ℝ} (hR : R ≤ Real.pi) (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    (slices : JetShellSlicesAt R (fun v => jetShellInverseDensity 1 (F v)))
    {n : ℕ} (φ : JetLowFamily R n) (l m : JetLeg) (x y : ℤ × ℤ)
    (hG1 : ∀ w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m.2 w v‖)) :
    let f := fun v => jetShellInverseDensity 1 (F v)
    let L := fun z : Fin 2 × (Fin 2 → ℤ) =>
      let t := (-z.2 0, -z.2 1)
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        (((JetWickMarkedLeg.splitBlack z.1 t).low slices φ l.1).jet l.2).value (jetShellSite x) *
        (((JetWickMarkedLeg.splitWhite z.1 t).low slices φ m.1).jet m.2).value (jetShellSite y)
    Summable (fun z => ‖L z‖) ∧ HasSum L
      (jetKernelOneStepShellPairing (jetShellMultiplierJets f) (l, x) (m, y)) := by
  intro f L
  have hfiber (w : Fin 2) : Summable (fun z : Fin 2 → ℤ => ‖L (w, z)‖) := by
    obtain ⟨_, _, h⟩ := jetWickMarkedLoop_absMass f w l m (hG1 w) slices φ
    exact (h x y).1
  have hs : Summable (fun z => ‖L z‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hfiber, Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  have hsum := hs.of_norm.hasSum
  suffices heq : ∑' z, L z = jetKernelOneStepShellPairing (jetShellMultiplierJets f)
      (l, x) (m, y) by exact heq ▸ hsum
  rw [hs.of_norm.tsum_prod, tsum_fintype]
  have hh (w : Fin 2) : (∑' z : Fin 2 → ℤ, L (w, z)) =
      if jetBlackLabel w = l.1 ∧ m.1 = jetWhiteLabel w then
        jetShellMultiplierJets f l.2 m.2 w (x - y) else 0 :=
    (jetWickMarkedLoop_hasSum hR F w (hF w) (hz w) (hsupp w) slices φ l m x y).tsum_eq
  simp_rw [hh]
  obtain ⟨α, a⟩ := l
  obtain ⟨β, b⟩ := m
  fin_cases α <;> fin_cases β <;>
    simp [Fin.sum_univ_two, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor,
      jetKernelOneStepShellPairing]

end TiltedIsing.Impl.RG
