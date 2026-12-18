-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBoxAmplitudes
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralChartEnergy
import TiltedIsing.Impl.RG.ReferenceLatticeChiralChartIntegral
import Mathlib.Tactic

/-! # Uniform squared amplitude budget for the adaptive cutoffs -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Box amplitudes for a Fourier source can be chosen before the shell split.
Their squared sum is controlled by the physical (H^2) norm uniformly over
the designated compact family of unit-volume shapes and all (t ge 1). -/
theorem referenceLatticeChiralGrid_amplitudes_le_H2
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      let B := t • S
      let n := ⌈t⌉₊
      let δ := t / n
      let e := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).symm
      ∀ (hB : B.det ≠ 0) (A : (ℤ × ℤ) →₀ ℂ),
        let F := referenceLatticeChiralSourceField B A
        ∃ a : Fin (n * n) → ℝ, (∀ i, 0 ≤ a i) ∧
          (∀ i x, x ∈ referenceLatticeChiralGridBox S δ (e i) → ‖F x‖ ≤ a i) ∧
          (∑ i, a i ^ 2) ≤ C * referenceLatticeSourceH2Sq B A := by
  obtain ⟨C, hC, hE⟩ := referenceLatticeChiralChart_energy_le_H2 K hK
  refine ⟨9 * C, by positivity, ?_⟩
  intro S hS t ht B n δ e hB A F
  obtain ⟨hn, hδ, _⟩ := referenceLatticeChiralGrid_width_bounds t ht
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have htδ : t = δ * n := (div_mul_cancel₀ t hnR).symm
  let T := referenceLatticeMatrixApply S
  have hT : Continuous T := by unfold T referenceLatticeMatrixApply; fun_prop
  let W := referenceLatticeChiralChartMultipliers S B
  let f := referenceLatticeChiralWeightedSource B A (fun _ => 1)
  let fx := referenceLatticeChiralWeightedSource B A (fun p => (W p).1)
  let fy := referenceLatticeChiralWeightedSource B A (fun p => (W p).2)
  let fxy := referenceLatticeChiralWeightedSource B A (fun p => (W p).2 * (W p).1)
  have hf : f = F := by
    funext z
    simp [f, F, referenceLatticeChiralWeightedSource, referenceLatticeChiralSourceField_eq_periodic_sum]
  have hcont (w : (ℤ × ℤ) → ℂ) : Continuous (referenceLatticeChiralWeightedSource B A w ∘ T) :=
    (referenceLatticeChiralWeightedSource_continuous B A w).comp hT
  have h₁ (x y : ℝ) : HasDerivAt (fun s => f (T (s, y))) (fx (T (x, y))) x := by
    simpa only [f, fx, W, mul_one] using
      referenceLatticeChiralWeightedSource_chart_first S B A (fun _ => 1) x y
  have h₂ (x y : ℝ) : HasDerivAt (fun s => f (T (x, s))) (fy (T (x, y))) y := by
    simpa only [f, fy, W, mul_one] using
      referenceLatticeChiralWeightedSource_chart_second S B A (fun _ => 1) x y
  have h₁₂ (x y : ℝ) : HasDerivAt (fun s => fx (T (x, s))) (fxy (T (x, y))) y :=
    referenceLatticeChiralWeightedSource_chart_second S B A (fun p => (W p).1) x y
  obtain ⟨b, hb, hbox, hsum⟩ :=
    referenceLatticeChiralGrid_amplitudes_le_chart_energy n δ hδ (f ∘ T) (fx ∘ T) (fy ∘ T) (fxy ∘ T)
      (hcont _) (hcont _) (hcont _) (hcont _) h₁ h₂ h₁₂
  refine ⟨b ∘ e, fun i => hb (e i), ?_, ?_⟩
  · intro i x hx
    let y := referenceLatticeMatrixApply S⁻¹ x
    have hy : y ∈ referenceLatticeChiralGridBox 1 δ (e i) := by
      simpa only [referenceLatticeChiralGridBox, Set.mem_preimage, inv_one, referenceLatticeMatrixApply_one] using hx
    have he : T y = x := by
      unfold T y
      rw [referenceLatticeMatrixApply_mul, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr (hdet S hS)),
        referenceLatticeMatrixApply_one]
    have hh : ‖f (T y)‖ ≤ b (e i) := hbox (e i) y hy
    change ‖F x‖ ≤ b (e i)
    simpa only [he, hf] using hh
  · let E := fun z => ‖f z‖ ^ 2 + ‖fy z‖ ^ 2 + (‖fx z‖ ^ 2 + ‖fxy z‖ ^ 2)
    have hi := referenceLatticeChiralChart_integral S (hdet S hS) (hvol S hS)
      t (by linarith) hB E
    change (∑ i, b i ^ 2) ≤
      9 * ∫ z in (Set.Icc 0 (δ * n) ×ˢ Set.Icc 0 (δ * n)), E (T z) at hsum
    rw [← htδ, hi] at hsum
    rw [show (∑ i, ((b ∘ e) i) ^ 2) = ∑ j, b j ^ 2 from e.sum_comp (fun j => b j ^ 2),
      mul_assoc]
    exact hsum.trans (mul_le_mul_of_nonneg_left (hE S hS B hB A) (by norm_num))

end TiltedIsing.Impl.RG
