-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralCubicRoots
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandPosition
import TiltedIsing.Impl.RG.ReferenceLatticeChiralCellBessel
import TiltedIsing.Impl.RG.ReferenceLatticeChiralLowModeMass
import Mathlib.Tactic

/-! # Fourier mass for a fixed offset above the adaptive cutoff -/

public section

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

/-- Bessel applied row by row bounds the squared Hilbert–Schmidt mass of a
sum of Fourier multipliers acting on spatially disjoint input pieces. -/
theorem referenceLatticeChiralHSSq_le_of_disjoint
    {ι α : Type*} [Fintype ι] [Fintype α]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (m : ι → ℤ × ℤ) (hm : Function.Injective m)
    (g : α → ι → ℂ) (P : α → (ℝ × ℝ) → ℂ)
    (hdisj : ∀ i j x, P i x ≠ 0 → P j x ≠ 0 → i = j) :
    let μ := (volume : Measure (ℝ × ℝ)).restrict
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
    (∀ j, Integrable (P j) μ) →
    (∀ j, Integrable (fun x => ‖P j x‖ ^ 2) μ) →
    referenceLatticeVolume B * referenceLatticeChiralHSSq
      (fun k l => ∑ j, g j k * referenceLatticeChiralFieldMoment B hB (P j) (m k - m l) 0) ≤
      ∑ j, (∑ k, ‖g j k‖ ^ 2) * ∫ x, ‖P j x‖ ^ 2 ∂μ := by
  classical
  intro μ hP hP₂
  let F := fun k x => ∑ j, g j k * P j x
  have hF (k) : Integrable (F k) μ :=
    integrable_finsetSum _ (fun j _ => (hP j).const_mul _)
  have hsq (k x) : ‖F k x‖ ^ 2 = ∑ j, ‖g j k‖ ^ 2 * ‖P j x‖ ^ 2 := by
    by_cases hex : ∃ j, P j x ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hz (l) (hl : l ≠ j) : P l x = 0 := by
        by_contra h
        exact hl (hdisj l j x h hj)
      rw [show F k x = g j k * P j x from Finset.sum_eq_single j
        (by intro l _ hl; simp [hz l hl]) (by simp)]
      rw [norm_mul, mul_pow]
      symm
      refine Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)
      simp [hz l hl]
    · push Not at hex
      simp [F, hex]
  have hF₂ (k) : Integrable (fun x => ‖F k x‖ ^ 2) μ := by
    simp_rw [hsq]
    exact integrable_finsetSum _ (fun j _ => (hP₂ j).const_mul _)
  have ha (k p) : referenceLatticeChiralFieldMoment B hB (F k) p 0 =
      ∑ j, g j k * referenceLatticeChiralFieldMoment B hB (P j) p 0 := by
    let H := fun x => referenceLatticeChiralPhase B p x *
      referenceLatticeChiralPhase B (referenceLatticeInversion 0) x
    have hHm : Continuous H := by
      unfold H referenceLatticeChiralPhase momentumPairing
      fun_prop
    have hH (x) : ‖H x‖ ≤ 1 := by
      simp [H, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
    have hI (j) : Integrable (fun x => H x * P j x) μ :=
      (hP j).bdd_mul hHm.aestronglyMeasurable (Filter.Eventually.of_forall hH)
    change (∫ x, H x * F k x ∂μ) / _ = ∑ j, g j k * ((∫ x, H x * P j x ∂μ) / _)
    simp_rw [F, Finset.mul_sum, mul_left_comm (H _)]
    rw [integral_finsetSum _ (fun j _ => (hI j).const_mul _), Finset.sum_div]
    simp only [integral_const_mul, mul_div_assoc]
  have hrow (k) : referenceLatticeVolume B *
      (∑ l, ‖∑ j, g j k * referenceLatticeChiralFieldMoment B hB (P j) (m k - m l) 0‖ ^ 2) ≤
      ∑ j, ‖g j k‖ ^ 2 * ∫ x, ‖P j x‖ ^ 2 ∂μ := by
    let e : ι ↪ ℤ × ℤ := ⟨fun l => m k - m l, fun l l' h => hm (sub_right_inj.mp h)⟩
    have h := referenceLatticeChiralFieldMoment_bessel B hB (F k)
      (Finset.univ.map e) (hF k) (hF₂ k)
    rw [Finset.sum_map] at h
    simp_rw [hsq] at h
    rw [integral_finsetSum _ (fun j _ => (hP₂ j).const_mul _)] at h
    simp only [integral_const_mul, e, ha] at h
    exact h
  unfold referenceLatticeChiralHSSq
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => hrow k).trans_eq ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

/-- The normalized squared mass of a shell multiplier is uniform on the
compact shape family. The inverse radius bound cancels the radius from the
absolute multiplier mass. -/
theorem referenceLatticeChiralShell_mode_sq_mass_bound
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • S).det ≠ 0)
        (N : ℕ) (h : ℤ) (ω : Bool),
        (∑ k : ReferenceLatticeRetainedMode χ (t • S) hB N,
          ‖referenceLatticeTorusShellPropagator χ (t • S) h ω k.1‖ ^ 2) ≤
          C * referenceLatticeVolume (t • S) := by
  obtain ⟨C, hC, hmass⟩ := referenceLatticeChiralShell_mode_mass_bound K hK hdet hvol
  refine ⟨2 * C, by positivity, ?_⟩
  intro S hS t ht χ hB N h ω
  let g := fun k : ReferenceLatticeRetainedMode χ (t • S) hB N =>
    ‖referenceLatticeTorusShellPropagator χ (t • S) h ω k.1‖
  let b := (2 : ℝ) ^ (-(h - 1))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  change (∑ k, g k ^ 2) ≤ _
  calc
    _ ≤ ∑ k, b * g k := by
      apply Finset.sum_le_sum
      intro k _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (referenceLatticeShellPropagator_norm_le χ (referenceLatticeModeMomentum (t • S))
          h ω k.1) (norm_nonneg _)
    _ = b * ∑ k, g k := (Finset.mul_sum ..).symm
    _ ≤ b * (C * referenceLatticeVolume (t • S) * (2 : ℝ) ^ h) :=
      mul_le_mul_of_nonneg_left (hmass S hS t ht χ hB N h ω) hb
    _ = _ := by
      dsimp [b]
      rw [show (-(h - 1) : ℤ) = 1 + -h by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg]
      have hp : (2 : ℝ) ^ h ≠ 0 := zpow_ne_zero _ (by norm_num)
      field_simp

end TiltedIsing.Impl.RG
