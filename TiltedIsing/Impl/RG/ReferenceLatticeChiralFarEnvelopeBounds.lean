-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandFarEnvelope
import TiltedIsing.Impl.RG.ReferenceLatticeShellPositionBounds
import TiltedIsing.Impl.RG.ReferenceLatticeTorusImage
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import Mathlib.Tactic

/-! # Uniform spatial bounds on the common high-band envelope -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The envelope is periodic, by translating the integer image label. -/
theorem referenceLatticeChiralFarEnvelope_add_period
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (x : ℝ × ℝ) (m : ℤ × ℤ) :
    referenceLatticeChiralFarEnvelope B a (x + referenceLatticePeriodHom B m) =
      referenceLatticeChiralFarEnvelope B a x := by
  unfold referenceLatticeChiralFarEnvelope
  rw [← (Equiv.addRight m).tsum_eq]
  apply tsum_congr
  intro n
  change ENNReal.ofReal (Real.exp (-a * Real.sqrt (momentumNorm
    (-(x + referenceLatticePeriodHom B m) + referenceLatticePeriodHom B (n + m))))) = _
  rw [map_add, show -(x + referenceLatticePeriodHom B m) +
    (referenceLatticePeriodHom B n + referenceLatticePeriodHom B m) =
    -x + referenceLatticePeriodHom B n by abel]

/-- The envelope has the same value at opposite differences. -/
theorem referenceLatticeChiralFarEnvelope_neg
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (x : ℝ × ℝ) :
    referenceLatticeChiralFarEnvelope B a (-x) =
      referenceLatticeChiralFarEnvelope B a x := by
  unfold referenceLatticeChiralFarEnvelope
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  apply tsum_congr
  intro n
  simp only [neg_neg, Equiv.neg_apply, map_neg]
  rw [show x + -referenceLatticePeriodHom B n =
    -(-x + referenceLatticePeriodHom B n) by abel]
  simp only [momentumNorm, Prod.fst_neg, Prod.snd_neg, neg_sq]

/-- Compact shape control and dilation at least one give a uniform
pointwise bound on the entire periodized envelope. -/
theorem referenceLatticeChiralFarEnvelope_compact_le
    (a : ℝ) (ha : 0 < a) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ x,
      referenceLatticeChiralFarEnvelope (t • S) a x ≤ D := by
  obtain ⟨b, hb, hcoerce⟩ := referenceLattice_compact_dilated_coercivity K hK hdet
  obtain ⟨D, hD, hsum⟩ := referenceLattice_shifted_exp_sqrt_sum_bound
    (a * Real.sqrt b) (by positivity)
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_lt_top, ?_⟩
  intro S hS t ht x
  have ht₀ : 0 < t := by linarith
  let B := t • S
  have hB : B.det ≠ 0 := by
    simp [B, ht₀.ne', hdet S hS]
  let E := referenceLatticeMatrixContinuousLinearEquiv B hB
  obtain ⟨u, hu⟩ := E.surjective x
  have hx : referenceLatticeMatrixApply B u = x :=
    (referenceLatticeMatrixContinuousLinearEquiv_apply B hB u).symm.trans hu
  obtain ⟨v, m, huv, hv⟩ := referenceLattice_centered_representative u
  have hmat : x = referenceLatticeMatrixApply B v + referenceLatticePeriodHom B m := by
    rw [← hx, huv]
    ext <;> simp [referenceLatticeMatrixApply, referenceLatticePeriodHom] <;> ring
  change referenceLatticeChiralFarEnvelope B a x ≤ _
  rw [hmat, referenceLatticeChiralFarEnvelope_add_period]
  obtain ⟨hSummable, hBound⟩ := hsum v hv
  unfold referenceLatticeChiralFarEnvelope
  refine (ENNReal.tsum_le_tsum (g := fun n : ℤ × ℤ => ENNReal.ofReal
    (Real.exp (-(a * Real.sqrt b) * Real.sqrt (momentumNorm (((n.1 : ℝ), (n.2 : ℝ)) - v)))))
    (fun n => ?_)).trans ?_
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    let w : ℝ × ℝ := ((n.1 : ℝ), (n.2 : ℝ)) - v
    have hco := hcoerce S hS t ht₀ w
    have hw : b * momentumNorm w ≤ momentumNorm (referenceLatticeMatrixApply B w) := by
      exact (mul_le_mul_of_nonneg_right (by nlinarith) (momentumNorm_nonneg w)).trans hco
    have heq : -referenceLatticeMatrixApply B v + referenceLatticePeriodHom B n =
        referenceLatticeMatrixApply B w := by
      ext <;> simp [referenceLatticeMatrixApply, referenceLatticePeriodHom, w] <;> ring
    rw [heq]
    have hr := Real.sqrt_le_sqrt hw
    rw [Real.sqrt_mul hb.le] at hr
    nlinarith
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hSummable]
    exact ENNReal.ofReal_le_ofReal hBound

/-- The squared envelope has uniformly bounded translated cell mass. -/
theorem referenceLatticeChiralFarEnvelope_compact_sq_mass
    (a : ℝ) (ha : 0 < a) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ (hB : (t • S).det ≠ 0) (y : ℝ × ℝ),
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • S) hB),
        referenceLatticeChiralFarEnvelope (t • S) a (x - y) ^ 2) ≤ D := by
  obtain ⟨C, hC, hpt⟩ := referenceLatticeChiralFarEnvelope_compact_le a ha K hK hdet
  obtain ⟨L, hL, hm⟩ := referenceLatticeChiralFarEnvelope_translated_mass a ha
  refine ⟨L * C, ENNReal.mul_lt_top hL hC, ?_⟩
  intro S hS t ht hB y
  calc
    _ ≤ ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • S) hB),
        referenceLatticeChiralFarEnvelope (t • S) a (x - y) * C := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [pow_two]
      exact mul_le_mul le_rfl (hpt S hS t ht (x - y)) (by positivity) (by positivity)
    _ = _ := by
      have hmeas : Measurable (fun x : ℝ × ℝ =>
          referenceLatticeChiralFarEnvelope (t • S) a (x - y)) :=
        (referenceLatticeChiralFarEnvelope_measurable (t • S) a).comp
          (measurable_id.sub measurable_const)
      rw [lintegral_mul_const _ hmeas, hm (t • S) hB y]

end TiltedIsing.Impl.RG
