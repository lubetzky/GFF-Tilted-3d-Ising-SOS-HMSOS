-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVCellCoordinates
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellCell
public import TiltedIsing.Impl.RG.ReferenceLatticeUVBubbleRectangle
import TiltedIsing.Impl.RG.ReferenceLatticeUVShellMeasurability
import Mathlib.Tactic

/-! # The cell integral of a same-chirality shell pair -/

public section
namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Cell orthogonality identifies the shell-pair integral with minus the
zero-transfer shell bubble. -/
theorem referenceLatticeTorusShellPair_cell_integral_eq_neg_bubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h j : ℤ) (hh : h ≤ N) (hj : j ≤ N)
    (ω : Bool) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      referenceLatticeTorusShellPair χ B h j ω ω (QuotientAddGroup.mk x)) =
      -referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0 := by
  classical
  let S := (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset
  have hv : (referenceLatticeVolume B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  have hs (k l : ℤ × ℤ) :
      (k.1 + l.1 + 1 = 0 ∧ k.2 + l.2 + 1 = 0) ↔
        l = referenceLatticeInversion k := by
    rcases k with ⟨k₁, k₂⟩
    rcases l with ⟨l₁, l₂⟩
    simp only [referenceLatticeInversion, Prod.mk.injEq]
    omega
  rw [referenceLatticeTorusShellPair_cell_integral_eq_sum χ B hB N h j hh hj ω ω]
  change (∑ k ∈ S, ∑ l ∈ S, _) = _
  have heval (k l : ℤ × ℤ) :
      (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
          (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
            Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) /
              (referenceLatticeVolume B : ℂ)) *
          (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ω l *
            Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l) x : ℝ)) /
              (referenceLatticeVolume B : ℂ))) =
      (if l = referenceLatticeInversion k then
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ω l else 0) /
          (referenceLatticeVolume B : ℂ) := by
    have hf : (fun x : ℝ × ℝ =>
          (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
            Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) /
              (referenceLatticeVolume B : ℂ)) *
          (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ω l *
            Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l) x : ℝ)) /
              (referenceLatticeVolume B : ℂ))) =
        fun x => (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
          referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ω l /
          (referenceLatticeVolume B : ℂ) ^ 2) *
          (Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) *
          Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l) x : ℝ))) := by
      funext x
      ring
    rw [hf, integral_const_mul, referenceLattice_period_cell_phase_orthogonality]
    by_cases hl : l = referenceLatticeInversion k
    · simp only [if_pos hl, if_pos ((hs k l).mpr hl)]
      field_simp
    · simp only [if_neg hl, if_neg (mt (hs k l).mp hl), mul_zero, zero_div]
  simp_rw [heval, ← Finset.sum_div]
  have hsum : (∑ k ∈ S, ∑ l ∈ S,
      if l = referenceLatticeInversion k then
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ω l else 0) =
      -(referenceLatticeVolume B : ℂ) * referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0 := by
    rw [← referenceLattice_oppositeShellPair_doubleSum_eq_neg_bubble χ B hB N h j ω]
    rw [Finset.sum_subtype (F := referenceLatticeRetainedModeFintype χ B hB N) S (fun _ => (referenceLatticeRetainedModeSet_finite χ B hB N).mem_toFinset)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_subtype (F := referenceLatticeRetainedModeFintype χ B hB N) S (fun _ => (referenceLatticeRetainedModeSet_finite χ B hB N).mem_toFinset)]
    rfl
  rw [hsum]
  field_simp

/-- The zero-transfer bubble is the negative integral of the corresponding
physical shell pair over the period quotient. -/
theorem referenceLatticeTorusShellPair_quotient_integral_eq_neg_bubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h j : ℤ) (hh : h ≤ N) (hj : j ≤ N)
    (ω : Bool) :
    (∫ x, referenceLatticeTorusShellPair χ B h j ω ω x ∂
      referenceLatticePeriodQuotientMeasure B hB) =
      -referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0 := by
  have hm : Measurable (referenceLatticeTorusShellPair χ B h j ω ω) := by
    apply QuotientAddGroup.measurable_from_quotient.mpr
    change Measurable (fun x : ℝ × ℝ => referenceLatticeTorusShellImageKernel χ B h ω x *
      referenceLatticeTorusShellImageKernel χ B j ω x)
    exact ((referenceLatticeTorusShellImageKernel_continuous χ B hB h ω).mul
      (referenceLatticeTorusShellImageKernel_continuous χ B hB j ω)).measurable
  rw [referenceLatticePeriodQuotientMeasure_complex_integral B hB _ hm.aestronglyMeasurable]
  exact referenceLatticeTorusShellPair_cell_integral_eq_neg_bubble χ B hB N h j hh hj ω

/-- The outer shell-pair zeroth moment is the reversed bubble increment. -/
theorem referenceLatticeTorusShellPair_outer_integrals_eq_bubble_sub
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (M : ℤ) (H N : ℕ) (hM : M ≤ 0) (hHN : H ≤ N)
    (ω : Bool)
    (hz : ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0) :
    (∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
        ∫ x, referenceLatticeTorusShellPair χ B h j ω ω x ∂
          referenceLatticePeriodQuotientMeasure B hB) +
    (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
        ∫ x, referenceLatticeTorusShellPair χ B h j ω ω x ∂
          referenceLatticePeriodQuotientMeasure B hB) =
      referenceLatticeTorusBubble χ B hB H ω 0 -
        referenceLatticeTorusBubble χ B hB N ω 0 := by
  have hi (h j : ℤ) (hh : h ≤ N) (hj : j ≤ N) :=
    referenceLatticeTorusShellPair_quotient_integral_eq_neg_bubble χ B hB N h j hh hj ω
  have hH : (H : ℤ) ≤ N := Int.ofNat_le.mpr hHN
  rw [← neg_sub (referenceLatticeTorusBubble χ B hB N ω 0),
    referenceLatticeTorusBubble_zero_sub_eq_outer_shellBlocks χ B hB M H N hM hHN ω hz, neg_add]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hi h j (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2 (Finset.mem_Icc.mp hj).2
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hi h j ((Finset.mem_Icc.mp hh).2.trans hH)
      (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).2

/-- The zeroth moment of the outer shell rectangle tends to zero uniformly
on compact unit-determinant shape families and all dilations at least one. -/
theorem referenceLatticeTorusShellPair_outer_integrals_uniform_small
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, |B.det| = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ (M : ℤ), M ≤ 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ ω : Bool,
      ‖(∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
          ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
            ∫ x, referenceLatticeTorusShellPair χ (t • B) h j ω ω x ∂
              referenceLatticePeriodQuotientMeasure (t • B) hB) +
        (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
          ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
            ∫ x, referenceLatticeTorusShellPair χ (t • B) h j ω ω x ∂
              referenceLatticePeriodQuotientMeasure (t • B) hB)‖ < ε := by
  obtain ⟨H₀, hH₀⟩ := referenceLatticeTorusBubble_zero_uniform_cauchy χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM hz ω
  rw [referenceLatticeTorusShellPair_outer_integrals_eq_bubble_sub χ (t • B)
    hB M H N hM hHN ω hz]
  simpa only [dist_eq_norm] using hH₀ H N hH hHN B hBK t ht hB ω

end TiltedIsing.Impl.RG
