-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandSplit
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandPosition
import TiltedIsing.Impl.RG.ReferenceLatticeChiralFourierFactorBounds
import TiltedIsing.Impl.RG.ReferenceLatticeChiralWeightedMass
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import Mathlib.Tactic

/-! # The localized trace budget of one intermediate shell, -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

/-- A single chiral propagator shell followed by multiplication and compressed
to the ultraviolet retained modes. -/
noncomputable def referenceLatticeChiralShellMatrix
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (h : ℤ) (a : (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
  fun i j =>
    let e := referenceLatticeModeEnumeration χ B hB N
    referenceLatticeTorusShellPropagator χ B h ω (e i).1 * a ((e i).1 - (e j).1)

/-- A source confined within a fixed physical distance of its center costs
at most `C 2^h ‖A‖₂` in trace duality on an intermediate shell. -/
theorem referenceLatticeChiralShellMatrix_trace_mul_le
    (χ : ReferenceLatticeProfile) (d : ℝ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ (hB : (t • S).det ≠ 0) (N : ℕ) (h : ℤ), 0 ≤ h → h ≤ N →
      ∀ (ω : Bool) (z : ℝ × ℝ) (A : (ℝ × ℝ) → ℂ),
        let B := t • S
        let μ := (volume : Measure (ℝ × ℝ)).restrict
          (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
        let ι := Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))
        Measurable A → Integrable A μ → Integrable (fun y => ‖A y‖ ^ 2) μ →
        (∀ y, d < momentumNorm (z - y) → A y = 0) →
        ∀ X : Matrix ι ι ℂ,
          ‖(X * referenceLatticeChiralShellMatrix χ B hB N ω h
            (fun p => referenceLatticeChiralFieldMoment B hB A p 0)).trace‖ ≤
            ‖X‖ * C * (2 : ℝ) ^ h * Real.sqrt (∫ y, ‖A y‖ ^ 2 ∂μ) := by
  classical
  obtain ⟨C₀, hC₀, hcount⟩ := referenceLattice_compact_dilated_shiftedBall_count K hK hdet
  obtain ⟨D, hD, hweights⟩ := referenceLatticeChiralShell_exists_weighted_sq_mass χ d K hK hdet
  refine ⟨Real.sqrt (5 * C₀ * D) * Real.sqrt D, by positivity, ?_⟩
  intro S hS t ht hB N h hh hN ω z A B μ ι hA hAint hA₂ hsupp X
  let V := referenceLatticeVolume B
  let s : ℝ := (2 : ℝ) ^ h
  have hV : 0 < V := referenceLatticeVolume_pos B hB
  have ht₀ : 0 < t := by linarith
  have hs : 1 ≤ s := one_le_zpow₀ (by norm_num) hh
  have hs₀ : 0 < s := by linarith
  obtain ⟨w, hw, hwpos, hw₂, hwmass, hKmass⟩ := hweights S hS t ht hB z
  let e := referenceLatticeModeEnumeration χ B hB N
  let k := fun i : ι => (e i).1
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  let g := fun i : ι => referenceLatticeTorusShellPropagator χ B h ω (k i)
  let a := fun p => referenceLatticeChiralFieldMoment B hB A p 0
  let U := referenceLatticeChiralFourierFactorLeft B k g w
  let W := referenceLatticeChiralFourierFactorRight B k g a w
  let active := (Finset.univ : Finset ι).filter (fun i => g i ≠ 0)
  let E := ∫ y, ‖A y‖ ^ 2 ∂μ
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hcard : (active.card : ℝ) ≤ 5 * C₀ * V * s ^ 2 := by
    obtain ⟨hb, hnum⟩ := hcount S hS t ht₀ ((2 : ℝ) ^ (h + 1)) (by positivity)
    have hm (i : ι) (hi : i ∈ active) : k i ∈ hb.toFinset := by
      have hgi := (Finset.mem_filter.mp hi).2
      have hcut : referenceLatticeTorusShellCutoff χ B h (k i) ≠ 0 := by
        intro hz
        exact hgi (by simp [g, referenceLatticeShellPropagator, hz])
      exact hb.mem_toFinset.mpr (referenceLatticeShellCutoff_ne_zero_support χ
        (referenceLatticeModeMomentum B) h (k i) hcut).2.le
    have hc := Finset.card_le_card_of_injOn k hm hk.injOn
    have hc' : (active.card : ℝ) ≤
        ((referenceLatticeShiftedBall B ((2 : ℝ) ^ (h + 1))).ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hb]
      exact_mod_cast hc
    have hpow : (2 : ℝ) ^ (h + 1) = 2 * s := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    refine (hc'.trans hnum).trans ?_
    rw [hpow, show V = t ^ 2 by simp [V, B, referenceLatticeVolume_dilate, hvol S hS]]
    have hts : 1 ≤ t * s := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs)]
    have hts' : 1 ≤ t ^ 2 * s ^ 2 := by
      rw [← mul_pow]
      nlinarith [sq_nonneg (t * s - 1)]
    nlinarith [mul_nonneg hC₀.le (sub_nonneg.mpr hts')]
  have hUmeas : Measurable U := by
    have hto : Continuous (@WithLp.toLp 2 (ι → ℂ)) := PiLp.continuous_toLp 2 _
    apply hto.measurable.comp
    apply Measurable.of_eval
    intro i
    by_cases hi : g i = 0
    · simp [hi]
    · have hp : Continuous (referenceLatticeChiralPhase B (k i)) := by
        unfold referenceLatticeChiralPhase momentumPairing
        fun_prop
      simp only [ite_eq_right hi]
      have hw' : Measurable (fun x => (w x : ℂ)) := Complex.continuous_ofReal.measurable.comp hw
      exact hw'.mul hp.measurable
  have hUn (x : ℝ × ℝ) : ‖U x‖ ^ 2 = (active.card : ℝ) * w x ^ 2 :=
    referenceLatticeChiralFourierFactorLeft_norm_sq B k g w x
  have hU₂ : Integrable (fun x => ‖U x‖ ^ 2) μ := by
    simpa only [hUn] using hw₂.const_mul (active.card : ℝ)
  have hU : MemLp U 2 μ := (memLp_two_iff_integrable_sq_norm hUmeas.aestronglyMeasurable).mpr hU₂
  have hUL : (∫ x, ‖U x‖ ^ 2 ∂μ) ≤ (5 * C₀ * D) * V * s ^ 2 := by
    simp_rw [hUn]
    rw [integral_const_mul]
    calc
      _ ≤ (5 * C₀ * V * s ^ 2) * D :=
        mul_le_mul hcard hwmass (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hFourier (x : ℝ × ℝ) :
      (∑ i, g i * referenceLatticeChiralPhase B (k i) x) / (V : ℂ) =
        referenceLatticeTorusShellImageKernel χ B h ω x := by
    rw [← referenceLattice_shell_finite_poisson_normalized χ B hB N h hN ω x]
    congr 1
    rw [e.sum_comp (fun k => referenceLatticeTorusShellPropagator χ B h ω k.1 *
      referenceLatticeChiralPhase B k.1 x)]
    symm
    exact Finset.sum_subtype
      (F := referenceLatticeRetainedModeFintype χ B hB N)
      (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset
      (fun _ => (referenceLatticeRetainedModeSet_finite χ B hB N).mem_toFinset) _
  have hweighted := hKmass h hh ω A hA hA₂ hsupp
  let G := fun x => (∑ i, g i * referenceLatticeChiralPhase B (k i) x) / (V : ℂ)
  have hweighted' : (∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (‖(w x : ℂ)⁻¹ * G (y - x) * A y‖ ^ 2) ∂μ ∂μ) ≤ ENNReal.ofReal (D * E) := by
    change (∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (‖(w x : ℂ)⁻¹ * ((∑ i, g i * referenceLatticeChiralPhase B (k i) (y - x)) /
        (V : ℂ)) * A y‖ ^ 2) ∂μ ∂μ) ≤ _
    simp_rw [hFourier]
    exact hweighted
  obtain ⟨hW, hWR⟩ := referenceLatticeChiralFourierFactorRight_sq_bound B hB k hk g A w hw
    (D * E) (mul_nonneg hD hE) hAint hA₂ hweighted'
  let L := referenceLatticeChiralShellMatrix χ B hB N ω h a
  have hL (i j : ι) : ((V : ℂ) • L) i j = ∫ x, U x i * W x j ∂μ :=
    (referenceLatticeChiralFourierFactor_integral B hB k hk g a w
      (fun x => (hwpos x).ne') i j).symm
  have hTr := referenceLatticeChiral_trace_mul_integral_rankOne_le μ X
    ((V : ℂ) • L) U W hU hW hL
  rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hV] at hTr
  apply (mul_le_mul_iff_right₀ hV).mp
  refine hTr.trans ?_
  calc
    _ ≤ ‖X‖ * Real.sqrt ((5 * C₀ * D) * V * s ^ 2) * Real.sqrt (V * (D * E)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUL) (norm_nonneg _))
        (Real.sqrt_le_sqrt hWR) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (5 * C₀ * D) * V), Real.sqrt_sq_eq_abs, abs_of_pos hs₀,
        Real.sqrt_mul (by positivity : 0 ≤ 5 * C₀ * D),
        Real.sqrt_mul hV.le, Real.sqrt_mul hD]
      linear_combination (‖X‖ * Real.sqrt (5 * C₀ * D) * s * Real.sqrt D * Real.sqrt E) *
        Real.sq_sqrt hV.le

end TiltedIsing.Impl.RG
