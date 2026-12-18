-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialSupportMass
public import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeMarkedMono
import Mathlib.Tactic

/-! # Unweighted bilinear control from the rooted initial defect mass -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The initial bilinear uses only degree-two support. Its unweighted
position sum is paid for by two powers of the degree reserve in the
rooted defect mass. -/
theorem sourceRGRawBilinear_absoluteMass_le_of_initialRootedDefectMass
    [LinearOrder FieldOccurrence] (E : TorusFirstTreesPlanarSourceEdge)
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) (ω ω' : Fin 2)
    {a c B : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hB : 0 ≤ B)
    (hMass : (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal (‖K S.val‖ * c ^ S.val.card *
        Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
        ENNReal.ofReal B) :
    let V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let A : Fin 2 → JetLeg :=
      ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω', JetMultiIndex.zero)]
    Summable (fun x => ‖V 2 A x‖) ∧ (∑' x, ‖V 2 A x‖) ≤ B / c^2 := by
  intro V A
  classical
  let K' (S : Finset FieldOccurrence) := if S.card = 2 then (c : ℂ)^2 * K S else 0
  have hMass' : (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal ‖K' S.val‖) ≤ ENNReal.ofReal B := by
    refine (ENNReal.tsum_le_tsum fun S => ?_).trans hMass
    by_cases h : S.val.card = 2
    · obtain ⟨x, hx⟩ := S.property.2
      have hx' : x ∈ torusFirstTreesSourceOccurrenceSupport E ∪ S.val :=
        Finset.mem_union_right _ hx
      have hExp : 1 ≤ Real.exp (a * anchoredTreeLength
          (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)) :=
        Real.one_le_exp (mul_nonneg ha (anchoredTreeLength_nonneg_of_mem_marked hx'))
      simp only [K', h, if_true, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hc]
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_one, mul_comm (c^2) ‖K S.val‖] using
        (mul_le_mul_of_nonneg_left hExp
          (mul_nonneg (norm_nonneg (K S.val)) (sq_nonneg c)))
    · simp [K', h]
  let V' := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K' p)
  obtain ⟨hSummable, hBound⟩ :=
    sourceRGRawBilinear_absoluteMass_le_of_initialSupportMass K' p ω ω' hB hMass'
  let α : Fin 2 → Fin 4 := ![jetBlackLabel ω, jetWhiteLabel ω']
  have hScale (x : Fin 2 → ℤ × ℤ) : V' 2 A x = (c : ℂ)^2 * V 2 A x := by
    letI : DecidableEq FieldOccurrence := (inferInstance : LinearOrder FieldOccurrence).toDecidableEq
    have hJet : ∀ i, (A i).2 = JetMultiIndex.zero := by intro i; fin_cases i <;> rfl
    have hα : (fun i => (A i).1) = α := by funext i; fin_cases i <;> rfl
    let v := initialEndpoint_originalTuple α (fun i => -x i)
    have h0 : initialEndpoint_originalColor (jetBlackLabel ω) = 0 := by fin_cases ω <;> rfl
    have h1 : initialEndpoint_originalColor (jetWhiteLabel ω') = 1 := by fin_cases ω' <;> rfl
    have hv : Function.Injective v := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [v, α, initialEndpoint_originalTuple]
    have hCard : (Finset.univ.image v).card = 2 := by
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    have hCond : 2 ≤ 2 ∧ ∀ i, (A i).2 = JetMultiIndex.zero := ⟨le_rfl, hJet⟩
    simp only [V, V', coefficientRgZeroJetRaw, ite_eq_left hCond, hα,
      coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport]
    change _ * K' (Finset.univ.image v) * _ = _
    simp only [K', hCard, if_true]
    ring
  have hNorm (x : Fin 2 → ℤ × ℤ) : ‖V' 2 A x‖ = c ^ 2 * ‖V 2 A x‖ := by
    rw [hScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  change Summable (fun x => ‖V' 2 A x‖) at hSummable
  change (∑' x, ‖V' 2 A x‖) ≤ B at hBound
  simp_rw [hNorm] at hSummable hBound
  rw [tsum_mul_left] at hBound
  exact ⟨(summable_mul_left_iff (pow_ne_zero 2 hc.ne')).mp hSummable,
    (le_div_iff₀ (pow_pos hc _)).mpr (by simpa only [mul_comm] using hBound)⟩

/-- The signed readout inherits the absolute bound of the rooted defect. -/
theorem sourceRGRawBilinearReadout_le_of_initialRootedDefectMass
    [LinearOrder FieldOccurrence] (E : TorusFirstTreesPlanarSourceEdge)
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) (ω ω' : Fin 2)
    {a c B : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hB : 0 ≤ B)
    (hMass : (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal (‖K S.val‖ * c ^ S.val.card *
        Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
        ENNReal.ofReal B) :
    let V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    ‖sourceRGRawBilinearReadout V ω ω'‖ ≤ B / c^2 := by
  obtain ⟨hs, hbound⟩ :=
    sourceRGRawBilinear_absoluteMass_le_of_initialRootedDefectMass E K p ω ω' ha hc hB hMass
  exact (norm_tsum_le_tsum_norm hs).trans hbound

end TiltedIsing.Impl.RG
