-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeStep
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import TiltedIsing.Impl.RG.DensityBilinearTrimTests
import TiltedIsing.Impl.RG.JetKernelQuarticRelativeRows
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingColumnPairing
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import all TiltedIsing.Impl.RG.DensityPhysicalUnitMemory
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredPairingFromFull

/-! # The sampled physical trim preserves centered receiving tests -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped ENNReal

private theorem centeredBilinear_test_eq_sub {r : ℝ}
    (φ : JetLowFamily r 2) (a : Fin 2 → Fin 4)
    (B : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (hB : ∀ m, Summable fun x => ‖B m x‖) :
    (∑ m : Fin 2 → JetMultiIndex, ∑' x, B m x *
      sourceRGRawOutgoingLowTest (k := 0) φ (fun l => (a l, m l)) x) =
      (∑ m : Fin 2 → JetMultiIndex, ∑' x, B m x * ∏ i, φ.jetValue i (a i, m i) (x i)) -
        (∑' x, B (fun _ => JetMultiIndex.zero) x) * ∏ i, φ.jetValue i (a i, JetMultiIndex.zero) 0 := by
  classical
  let m₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
  let P (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) := ∏ i, φ.jetValue i (a i, m i) (x i)
  have hsplit (m : Fin 2 → JetMultiIndex) :
      (∑' x, B m x * sourceRGRawOutgoingLowTest (k := 0) φ (fun l => (a l, m l)) x) =
        (∑' x, B m x * P m x) - if m = m₀ then (∑' x, B m x) * P m 0 else 0 := by
    have hz : jetWordOrder (fun l => (a l, m l)) = 0 ↔ m = m₀ :=
      jetDerivativeWord_order_eq_zero_iff m
    simp only [sourceRGRawOutgoingLowTest, zero_add, hz]
    change (∑' x, B m x * (P m x - if m = m₀ then P m 0 else 0)) = _
    by_cases hm : m = m₀
    · subst m
      simp only [ite_true, mul_sub]
      have hP : Summable (fun x => B m₀ x * P m₀ x) :=
        sourceRGRawLowTest_product_summable φ (fun l => (a l, m₀ l)) (B m₀) (hB m₀).of_norm
      rw [hP.tsum_sub ((hB m₀).of_norm.mul_right (P m₀ 0)), tsum_mul_right]
    · simp only [hm, ite_false, sub_zero]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single m₀]
  · simp [P, m₀]
  · intro m _ hm
    simp [hm]
  · simp

/-- On the actual receiving chart the physical singleton trim
preserves all centered low tests. The incoming bilinear mass supplies
the absolute receiving rows through the one-shell spatial gain. -/
theorem physicalSourceR_centeredPairing_of_bilinearMass (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
      ∀ (j : ℕ) (e : CoefficientRgEdge) (K : SourceRGRawKernel),
      SourceRGRawExteriorField K →
      (∀ k α, Summable (K (2 * k + 2) α)) →
      sourceBilinearMass κ (infraredScale D.shell j) (bilinear e K) < ⊤ →
      HmsosSampledSourceCenteredPairingAt D (j + 1)
        (fun n α x => (physicalKernelChart A false).sourceR (j + 1) e K n α
          (fun i => x i + anchor e))
        (fun n α x => K n α (fun i => x i + anchor e)) := by
  classical
  intro D
  letI : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨κ₀, hκ₀, hSpec⟩ := sourceBilinearF54Remainder_spec D
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκ₀' j e K hExt hRows hMass
  obtain ⟨C, _, hTrim⟩ := hSpec κ hκ hκ₀'
  let B := bilinear e K
  let R := sourceBilinearF54Remainder D (j + 1) B
  let U : SourceRGRawKernel := fun n α x => K n α (fun i => x i + anchor e)
  let V : SourceRGRawKernel := fun n α x => (physicalKernelChart A false).sourceR (j + 1) e K
    n α (fun i => x i + anchor e)
  have hAlt (a m x) (π : Equiv.Perm (Fin 2)) :
      B (a ∘ π) (m ∘ π) (x ∘ π) = (π.sign : ℂ) * B a m x :=
    hExt.1 2 (fun i => (a i, m i)) (fun i => x i + anchor e) π
  obtain ⟨hSymbol, hBound⟩ := hTrim j 1 le_rfl Loc.taylor B hAlt hMass
  have hTwo (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      V 2 (fun i => (a i, m i)) x = R a m x := by
    have hx : (fun i => x i + anchor e - anchor e) = x := by
      funext i
      exact add_sub_cancel_right _ _
    simp only [V, KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
      sourceRGRawSector, dite_true, hx]
    change B a m x + (R a m x - B a m x) = R a m x
    ring
  have hHigher (k : ℕ) (hk : k ≠ 0) (a : Fin (2*k+2) → JetLeg) (x : Fin (2*k+2) → Pt) :
      V (2*k+2) a x = U (2*k+2) a x := by
    simp [V, U, KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub,
      liftBilinear, sourceRGRawSector, hk]
  have hRMass : sourceBilinearMass κ (infraredScale D.shell (j + 1)) R < ⊤ :=
    hBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass)
  have hAbs (t : ℕ) (L : SourceBilinearKernel) (hL : sourceBilinearMass κ (infraredScale D.shell t) L < ⊤)
      (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) : Summable fun x => ‖L a m x‖ := by
    have hs : 0 < infraredScale D.shell t := div_pos D.shell.dStar.property (by positivity)
    rw [sourceBilinearMass_eq_sum] at hL
    exact sector_summable hs hκ.le (L a)
      ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt hL) m
  have hU (k : ℕ) (a : Fin (2*k+2) → JetLeg) : Summable (U (2*k+2) a) :=
    (hRows k a).comp_injective (add_left_injective (fun _ : Fin (2*k+2) => anchor e))
  have hV (k : ℕ) (a : Fin (2*k+2) → JetLeg) : Summable (V (2*k+2) a) := by
    by_cases hk : k = 0
    · subst k
      exact (hAbs (j+1) R hRMass (fun i => (a i).1) (fun i => (a i).2)).of_norm.congr
        (fun x => (hTwo _ _ x).symm)
    · exact (hU k a).congr (fun x => (hHigher k hk a x).symm)
  have hZero (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) : R a (fun _ => JetMultiIndex.zero) x = 0 :=
    (hTwo a _ x).symm.trans
      (sourceR_zeroDerivative (physicalKernelChart A false) (j+1) e K a _)
  have hPair (r : ℝ) (φ : JetLowFamily r 2)
      (hφ : ∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D (j+1))
      (a : Fin 2 → Fin 4) :
      (∑ m : Fin 2 → JetMultiIndex, ∑' x, R a m x *
        sourceRGRawOutgoingLowTest (k := 0) φ (fun l => (a l, m l)) x) =
      ∑ m : Fin 2 → JetMultiIndex, ∑' x, B a m x *
        sourceRGRawOutgoingLowTest (k := 0) φ (fun l => (a l, m l)) x := by
    rw [centeredBilinear_test_eq_sub φ a (R a) (hAbs (j+1) R hRMass a),
      centeredBilinear_test_eq_sub φ a (B a) (hAbs j B hMass a)]
    simp only [hZero, tsum_zero, zero_mul, sub_zero]
    apply sourceBilinear_test_eq_centered_of_sub_symbol φ a (fun i => hφ i (a i)) (B a) (R a)
      (hAbs j B hMass a) (hAbs (j+1) R hRMass a)
    intro q hq
    by_cases ha : (a 0).val % 2 ≠ (a 1).val % 2
    · have hq' (i : Fin 2) : momentumNorm ((q i).re, (q i).im) ≤ jetEnlargedSamplingRadius D (j+1) := by
        have h := jetAdaptedLowRegion_subset_enlargedBall D (j+1) (hq i)
        simpa only [Metric.mem_closedBall, dist_zero_right, momentumNorm, Complex.norm_def,
          Complex.normSq_apply, pow_two] using h
      rw [hSymbol a ha _ hq', Loc.remainder, sourceBilinearSymbol_project_eq Loc.taylor a ha]
    · have hB₀ (b : Fin 2 → Fin 4) (hb : (b 0).val % 2 = (b 1).val % 2) (m x) : B b m x = 0 := by
        apply hExt.2
        simp only [Fin.sum_univ_two, jetKernelOneStepColorCharge, hb] <;> split <;> norm_num
      have hR₀ (m x) : R a m x = 0 := by
        have hp (π : Equiv.Perm (Fin 2)) :
            ((a ∘ π) 0).val % 2 = ((a ∘ π) 1).val % 2 := by
          by_contra hne
          apply ha
          simpa [Function.comp_def] using sourceColor_permute hne π.symm
        have hZ (π : Equiv.Perm (Fin 2)) :
            B (a ∘ π) = 0 := funext fun m => funext fun x => hB₀ _ (hp π) m x
        unfold R sourceBilinearF54Remainder sourceBilinearAlternating jetKernelOneStepAlternating
        have hRaw (π : Equiv.Perm (Fin 2)) := hZ π
        simp only [Function.comp_def] at hRaw
        have hz (i : RemainderRow) :
            remainderCoefficient D.shell (j+1) (0 : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ) i = 0 := by
          cases i <;> simp [remainderCoefficient, carried, taylorCoefficient]
        simp [hRaw, sourceBilinearSpatialRemainder, hz]
      simp [sourceBilinearSymbol, hB₀ a (not_not.mp ha), hR₀]
  change HmsosSampledSourceCenteredPairingAt D (j+1) V U
  intro k r φ _ hφ ψ
  have hRow (L : SourceRGRawKernel) (hL : ∀ α, Summable (L (2*k+2) α)) α :
      Summable (fun x => L (2*k+2) α x * ψ α x) := by
    obtain ⟨c, hc, hbound⟩ := sourceRGRawOutgoingLowTest_bounded φ α
    apply Summable.of_norm
    refine ((hL α).norm.mul_right c).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)
  refine ⟨fun α => ⟨hRow V (hV k) α, hRow U (hU k) α⟩, ?_⟩
  by_cases hk : k = 0
  · subst k
    change (∑ α : Fin 2 → JetLeg, ∑' x, V 2 α x * sourceRGRawOutgoingLowTest (k := 0) φ α x) =
      ∑ α : Fin 2 → JetLeg, ∑' x, U 2 α x * sourceRGRawOutgoingLowTest (k := 0) φ α x
    simp_rw [← (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => Fin 4)
      (fun _ => JetMultiIndex)).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have he (m : Fin 2 → JetMultiIndex) :
        (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => Fin 4)
          (fun _ => JetMultiIndex)).symm (a, m) = fun l => (a l, m l) := rfl
    simpa only [he, hTwo, U, B, bilinear] using hPair r φ hφ a
  · simp only [hHigher k hk]

/-- Centered pairing is independent of the weight used to establish
the finite bilinear mass. Use the chart's sampler cap internally. -/
theorem physicalSourceR_centeredPairing_of_bilinearMass_atWeight (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∀ {κ : ℝ}, 0 < κ →
      ∀ (j : ℕ) (e : CoefficientRgEdge) (K : SourceRGRawKernel),
      SourceRGRawExteriorField K →
      (∀ k α, Summable (K (2 * k + 2) α)) →
      sourceBilinearMass κ (infraredScale D.shell j) (bilinear e K) < ⊤ →
      HmsosSampledSourceCenteredPairingAt D (j + 1)
        (fun n α x => (physicalKernelChart A false).sourceR (j + 1) e K n α
          (fun i => x i + anchor e))
        (fun n α x => K n α (fun i => x i + anchor e)) := by
  intro D κ hκ j e K hExt hRows hMass
  obtain ⟨cap, hCap, hTrim⟩ := physicalSourceR_centeredPairing_of_bilinearMass A
  let κ' := min κ cap
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hMass' : sourceBilinearMass κ' (infraredScale D.shell j) (bilinear e K) < ⊤ := by
    refine lt_of_le_of_lt ?_ hMass
    unfold sourceBilinearMass
    apply ENNReal.tsum_le_tsum
    intro z
    refine mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left κ cap) (Real.sqrt_nonneg _))
  exact hTrim (lt_min hκ hCap) (min_le_right κ cap) j e K hExt hRows hMass'

end TiltedIsing.Impl.RG.Packet3
