-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
public import TiltedIsing.Impl.RG.DensityBilinearTrimTests

/-! # Reading the smeared degree-two field against spectral tests -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Packet3

/-- The bilinear symbols of absolutely summable raw input slots determine
all degree-two tests supported in the given momentum region. -/
theorem RouteBTestedEq.of_bilinearSymbol_eq
    {R : ℝ} {S : Set ℂ} {U V : Raw}
    (hU : ∀ a : Fin 2 → JetLeg, Summable (fun x => ‖U 2 a x‖))
    (hV : ∀ a : Fin 2 → JetLeg, Summable (fun x => ‖V 2 a x‖))
    (hEq : ∀ (b : Fin 2 → Fin 4) (q : Fin 2 → ℂ), (∀ i, q i ∈ S) →
      sourceBilinearSymbol b (fun m => U 2 (fun i => (b i,m i))) (fun i => ((q i).re,(q i).im)) =
        sourceBilinearSymbol b (fun m => V 2 (fun i => (b i,m i))) (fun i => ((q i).re,(q i).im))) :
    RouteBTestedEq R S 2 U V := by
  intro φ hφ
  have hSum (W : Raw) (hW : ∀ a : Fin 2 → JetLeg, Summable (fun x => ‖W 2 a x‖))
      (a : Fin 2 → JetLeg) :
      Summable (fun x => W 2 a x * ∏ i, φ.jetValue i (a i) (x i)) := by
    let M := ∏ i, ∫ q, ‖((φ i (a i).1).jet (a i).2).density q‖
      ∂((φ i (a i).1).jet (a i).2).spectralMeasure
    have hBound (x : Fin 2 → ℤ × ℤ) : ‖∏ i, φ.jetValue i (a i) (x i)‖ ≤ M := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => ((φ i (a i).1).jet (a i).2).norm_value_le _)
    apply Summable.of_norm
    refine ((hW a).mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound x) (norm_nonneg _)
  refine ⟨hSum U hU, hSum V hV, ?_⟩
  let E := (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => Fin 4) (fun _ => JetMultiIndex)).symm
  let F (W : Raw) (a : Fin 2 → JetLeg) :=
    ∑' x : Fin 2 → ℤ × ℤ, W 2 a x * ∏ i, φ.jetValue i (a i) (x i)
  change (∑ a, F U a) = ∑ a, F V a
  rw [← E.sum_comp (F U), ← E.sum_comp (F V), Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  let μi (i : Fin 2) := (φ i (b i)).spectralMeasure
  let (i : Fin 2) : IsFiniteMeasure (μi i) := (φ i (b i)).finite
  have hSupp : ∀ᵐ q ∂Measure.pi μi, ∀ i, q i ∈ S := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval μi i).ae (hφ i (b i))
  change (∑ m : Fin 2 → JetMultiIndex, F U (fun i => (b i,m i))) =
    ∑ m : Fin 2 → JetMultiIndex, F V (fun i => (b i,m i))
  unfold F
  rw [(sourceBilinear_test_eq_integral_symbol φ b _ (fun m => hU (fun i => (b i,m i)))).2,
    (sourceBilinear_test_eq_integral_symbol φ b _ (fun m => hV (fun i => (b i,m i)))).2]
  apply integral_congr_ae
  filter_upwards [hSupp] with q hq
  rw [hEq b q hq]

end TiltedIsing.Impl.RG
