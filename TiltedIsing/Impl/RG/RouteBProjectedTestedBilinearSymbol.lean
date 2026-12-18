-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsLocalization
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOutgoingTests
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorFourier
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

/-! # Extracting the bilinear symbol from the full adapted tests -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Packet3 Lozenge

/-- Atomic spectra at the two test momenta recover the colour-resolved
bilinear Fourier symbol. The colour restriction retains the entire jet
multiplier at each leg. -/
theorem RouteBTestedEq.bilinearSymbol_eq {S : Set ℂ} {U V : Raw}
    (h : RouteBTestedEq Real.pi S 2 U V)
    (c : Fin 3) (a : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hS : ∀ l, (⟨(q l).1,(q l).2⟩ : ℂ) ∈ S)
    (hπ : ∀ l, ‖(⟨(q l).1,(q l).2⟩ : ℂ)‖ ≤ Real.pi) :
    sourceBilinearSymbol a (bilinear (0,c) U a) q =
      sourceBilinearSymbol a (bilinear (0,c) V a) q := by
  classical
  let φ : JetLowFamily Real.pi 2 := fun l b =>
    JetLowFunction.planeWave Real.pi b ⟨(q l).1,(q l).2⟩ (hπ l)
  let ψ : JetLowFamily Real.pi 2 := fun l b =>
    if b = a l then φ l b else JetLowFunction.zeroSpectral Real.pi b
  have hψ (l : Fin 2) (b : Fin 4) : ∀ᵐ z ∂(ψ l b).spectralMeasure, z ∈ S := by
    unfold ψ
    split_ifs
    · change ∀ᵐ z ∂Measure.dirac (⟨(q l).1,(q l).2⟩ : ℂ), z ∈ S
      simpa only [ae_dirac_eq, Filter.eventually_pure] using hS l
    · simp [JetLowFunction.zeroSpectral]
  have hValue (l : Fin 2) (α : JetLeg) (x : Pt) :
      ψ.jetValue l α x = (φ.restrictLabels (fun l b => b = a l)).jetValue l α x := by
    rw [JetLowFamily.restrictLabels_jetValue]
    unfold JetLowFamily.jetValue ψ
    split_ifs
    · rfl
    · rw [JetLowFunction.value_eq_integral_phase, (jetKernelOneStep_jet_spectrum _ _).1]
      exact integral_zero_measure _
  have hTest (W : Raw) :
      (∑ α : Fin 2 → JetLeg, ∑' x, W 2 α x * ∏ l, ψ.jetValue l (α l) (x l)) =
        sourceBilinearSymbol a (bilinear (0,c) W a) q := by
    have hz : anchor (0,c) = 0 := by
      ext <;> simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]
    simp only [sourceBilinearSymbol, bilinear, hz, add_zero]
    rw [← rawFixedColour_planeWave_test_eq_symbol W a q hπ]
    apply Finset.sum_congr rfl
    intro α _
    apply tsum_congr
    intro x
    simp only [hValue]
    rw [JetLowFamily.restrictLabels_product]
    by_cases ha : (fun l => (α l).1) = a
    · rw [ite_eq_left (congrFun ha), ite_eq_left ha]
    · rw [ite_eq_right (fun ha' => ha (funext ha')), ite_eq_right ha, mul_zero, zero_mul]
  exact (hTest U).symm.trans ((h ψ hψ).2.2.trans (hTest V))

end TiltedIsing.Impl.RG
