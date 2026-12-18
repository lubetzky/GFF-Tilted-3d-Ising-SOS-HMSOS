-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryBand
public import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit
import all TiltedIsing.Impl.RG.RouteBReferenceFreeUVObstruction

/-! # Identifying the Route B ordinary seed with the selected native one -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open MeasureTheory Set Filter
open scoped ENNReal

/-- The Route B and selected ordinary measures use the same weighted
coefficients. The unmarked zeroth coefficient vanishes, so starting
the native sum at order one leaves the evaluated measure unchanged. -/
theorem routeB_referenceOrdinaryMeasure_eq_selected_of_orders
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (V : RouteBReferenceOrders)
    (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool)
    (hOrders : ∀ r, selectedOrdinaryUVOrders P i f hf α (r+1) = V f 0 hf Fin.elim0 α (r+1))
    (hZero : V f 0 hf Fin.elim0 α 0 = 0)
    (hfin : (∑' r, (((g : ℂ) / (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant)^r •
      V f 0 hf Fin.elim0 α r).variation univ) ≠ ⊤) :
    let D := packet7C3SelectedChart P i
    (packet7C3SeedPhysicalFactor D f : ℂ) • routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 α hfin =
      selectedOrdinaryUVEndpoint P i g f α := by
  classical
  intro D
  let u := (g : ℂ) / (packet7C3Parameters D).discriminant
  let μ r := u^r • V f 0 hf Fin.elim0 α r
  let ν r := u^(r+1) • selectedOrdinaryUVOrders P i f hf α (r+1)
  have hν (r : ℕ) : ν r = μ (r+1) := by
    change u^(r+1) • selectedOrdinaryUVOrders P i f hf α (r+1) =
      u^(r+1) • V f 0 hf Fin.elim0 α (r+1)
    rw [hOrders]
  have hTail : (∑' r, (ν r).variation univ) ≠ ⊤ := by
    simp_rw [hν]
    exact ne_top_of_le_ne_top hfin (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun r => (μ r).variation univ))
  have hSum : referenceUV_sumCoefficients μ hfin = referenceUV_sumCoefficients ν hTail := by
    ext E _
    change (∑' r, μ r E) = ∑' r, ν r E
    have hNorm : (∑' r, ‖μ r E‖ₑ) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun r =>
        (VectorMeasure.enorm_measure_le_variation (μ r) E).trans (measure_mono (subset_univ E)))
    have hE : Summable (fun r => μ r E) :=
      Summable.of_norm (by simpa using ENNReal.summable_toReal hNorm)
    rw [hE.tsum_eq_zero_add]
    simp only [μ, pow_zero, hZero, smul_zero, zero_apply, zero_add, hν]
  unfold selectedOrdinaryUVEndpoint
  simp only [hf, dite_true]
  rw [dite_eq_left hTail]
  exact congrArg ((packet7C3SeedPhysicalFactor D f : ℂ) • ·) hSum

/-- The common compact-width coefficient family identifies the ordinary
seed on the same selected chart, using the actual cutoff and volume
limits at each degree. -/
theorem routeB_referenceOrdinaryMeasure_eq_selected_of_compactLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    {K : Set ℝ} (hpos : K ⊆ Ioi 0) (V : K → RouteBReferenceOrders)
    (hV : ∀ f (hf : 2 ≤ f) α,
      let o : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
      ∃ (U : K → Ici (1 : ℝ) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (C δ : ℝ≥0∞), C ≠ ⊤ ∧ 0 < δ ∧
        (∀ (w : K) (L : Ici (1 : ℝ)) top M,
          let hL := zero_lt_one.trans_le L.property
          letI positiveL : Fact (0 < L.val) := ⟨hL⟩
          (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 α o)) ≤
              C * (3/4 : ℝ≥0∞)^M) ∧
        (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter (Ici (1 : ℝ))), ∀ w : K,
          VectorMeasure.etvDist (U w L r) (V w f 0 hf Fin.elim0 α r) ≤ η))
    (g : ℝ) (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) :
    let D := packet7C3SelectedChart P i
    ∀ hw : packet7InitialRadius D / 2 ∈ K,
      let w : K := ⟨_, hw⟩
      ∀ hfin : (∑' r, (((g : ℂ) / (packet7C3Parameters D).discriminant)^r •
          V w f 0 hf Fin.elim0 α r).variation univ) ≠ ⊤,
        (packet7C3SeedPhysicalFactor D f : ℂ) • routeBReferenceUVMeasure D g (V w)
          f 0 hf Fin.elim0 α hfin = selectedOrdinaryUVEndpoint P i g f α := by
  intro D hw w hfin
  have hOrd (r : ℕ) :
      selectedOrdinaryUVOrders P i f hf α r = V w f 0 hf Fin.elim0 α r :=
    selectedOrdinaryUVOrders_eq_of_geometricLimits P i hpos
      (fun f h a w => V w f 0 h Fin.elim0 a) hV w rfl f hf α r
  obtain ⟨U, C, δ, hC, hδ, hCut, hVol⟩ := hV f hf α
  have hZero : V w f 0 hf Fin.elim0 α 0 = 0 := by
    let o : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
    apply routeB_freeUVOrder_eq_zero_of_aboveDegree D (V w) f 0 hf Fin.elim0 α
      (by omega) ⟨1, by norm_num⟩
    intro E _
    exact routeB_nativeUVOrder_viaUV_of_compactLimits D Fin.elim0 α o
      (U w) (V w f 0 hf Fin.elim0 α) C δ hC hδ (hCut w)
      (fun n ε hε => (hVol n ε hε).mono fun _ h => h w) _ 0 E
  exact routeB_referenceOrdinaryMeasure_eq_selected_of_orders P i g (V w) f hf α
    (fun r => hOrd (r+1)) hZero hfin

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
