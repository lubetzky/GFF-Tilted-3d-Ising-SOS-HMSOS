-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTest
public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Signed pairing of the restored placement with native pinned coefficients -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centralIntegral_dilate {k : ℕ} (s L : ℝ) (hs : 0 < s)
    (F : (Fin k → ℝ × ℝ) → ℂ) :
    (∫ y in {y | ‖y‖ ≤ s*L/2}, F (s⁻¹ • y)) =
      (s : ℂ)^(2*k) * ∫ y in {y | ‖y‖ ≤ L/2}, F y := by
  let Y := Fin k → ℝ × ℝ
  let C : Set Y := {y | ‖y‖ ≤ L/2}
  let E : Set Y := {y | ‖y‖ ≤ s*L/2}
  have hC : MeasurableSet C := measurableSet_le continuous_norm.measurable measurable_const
  have hE : MeasurableSet E := measurableSet_le continuous_norm.measurable measurable_const
  have hEq (y : Y) : E.indicator (fun z => F (s⁻¹ • z)) y =
      (C.indicator F) (s⁻¹ • y) := by
    have hm : s⁻¹ • y ∈ C ↔ y ∈ E := by
      simp only [C, E, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      rw [inv_mul_le_iff₀ hs, mul_div_assoc]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, indicator_of_mem (hm.mpr hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hm.mp h))]
  change (∫ y in E, F (s⁻¹ • y)) = (s : ℂ)^(2*k) * ∫ y in C, F y
  rw [← integral_indicator hE, ← integral_indicator hC]
  simp_rw [hEq]
  have hd : Module.finrank ℝ Y = 2*k := by
    simp [Y, Module.finrank_pi_fintype, Module.finrank_prod, Nat.mul_comm]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hs.le, hd, Complex.real_smul, Complex.ofReal_pow]

/-- The restored central integral, paired against the signed incoming
coefficient product, is the test of the native pinned coefficient.
The Haar Jacobian counts the selected lines in the tree, and the
signed covariance factor counts all contracted pairs. The retained
wrap character is part of the native measure (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredProjectedRestoredHistory_pair_eq_test
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (L : ℝ) [hL : Fact (0 < L)] [Fact (0 < packet7InitialRadius D / 2 * L)]
    {V X : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace X] {q n d t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (b w : X × (Fin S.toList.length → ℝ × ℝ) → Fin q → ℤˣ × (ℝ × ℝ))
    (anchor : Fin t ⊕ Fin 0) (out : X × (Fin S.toList.length → ℝ × ℝ) → (Fin t ⊕ Fin 0) → ℝ × ℝ)
    (hout : Measurable out) (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (M : ℝ) (hM : ∀ y, ‖F y‖ ≤ M) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let Y := Fin S.toList.length → ℝ × ℝ
    let C := {y : Y | ‖y‖ ≤ L/2}
    let keep (p : X × Y) := referenceUV_wrapReanchor L anchor (out p)
    let G (p : X × Y) := referenceUV_liftSign (referenceUV_wrapImages L anchor (out p)) *
      referenceUV_markedDensity A id id e (nativeReceivingPlacementCovariance D g j L (b p) (w p)) u S H
    let G₀ (p : X × Y) := C.indicator (fun _ => G p) p.2
    Measurable G₀ → Integrable G₀ (μ.variation.prod volume) →
    let K (p : X × Y) : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i k => ∑ l,
      packet7C3RetainedPositionProbe c L T a (decide ((b p i).1 = 1),true) (s • (b p i).2) (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L T a (decide ((w p k).1 = 1),false) (s • (w p k).2) (phiIdx l true)
    let J (p : X × Y) :=
      let z := fun i => s • out p i
      (referenceUV_liftSign (referenceUV_wrapImages T anchor z) *
        F (referenceUV_wrapReanchor T anchor z)) *
        referenceUV_markedDensity A id id e (K p) u S H
    let ν := pinnedHistoryPushforward μ volume G₀ keep
    (∫ᵛ x, (∫ y : Y in {y | ‖y‖ ≤ T/2}, J (x,s⁻¹ • y))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ((s : ℂ)^(2*S.toList.length) * (-(P.sqrtDisc : ℂ) / (s : ℂ))^q) *
        ∫ᵛ y, F (fun i => s • y i) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  intro P c s T a Y C keep G G₀ hG hGi K J ν
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  let F' (y : (Fin t ⊕ Fin 0) → ℝ × ℝ) := F (fun i => s • y i)
  have hF' : Measurable F' := hF.comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul s)
  have hkeep : Measurable keep := (referenceUV_wrapReanchor_measurable L anchor).comp hout
  rw [(pinnedHistoryPushforward_spec μ volume G₀ hG hGi keep hkeep).2.2 F' hF' M (fun _ => hM _)]
  let k : ℂ := (-(P.sqrtDisc : ℂ) / (s : ℂ))^q
  let v : ℂ := (s : ℂ)^(2*S.toList.length) * k
  have hC : MeasurableSet C := measurableSet_le continuous_norm.measurable measurable_const
  have hpoint (x : X) (y : Y) : J (x,y) = k * (F' (keep (x,y)) * G (x,y)) := by
    have h := nativeCenteredProjectedRestoredHistory_test_eq_scaledPlacement D g j L A e u S H
      (b (x,y)) (w (x,y)) anchor (out (x,y)) F
    have hJ : J (x,y) = k * (referenceUV_liftSign (referenceUV_wrapImages L anchor (out (x,y))) *
        F' (keep (x,y)) * referenceUV_markedDensity A id id e
          (nativeReceivingPlacementCovariance D g j L (b (x,y)) (w (x,y))) u S H) := h
    rw [hJ]
    dsimp only [G]
    ring
  have hinner (x : X) :
      (∫ y : Y in {y | ‖y‖ ≤ T/2}, J (x,s⁻¹ • y)) =
        v * ∫ y : Y, F' (keep (x,y)) * G₀ (x,y) := by
    rw [centralIntegral_dilate s L hs (fun y => J (x,y))]
    simp_rw [hpoint, integral_const_mul]
    rw [← integral_indicator hC]
    rw [← mul_assoc]
    apply congrArg (fun z => v * z)
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ C
      · simp [G₀, indicator_of_mem hy]
      · simp [G₀, indicator_of_notMem hy]
  simp_rw [hinner]
  have hprod : Integrable (fun p => F' (keep p) * G₀ p) (μ.variation.prod volume) :=
    hGi.bdd_mul (hF'.comp hkeep).aestronglyMeasurable (ae_of_all _ fun _ => hM _)
  exact referenceUV_pair_const_mul μ _ hprod.integral_prod_left v

end TiltedIsing.Impl.Reference.Packet7R1
