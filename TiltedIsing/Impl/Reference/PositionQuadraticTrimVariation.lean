-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticTrimAgreement
import all TiltedIsing.Impl.Reference.PositionTorusTrimDifference
import TiltedIsing.Impl.Reference.PositionPlaneQuadraticMass
import TiltedIsing.Impl.Reference.LabelledQuadraticBranches
import TiltedIsing.Impl.Reference.LabelledTrimDifference
import Mathlib.Tactic

/-! # Weighted period comparison for the two quadratic Taylor trims -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)
local notation "pin" => (Sum.inl 0 : Fin 2 ⊕ Fin 0)

private theorem quadraticMoment_wrap_integrable
    (T : ℝ) [Fact (0 < T)] (p : ℕ) (moment : ℝ × ℝ → ℝ)
    (hm : Measurable moment) (hMom : ∀ y, ‖moment y‖ ≤ ‖y‖^p)
    (U : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation] :
    Integrable (fun x => moment (nativeSquareQuadraticDisplacement T x))
      (referenceUV_wrappedCoefficientReanchor T pin U).variation := by
  let η := referenceUV_wrappedCoefficientReanchor T pin U
  let u := nativeSquareQuadraticDisplacement T
  letI : IsFiniteMeasure η.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T pin U)
  have hu : Measurable u := (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
    (referenceUV_wrapReanchor_measurable T pin)
  have hBound (x : Quad) : ‖moment (u x)‖ ≤ (T/2)^p := by
    refine (hMom _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ p)
    let q := referenceUV_toSquareTorus T (x (.inl 1) - x pin)
    change ‖referenceUV_squareCellLift T q‖ ≤ T/2
    have hT : 0 < T := Fact.out
    rw [referenceUV_squareCellLift_norm T hT, Prod.norm_def]
    exact max_le
      (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.1))
      (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.2))
  exact Integrable.of_bound (hm.comp hu).aestronglyMeasurable _ (Eventually.of_forall hBound)

private theorem quadraticMoment_plane_integrable
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (p : ℕ) (moment : ℝ × ℝ → ℝ)
    (hm : Measurable moment) (hMom : ∀ y, ‖moment y‖ ≤ ‖y‖^p)
    (U : VectorMeasure Quad ℂ)
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation) < ⊤) :
    Integrable (fun x : Quad => moment (x (.inl 1)))
      (U.map (referenceUV_reanchor pin)).variation := by
  let v := referenceUV_reanchor (G := ℝ × ℝ) pin
  let a : Quad → ℝ := fun x => moment (x (.inl 1))
  have ha : Measurable a := hm.comp (measurable_pi_apply _)
  have hv : Measurable v := referenceUV_reanchor_measurable pin
  refine ⟨ha.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
  rw [lintegral_map ha.enorm hv]
  let K := ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) /
    (κ/2)^(2*p+4) * Real.exp (2*κ)))
  have hPoint (x : Quad) : ‖a (v x)‖ₑ ≤ K * referencePlanar_steinerWeight κ (r • x) := by
    have hPay := nativePositionPlaneDisplacement_weight_le
      r κ hr hκ pin (Sum.inl 1) p x
    have hOne := referencePlanar_steinerWeight_one_le κ hκ.le ((r/2) • v x)
    calc
      _ ≤ ENNReal.ofReal (‖v x (.inl 1)‖^p) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hMom _)
      _ ≤ ENNReal.ofReal (‖v x (.inl 1)‖^p) *
          referencePlanar_steinerWeight κ ((r/2) • v x) := le_mul_of_one_le_right' hOne
      _ ≤ _ := hPay
  refine (lintegral_mono hPoint).trans_lt ?_
  have hW : Measurable (fun x : Quad => referencePlanar_steinerWeight κ (r • x)) :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul r)
  rw [lintegral_const_mul K hW]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU

private theorem quadraticRow_weight_le
    (T r κ : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (k p : ℕ) (moment : ℝ × ℝ → ℝ)
    (hm : Measurable moment) (hMom : ∀ y, ‖moment y‖ ≤ ‖y‖^p)
    (U : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation] :
    let A := nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor T pin)
      (nativeSquareQuadraticDisplacement T) k moment
    let s := r/2
    let E := ENNReal.ofReal ((Real.sqrt s)^2 * s^p / s^2)
    let F := ENNReal.ofReal ((Real.sqrt s)^2 / s^2)
    let K := ENNReal.ofReal ((1/2 : ℝ)^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p)))
    (∫⁻ x, referenceUV_torusSteinerWeight (s*T) κ (s • x) ∂(A U).variation) ≤
      (E⁻¹ * K * F) * ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation := by
  intro A s E F K
  let dirs : Fin 2 → List (Fin 2) := fun _ => []
  let out : Fin 2 → List (Fin 2) := ![[], List.replicate p 0]
  have hD : ordinaryJetOrder dirs = 0 := by simp [ordinaryJetOrder, dirs]
  have hO : ordinaryJetOrder out = p := by simp [ordinaryJetOrder, out, Fin.sum_univ_two]
  have hu : Measurable (nativeSquareQuadraticDisplacement T) :=
    (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
      (referenceUV_wrapReanchor_measurable T pin)
  have h := nativeQuadraticWrappedBranch_mass_le T κ 1 r hr hκ U k p
    (moment ∘ nativeSquareQuadraticDisplacement T) (hm.comp hu) dirs out
    (by rw [hD, hO, zero_add]) (fun x => hMom (nativeSquareQuadraticDisplacement T x))
  rw [ordinaryJetMass, ordinaryJetMass, hD, hO] at h
  simp only [one_pow, one_mul, pow_zero, mul_one] at h
  change E * (∫⁻ x, referenceUV_torusSteinerWeight (s*T) κ (s • x) ∂(A U).variation) ≤
    K * (F * ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) at h
  have hE : E ≠ 0 := (ENNReal.ofReal_pos.mpr (by dsimp [E, s]; positivity)).ne'
  have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have h' := mul_le_mul' (show E⁻¹ ≤ E⁻¹ from le_rfl) h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hE hEt, one_mul] using h'

private theorem quadraticRow_plane_sub
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (k p : ℕ) (moment : ℝ × ℝ → ℝ)
    (hm : Measurable moment) (hMom : ∀ y, ‖moment y‖ ≤ ‖y‖^p)
    (U V : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂V.variation) < ⊤) :
    nativePositionQuadraticTaylorRowP k moment (U-V) =
      nativePositionQuadraticTaylorRowP k moment U - nativePositionQuadraticTaylorRowP k moment V := by
  let a : Quad → ℝ × ℝ := fun x => x (.inl 1)
  let v := referenceUV_reanchor (G := ℝ × ℝ) pin
  letI : IsFiniteMeasure (U.map v).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  letI : IsFiniteMeasure (V.map v).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  change VectorMeasure.mapGm nativeQuadraticJetPin
    (referencePlanar_p115_taylorJetMeasure k (VectorMeasure.mapGm (referenceUV_reanchor pin) (U-V))
      a (moment ∘ a)) = _
  rw [map_sub]
  change (VectorMeasure.mapGm nativeQuadraticJetPin)
    (referencePlanar_p115_taylorJetMeasure k (U.map v - V.map v) a (moment ∘ a)) = _
  rw [nativeLabelledTaylorJetMeasure_sub k _ _ a (measurable_pi_apply _)
    (moment ∘ a) (hm.comp (measurable_pi_apply _))
    (quadraticMoment_plane_integrable r κ hr hκ p moment hm hMom U hU)
    (quadraticMoment_plane_integrable r κ hr hκ p moment hm hMom V hV), map_sub]
  rfl

/-- The quadratic Taylor kernel in the wrapped chart tends to the plane
kernel in outgoing spatial variation. This covers one or two
displacement factors and allows converging signed inputs. -/
theorem nativePositionQuadraticTrim_weightedVariation_tendsto_of_input
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : ι → Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (k p : ℕ) (moment : ℝ × ℝ → ℝ)
    (hm : Measurable moment) (hMom : ∀ y, ‖moment y‖ ≤ ‖y‖^p)
    (U : ι → VectorMeasure Quad ℂ) (V : VectorMeasure Quad ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [IsFiniteMeasure V.variation]
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂V.variation) < ⊤)
    (hLim : Tendsto (fun i =>
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (r*(T i).val) κ (r • x)
        ∂(U i - V).variation) l (𝓝 0)) :
    Tendsto (fun i =>
      have : Fact (0 < (T i).val) := ⟨(T i).property⟩
      have : Fact (0 < (r/2)*(T i).val) := ⟨mul_pos (half_pos hr) (T i).property⟩
      let A := nativePositionQuadraticTaylorRow
        (referenceUV_wrappedCoefficientReanchor (T i).val pin)
        (nativeSquareQuadraticDisplacement (T i).val) k moment (U i)
      ∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*(T i).val) κ ((r/2) • x)
        ∂(A - nativePositionQuadraticTaylorRowP k moment V).variation) l (𝓝 0) := by
  classical
  let s := r/2
  let E := ENNReal.ofReal ((Real.sqrt s)^2 * s^p / s^2)
  let F := ENNReal.ofReal ((Real.sqrt s)^2 / s^2)
  let K := ENNReal.ofReal ((1/2 : ℝ)^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p)))
  let C := E⁻¹ * K * F
  let D := ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) /
    (κ/2)^(2*p+4) * Real.exp (2*κ)))
  have hE : E ≠ 0 := (ENNReal.ofReal_pos.mpr (by dsimp [E, s]; positivity)).ne'
  have hC : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hE) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  let S (i : ι) := {x : Quad | ∀ j, ‖x j - x pin‖ ≤ (T i).val / 4}
  let W (x : Quad) := referencePlanar_steinerWeight κ (r • x)
  have hS (i : ι) : MeasurableSet (S i) := by
    rw [show S i = ⋂ j : Fin 2 ⊕ Fin 0, {x : Quad | ‖x j - x pin‖ ≤ (T i).val/4} by
      ext x
      simp [S]]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (((measurable_pi_apply j : Measurable (fun x : Quad => x j)).sub
        (measurable_pi_apply pin)).norm) measurable_const
  have hTail : Tendsto (fun i => ∫⁻ x in (S i)ᶜ, W x ∂V.variation) l (𝓝 0) := by
    have hPoint (x : Quad) : ∀ᶠ i in l, x ∈ S i := by
      filter_upwards [hT.eventually (eventually_ge_atTop (4 * ∑ j, ‖x j - x pin‖))] with i hi
      intro j
      have hj : ‖x j - x pin‖ ≤ ∑ a, ‖x a - x pin‖ :=
        Finset.single_le_sum (fun a (_ : a ∈ Finset.univ) => norm_nonneg (x a - x pin))
          (Finset.mem_univ j)
      linarith
    have hW : Measurable W :=
      (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul r)
    simp_rw [← lintegral_indicator (hS _).compl]
    rw [← lintegral_zero (μ := V.variation)]
    exact tendsto_lintegral_filter_of_dominated_convergence W
      (Eventually.of_forall fun i => hW.indicator (hS i).compl)
      (Eventually.of_forall fun i => ae_of_all _ fun x => indicator_le_self' (fun _ _ => zero_le) x)
      hV.ne (ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((hPoint x).mono fun i hi => (indicator_of_notMem (notMem_compl_iff.mpr hi) W).symm))
  have hUpper := (ENNReal.Tendsto.const_mul (a := C) hLim (Or.inr hC)).add
    (ENNReal.Tendsto.const_mul (a := C+D) hTail
      (Or.inr (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.ofReal_ne_top⟩)))
  simp only [mul_zero, add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le) ?_
  intro i
  let t := (T i).val
  letI : Fact (0 < t) := ⟨(T i).property⟩
  letI : Fact (0 < r*t) := ⟨mul_pos hr (T i).property⟩
  letI : Fact (0 < s*t) := ⟨mul_pos (half_pos hr) (T i).property⟩
  let A := nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor t pin)
    (nativeSquareQuadraticDisplacement t) k moment
  let B := nativePositionQuadraticTaylorRowP k moment
  let Win (x : Quad) := referenceUV_torusSteinerWeight (r*t) κ (r • x)
  let Wout (x : Quad) := referenceUV_torusSteinerWeight (s*t) κ (s • x)
  let Y := V.restrict (S i)
  let Z := V.restrict (S i)ᶜ
  haveI : IsFiniteMeasure Y.variation := by
    dsimp only [Y]
    rw [VectorMeasure.variation_restrict (hS i)]
    infer_instance
  haveI : IsFiniteMeasure Z.variation := by
    dsimp only [Z]
    rw [VectorMeasure.variation_restrict (hS i).compl]
    infer_instance
  haveI : IsFiniteMeasure ((U i)-V).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hY : (∫⁻ x, W x ∂Y.variation) < ⊤ := by
    rw [show Y = V.restrict (S i) from rfl, VectorMeasure.variation_restrict (hS i)]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hV
  have hEq : A Y = B Y :=
    nativePositionQuadraticTrim_restrict_eq_plane t k moment hm V (S i) (hS i)
      (fun _ hx => hx) (quadraticMoment_wrap_integrable t p moment hm hMom Y)
  have hZ : V-Y = Z := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (VectorMeasure.restrict_add_restrict_compl (v := V) (hS i)).symm
  have hSub (M N : VectorMeasure Quad ℂ) [IsFiniteMeasure M.variation]
      [IsFiniteMeasure N.variation] : A (M-N) = A M - A N :=
    positionQuadraticTorusTaylor_sub t k moment hm ((t/2)^p)
      (fun y hy => (hMom y).trans (pow_le_pow_left₀ (norm_nonneg _) hy p)) M N
  have hAZ : A V - A Y = A Z := by rw [← hSub, hZ]
  have hBZ : B V - B Y = B Z := by
    rw [← quadraticRow_plane_sub r κ hr hκ k p moment hm hMom V Y hV hY, hZ]
  have hSplit : A (U i) - B V = A (U i - V) + (A Z - B Z) := by
    rw [hSub, ← hAZ, ← hBZ, hEq]
    abel
  have hA (M : VectorMeasure Quad ℂ) [IsFiniteMeasure M.variation] :
      (∫⁻ x, Wout x ∂(A M).variation) ≤ C * ∫⁻ x, Win x ∂M.variation :=
    quadraticRow_weight_le t r κ hr hκ k p moment hm hMom M
  have hAZBound : (∫⁻ x, Wout x ∂(A Z).variation) ≤ C * ∫⁻ x in (S i)ᶜ, W x ∂V.variation := by
    refine (hA Z).trans (mul_le_mul' le_rfl ?_)
    rw [show Z = V.restrict (S i)ᶜ from rfl, VectorMeasure.variation_restrict (hS i).compl]
    exact lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar
      (r*t) κ hκ.le (r • x)
  have hBZBound : (∫⁻ x, Wout x ∂(B Z).variation) ≤ D * ∫⁻ x in (S i)ᶜ, W x ∂V.variation := by
    refine (lintegral_mono (fun x =>
      referencePlanar_torusSteinerWeight_le_planar (s*t) κ hκ.le (s • x))).trans ?_
    have h := nativePositionQuadraticTaylorRowP_weight_le r κ hr hκ k p moment hm hMom Z
    rw [show Z = V.restrict (S i)ᶜ from rfl, VectorMeasure.variation_restrict (hS i).compl] at h
    exact h
  change (∫⁻ x, Wout x ∂(A (U i) - B V).variation) ≤
    C * (∫⁻ x, Win x ∂(U i - V).variation) + (C+D) * ∫⁻ x in (S i)ᶜ, W x ∂V.variation
  rw [hSplit, add_mul]
  refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
  rw [lintegral_add_measure]
  refine add_le_add (hA (U i - V)) ((lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_)
  rw [lintegral_add_measure]
  exact add_le_add hAZBound hBZBound

end TiltedIsing.Impl.Reference.Packet7R1
