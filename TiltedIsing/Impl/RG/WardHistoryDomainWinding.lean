-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSignedWrapVariation
import all TiltedIsing.Impl.Reference.ContinuumPinnedPair
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

private theorem wardPinnedHistory_add_restrict_compl
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (mY : Measure Y) [SigmaFinite mY]
    {S : Set Y} (hS : MeasurableSet S) (E : X × Y → ℂ)
    (hEi : Integrable E (μ.variation.prod mY)) (k : X × Y → Z) :
    pinnedHistoryPushforward μ (mY.restrict S) E k +
      pinnedHistoryPushforward μ (mY.restrict Sᶜ) E k =
        pinnedHistoryPushforward μ mY E k := by
  classical
  have hEiR (s : Set Y) : Integrable E (μ.variation.prod (mY.restrict s)) :=
    hEi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [pinnedHistoryPushforward_restrict_eq_indicator μ mY hS E (hEiR S) k,
    pinnedHistoryPushforward_restrict_eq_indicator μ mY hS.compl E (hEiR Sᶜ) k]
  let Q := (Set.univ : Set X) ×ˢ S
  let Q' := (Set.univ : Set X) ×ˢ Sᶜ
  let a (p : X × Y) := ComplexMeasure.rnDeriv μ μ.variation p.1
  let F (p : X × Y) := E p * a p
  have hFi : Integrable F (μ.variation.prod mY) :=
    hEi.mul_bdd ((measurable_complexRnDeriv μ).comp measurable_fst).aestronglyMeasurable
      (ae_norm_rnDeriv_prod_le_one μ mY)
  have hQ : MeasurableSet Q := MeasurableSet.univ.prod hS
  have hQ' : MeasurableSet Q' := MeasurableSet.univ.prod hS.compl
  have hInd (A : Set (X × Y)) :
      (fun p => A.indicator E p * a p) = A.indicator F := by
    funext p
    by_cases hp : p ∈ A <;> simp [hp, F]
  change ((μ.variation.prod mY).withDensityᵥ _).map k +
      ((μ.variation.prod mY).withDensityᵥ _).map k =
    ((μ.variation.prod mY).withDensityᵥ F).map k
  rw [hInd Q, hInd Q', ← VectorMeasure.map_add, ← withDensityᵥ_add (hFi.indicator hQ) (hFi.indicator hQ')]
  have he : Q.indicator F + Q'.indicator F = F := by
    funext p
    by_cases hp : p.2 ∈ S <;> simp [Q, Q', hp]
  rw [he]

/-- The torus history integrates only the central translation domain.
Split the same plane history at that domain, keep the signed
comparison there, and charge the omitted plane pushforward separately. -/
theorem wardPinnedHistory_signedWrap_variation_le_with_noncentral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f m : ℕ} (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (mY : Measure Y)
    [SigmaFinite mY] (T R κ κ' : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R)
    (hκ : 0 ≤ κ) (hReserve : κ ≤ κ') (pin : Fin f ⊕ Fin m)
    (x : X × Y → (Fin f ⊕ Fin m) → ℝ × ℝ) (hx : Measurable x)
    (D E : X × Y → ℂ) (hD : Measurable D) (hE : Measurable E)
    {S : Set Y} (hS : MeasurableSet S)
    (hDi : Integrable D (μ.variation.prod (mY.restrict S))) (hEi : Integrable E (μ.variation.prod mY)) :
    let tk p := referenceUV_wrapReanchor T pin (x p)
    let pk p := referenceUV_reanchor pin (x p)
    let sign p := referenceUV_liftSign (referenceUV_wrapImages T pin (x p))
    let W z := referenceUV_torusSteinerWeight (R*T) κ (R • z)
    let d := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4))))
    let M p := ‖E p‖ₑ * referencePlanar_steinerWeight κ' (R • x p)
    (∫⁻ z, W z ∂(pinnedHistoryPushforward μ (mY.restrict S) (fun p => sign p * D p) tk -
      pinnedHistoryPushforward μ mY E pk).variation) ≤
      (∫⁻ p, ‖D p-E p‖ₑ * W (tk p) ∂μ.variation.prod (mY.restrict S)) +
        4*d*(∫⁻ p, M p ∂μ.variation.prod (mY.restrict S)) +
      (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂(pinnedHistoryPushforward μ (mY.restrict Sᶜ) E pk).variation) := by
  intro tk pk sign W d M
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  let A := pinnedHistoryPushforward μ (mY.restrict S) (fun p => sign p * D p) tk
  let B := pinnedHistoryPushforward μ (mY.restrict S) E pk
  let C := pinnedHistoryPushforward μ (mY.restrict Sᶜ) E pk
  have hSplit : B + C = pinnedHistoryPushforward μ mY E pk :=
    wardPinnedHistory_add_restrict_compl μ mY hS E hEi pk
  have hEi' : Integrable E (μ.variation.prod (mY.restrict S)) :=
    hEi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hCentral := wardPinnedHistory_signedWrap_variation_le μ (mY.restrict S) T R κ κ'
    hR hκ hReserve pin x hx D E hD hE hDi hEi'
  change (∫⁻ z, W z ∂(A-pinnedHistoryPushforward μ mY E pk).variation) ≤ _
  rw [← hSplit, ← sub_sub]
  refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
  rw [lintegral_add_measure]
  exact add_le_add hCentral (lintegral_mono fun z => referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ (R • z))

end TiltedIsing.Impl.RG.Weak51.WardMerger
