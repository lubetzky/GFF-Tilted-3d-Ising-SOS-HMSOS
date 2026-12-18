-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFibreVariationLimit

/-! # Signed regrouping at a fixed plane weight -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At a fixed receiving word the engineering factor is constant along
the fibre. A summable engineering envelope therefore gives convergence
of the signed sum in the unscaled weighted variation. -/
theorem fixedPlaneFibreVariation_tendsto
    {α I : Type*} {l : Filter α} [l.IsCountablyGenerated] {m : ℕ}
    (q : SectorWord m) (hq : 0 < q.1)
    (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (A : α → I → VM q.1 m) (B : I → VM q.1 m) (v : α → VM q.1 m) (z : VM q.1 m)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let W (x : Pos q.1 m) := referencePlanar_steinerWeight κ (R • x)
    let mass := nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ q.2.1)
    (∀ᶠ t in l, ∀ F, MeasurableSet F → HasSum (fun i => A t i F) (v t F)) →
    (∀ F, MeasurableSet F → HasSum (fun i => B i F) (z F)) →
    (∀ᶠ t in l, ∀ i, mass (A t i) ≤ e i) →
    (∀ i, mass (B i) ≤ e i) →
    (∀ i, Tendsto (fun t => ∫⁻ x, W x ∂(A t i - B i).variation) l (𝓝 0)) →
    Tendsto (fun t => ∫⁻ x, W x ∂(v t - z).variation) l (𝓝 0) := by
  intro W mass hA hB hPrice hLimitPrice hLim
  letI : Nonempty (Slots q.1 m) := ⟨.inl ⟨0,hq⟩⟩
  let c := ENNReal.ofReal (ρ^q.1 * (Real.sqrt R)^q.1 *
    R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) + m) / R^2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let ef (i : I) := c⁻¹ * e i
  have hEf : (∑' i, ef i) < ⊤ := by
    rw [show (∑' i, ef i) = c⁻¹ * ∑' i, e i from ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc)) he
  have hRaw (i : I) (Y : VM q.1 m) (hY : mass Y ≤ e i) :
      (∫⁻ x, W x ∂Y.variation) ≤ ef i := by
    have h := mul_le_mul' (le_refl c⁻¹) hY
    change c⁻¹ * (c * (∫⁻ x, W x ∂Y.variation)) ≤ ef i at h
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul] at h
  exact weightedVariation_tendsto_of_signedRowLimits A (fun _ => B) v (fun _ => z)
    (fun _ => W) (fun _ x => referencePlanar_steinerWeight_one_le κ hκ (R • x)) ef hEf
    (hA.mono fun _ ht F hF => ⟨ht F hF,hB F hF⟩)
    (hPrice.mono fun t ht i => ⟨hRaw i _ (ht i),hRaw i _ (hLimitPrice i)⟩) hLim

/-- The same word price holds on the limiting measure in the fixed
plane weight used by the cutoff comparison. -/
theorem weightedVariationMass_le_of_fixedWordLimit
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι} [l.NeBot]
    (W : X → ℝ≥0∞) (U : ι → VectorMeasure X ℂ) (V : VectorMeasure X ℂ)
    (M : ℝ≥0∞)
    (hU : ∀ᶠ t in l, (∫⁻ x, W x ∂(U t).variation) ≤ M)
    (hLim : Tendsto (fun t => ∫⁻ x, W x ∂(U t - V).variation) l (𝓝 0)) :
    (∫⁻ x, W x ∂V.variation) ≤ M := by
  let d (t : ι) := ∫⁻ x, W x ∂(U t - V).variation
  let m (t : ι) := ∫⁻ x, W x ∂(U t).variation
  let c := ∫⁻ x, W x ∂V.variation
  have hSum : Tendsto (fun t => M + d t) l (𝓝 (M + 0)) :=
    (tendsto_const_nhds (x := M)).add hLim
  rw [add_zero] at hSum
  have hBound : ∀ᶠ t in l, c ≤ M + d t := by
    filter_upwards [hU] with t ht
    have hSplit : V.variation ≤ (U t).variation + (U t - V).variation := by
      have hAdd := VectorMeasure.variation_add_le (μ := U t) (ν := V - U t)
      rw [add_sub_cancel, ← VectorMeasure.variation_neg (V - U t), neg_sub] at hAdd
      exact hAdd
    have hTri : c ≤ m t + d t := by
      unfold c m d
      exact (lintegral_mono' hSplit le_rfl).trans_eq (lintegral_add_measure _ _ _)
    exact hTri.trans (add_le_add ht le_rfl)
  exact ge_of_tendsto hSum hBound

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
