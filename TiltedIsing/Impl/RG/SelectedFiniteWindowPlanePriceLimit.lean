-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFibreVariationLimit
import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries

/-! # A common spatial price passes from moving periods to the plane -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The common torus price at the stronger spatial exponent passes to
the limiting word using just total variation convergence. Thus a trim
can use a spatial reserve for comparing its branches while retaining
the stronger price on the new plane words. -/
theorem finiteWindowPlaneSteiner_mass_le_of_periodVariation
    {α I : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated] [Fintype I] [Nonempty I]
    (T : α → Ioi (0 : ℝ)) (hT : Tendsto (fun t => (T t).val) l atTop)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ)
    (U : α → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hLim : Tendsto (fun t => (V - U t).variation univ) l (𝓝 0)) (e : ℝ≥0∞)
    (hBound : ∀ᶠ t in l,
      letI : Fact (0 < r*(T t).val) := ⟨mul_pos hr (T t).property⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (r*(T t).val) κ (r • x) ∂(U t).variation) ≤ e) :
    (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂V.variation) ≤ e := by
  classical
  obtain ⟨u,hu⟩ := Filter.exists_seq_tendsto l
  let E (R : ℕ) := univ.pi (fun _ : I => closedBall (0 : ℝ × ℝ) R)
  let F (R : ℕ) := (fun x : I → ℝ × ℝ => r • x) ⁻¹' E R
  have hE (R : ℕ) : MeasurableSet (E R) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => isClosed_closedBall.measurableSet
  have hScale : Measurable (fun x : I → ℝ × ℝ => r • x) := measurable_const_smul r
  have hMono : Monotone E := by
    intro R S h x hx
    exact mem_pi.mpr fun i hi =>
      closedBall_subset_closedBall (by exact_mod_cast h) (mem_pi.mp hx i hi)
  have hCover : ⋃ R, F R = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨R,hR⟩ := exists_nat_gt ‖r • x‖
    exact mem_iUnion.mpr ⟨R, mem_pi.mpr fun i _ =>
      mem_closedBall_zero_iff.mpr ((norm_le_pi_norm (r • x) i).trans hR.le)⟩
  let W (n : ℕ) (x : I → ℝ × ℝ) :=
    letI : Fact (0 < r*(T (u n)).val) := ⟨mul_pos hr (T (u n)).property⟩
    referenceUV_torusSteinerWeight (r*(T (u n)).val) κ (r • x)
  refine referencePlanar_lintegral_variation_le_of_tendsto (U ∘ u) V (hLim.comp hu)
    (fun x => referencePlanar_steinerWeight κ (r • x)) ((referencePlanar_steinerWeight_measurable κ).comp hScale)
    W F (fun R => hScale (hE R)) (fun _ _ h => preimage_mono (hMono h)) hCover
    (fun R => ?_) (fun R => ?_) e (hu.eventually hBound)
  · obtain ⟨K,hK,hW⟩ := referencePlanar_steinerWeight_bdd (I := I) κ R
    exact ⟨K,hK,fun x hx => hW (r • x) hx⟩
  · have hSide : Tendsto (fun n => r*(T (u n)).val) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hr).2 (hT.comp hu)
    filter_upwards [hSide.eventually_gt_atTop (8 * ((Fintype.card I : ℝ) + 1)^2 * R)]
      with n hn x hx
    letI : Fact (0 < r*(T (u n)).val) := ⟨mul_pos hr (T (u n)).property⟩
    apply ENNReal.ofReal_le_ofReal
    exact referencePlanar_steinerTupleWeight_le_torus _ κ hκ R hn (r • x) fun i =>
      mem_closedBall_zero_iff.mp (mem_pi.mp (show r • x ∈ E R from hx) i (mem_univ i))

/-- A priced successor fibre has a signed plane sum with the same
strong spatial price. Its torus sums converge in the weaker weight.
The per-row comparison uses the same signed members of this fibre,
so a restored atom can be included with its original label. -/
theorem finiteWindowPlaneFibre_of_pricedRows
    {α I S : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated]
    [Countable I] [Fintype S] [Nonempty S]
    (T : α → Ioi (0 : ℝ)) (hT : Tendsto (fun t => (T t).val) l atTop)
    (r κ κ' : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hκ' : κ ≤ κ')
    (U : α → I → VectorMeasure (S → ℝ × ℝ) ℂ)
    (V : I → VectorMeasure (S → ℝ × ℝ) ℂ) (v : α → VectorMeasure (S → ℝ × ℝ) ℂ)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let W (a : ℝ) (t : α) (x : S → ℝ × ℝ) :=
      letI : Fact (0 < r*(T t).val) := ⟨mul_pos hr (T t).property⟩
      referenceUV_torusSteinerWeight (r*(T t).val) a (r • x)
    (∀ᶠ t in l, ∀ i, (∫⁻ x, W κ' t x ∂(U t i).variation) ≤ e i) →
    (∀ i, Tendsto (fun t => ∫⁻ x, W κ t x ∂(U t i - V i).variation) l (𝓝 0)) →
    (∀ᶠ t in l, ∀ E, MeasurableSet E → HasSum (fun i => U t i E) (v t E)) →
    ∃ z : VectorMeasure (S → ℝ × ℝ) ℂ,
      (∀ E, MeasurableSet E → HasSum (fun i => V i E) (z E)) ∧
      (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂z.variation) ≤ ∑' i, e i ∧
      Tendsto (fun t => ∫⁻ x, W κ t x ∂(v t - z).variation) l (𝓝 0) := by
  intro W hMass hLim hSigned
  have hOne (t : α) (x : S → ℝ × ℝ) : 1 ≤ W κ t x := by
    letI : Fact (0 < r*(T t).val) := ⟨mul_pos hr (T t).property⟩
    exact referenceUV_torusSteinerWeight_one_le (r*(T t).val) κ hκ (r • x)
  have hPlane (i : I) : (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation) ≤ e i := by
    have ht : Tendsto (fun t => (V i - U t i).variation univ) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLim i) (fun _ => bot_le) ?_
      intro t
      change (V i - U t i).variation univ ≤ ∫⁻ x, W κ t x ∂(U t i - V i).variation
      rw [← VectorMeasure.variation_neg (V i - U t i), neg_sub, ← lintegral_one]
      exact lintegral_mono (hOne t)
    exact finiteWindowPlaneSteiner_mass_le_of_periodVariation T hT r κ' hr (hκ.trans hκ')
      (fun t => U t i) (V i) ht (e i) (hMass.mono fun t h => h i)
  have hPlaneOne (x : S → ℝ × ℝ) : 1 ≤ referencePlanar_steinerWeight κ' (r • x) := by
    letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    exact (referenceUV_torusSteinerWeight_one_le 1 κ' (hκ.trans hκ') (r • x)).trans
      (referencePlanar_torusSteinerWeight_le_planar 1 κ' (hκ.trans hκ') (r • x))
  obtain ⟨z,hz,hzSigned⟩ := exists_receivingWord_of_weightedHistoryMass V
    (fun x => referencePlanar_steinerWeight κ' (r • x)) hPlaneOne _ he.ne (ENNReal.tsum_le_tsum hPlane)
  refine ⟨z,hzSigned,hz,weightedVariation_tendsto_of_signedRowLimits U (fun _ => V)
    v (fun _ => z) (W κ) hOne e he (hSigned.mono fun _ h E hE => ⟨h E hE,hzSigned E hE⟩)
    ?_ hLim⟩
  filter_upwards [hMass] with t h i
  letI : Fact (0 < r*(T t).val) := ⟨mul_pos hr (T t).property⟩
  refine ⟨(lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (r*(T t).val)
    hκ' (r • x)).trans (h i), ?_⟩
  refine (lintegral_mono fun x => (referencePlanar_torusSteinerWeight_le_planar
    (r*(T t).val) κ hκ (r • x)).trans ?_).trans (hPlane i)
  exact referencePlanar_steinerWeight_mono_parameter κ' κ hκ' _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
