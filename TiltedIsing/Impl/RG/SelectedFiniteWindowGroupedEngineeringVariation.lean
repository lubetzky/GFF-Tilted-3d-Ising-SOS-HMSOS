-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFibreVariationLimit
public import TiltedIsing.Impl.RG.FiniteWindowLift
public import TiltedIsing.Impl.Reference.LabelledNorm

/-! # Plane limits of signed word fibres in engineering units -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The common engineering row price carries through the signed plane
limit. Comparison can use the smaller exponent while the plane word
inherits the stronger exponent for the next shell. -/
theorem finiteWindowPreparedPlaneFibre_of_engineeringPrices
    {α I : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated] [Countable I] {m : ℕ}
    (p : I → SectorWord m) (q : SectorWord m) (hq : 0 < q.1)
    (T : α → Ioi (0 : ℝ)) (hT : Tendsto (fun t => (T t).val) l atTop)
    (κ κ' ρ R : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ κ') (hρ : 0 < ρ) (hR : 0 < R)
    (A : α → ∀ i, VM (p i).1 m) (B : ∀ i, VM (p i).1 m)
    (v : α → VM q.1 m) (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let fibre := p ⁻¹' {q}
    let move (i : fibre) (U : VM (p i.val).1 m) : VM q.1 m :=
      cast (congrArg (fun y : SectorWord m => VM y.1 m) (show p i.val = q from i.property)) U
    let dirs := selectedPlaneDirections ∘ q.2.1
    let W (t : α) (x : Pos q.1 m) :=
      letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
      referenceUV_torusSteinerWeight (R*(T t).val) κ (R • x)
    let c := ENNReal.ofReal (ρ^q.1 * (Real.sqrt R)^q.1 * R^(ordinaryJetOrder dirs + m) / R^2)
    (∀ᶠ t in l, ∀ F, MeasurableSet F →
      HasSum (fun i : fibre => move i (A t i.val) F) (v t F)) →
    (∀ᶠ t in l, ∀ i : fibre,
      letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
      nativeJetMass (T t).val κ' ρ R R dirs (move i (A t i.val)) ≤ e i.val) →
    (∀ i : fibre, Tendsto (fun t => ∫⁻ x, W t x
      ∂(move i (A t i.val) - move i (B i.val)).variation) l (𝓝 0)) →
    ∃ z : VM q.1 m,
      (∀ F, MeasurableSet F → HasSum (fun i : fibre => move i (B i.val) F) (z F)) ∧
      c * (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂z.variation) ≤ ∑' i : fibre, e i.val ∧
      Tendsto (fun t => ∫⁻ x, W t x ∂(v t - z).variation) l (𝓝 0) := by
  intro fibre move dirs W c hSigned hPrice hLim
  letI : Nonempty (Slots q.1 m) := ⟨.inl ⟨0,hq⟩⟩
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hcTop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let e' (i : fibre) := c⁻¹ * e i.val
  have heF : (∑' i : fibre, e i.val) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective e).trans_lt he
  have he' : (∑' i, e' i) < ⊤ := by
    rw [show (∑' i, e' i) = c⁻¹ * ∑' i : fibre, e i.val from ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc)) heF
  have hMass : ∀ᶠ t in l, ∀ i : fibre,
      letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (R*(T t).val) κ' (R • x)
        ∂(move i (A t i.val)).variation) ≤ e' i := by
    filter_upwards [hPrice] with t ht i
    letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
    have h := mul_le_mul' (le_refl c⁻¹) (ht i)
    change c⁻¹ * (c * (∫⁻ x, referenceUV_torusSteinerWeight (R*(T t).val) κ' (R • x)
        ∂(move i (A t i.val)).variation)) ≤ e' i at h
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc hcTop, one_mul] at h
  obtain ⟨z,hz,hzPrice,hzLim⟩ := finiteWindowPlaneFibre_of_pricedRows T hT R κ κ' hR hκ hκ'
    (fun t i => move i (A t i.val)) (fun i => move i (B i.val)) v e' he' hMass hLim hSigned
  refine ⟨z,hz,(mul_le_mul' le_rfl hzPrice).trans_eq ?_,hzLim⟩
  change c * (∑' i : fibre, c⁻¹ * e i.val) = _
  rw [ENNReal.tsum_mul_left, ← mul_assoc, mul_comm c, ENNReal.inv_mul_cancel hc hcTop, one_mul]

/-- The whole outgoing word table has a signed plane realization with
the same prices, summed over the original row index. All wordwise
comparisons use this one plane table. -/
theorem finiteWindowPreparedPlaneWords_of_engineeringPrices
    {α I : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated] [Countable I] {m : ℕ}
    (p : I → SectorWord m) (hp : ∀ i, 0 < (p i).1)
    (T : α → Ioi (0 : ℝ)) (hT : Tendsto (fun t => (T t).val) l atTop)
    (κ κ' ρ R : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ κ') (hρ : 0 < ρ) (hR : 0 < R)
    (A : α → ∀ i, VM (p i).1 m) (B : ∀ i, VM (p i).1 m)
    (v : α → ∀ q : SectorWord m, VM q.1 m) (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let fibre (q : SectorWord m) := p ⁻¹' {q}
    let move (q : SectorWord m) (i : fibre q) (U : VM (p i.val).1 m) : VM q.1 m :=
      cast (congrArg (fun y : SectorWord m => VM y.1 m) (show p i.val = q from i.property)) U
    let dirs (q : SectorWord m) := selectedPlaneDirections ∘ q.2.1
    let W (q : SectorWord m) (t : α) (x : Pos q.1 m) :=
      letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
      referenceUV_torusSteinerWeight (R*(T t).val) κ (R • x)
    let c (q : SectorWord m) := ENNReal.ofReal
      (ρ^q.1 * (Real.sqrt R)^q.1 * R^(ordinaryJetOrder (dirs q) + m) / R^2)
    (∀ᶠ t in l, ∀ q F, MeasurableSet F →
      HasSum (fun i : fibre q => move q i (A t i.val) F) (v t q F)) →
    (∀ᶠ t in l, ∀ i,
      letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
      nativeJetMass (T t).val κ' ρ R R (dirs (p i)) (A t i) ≤ e i) →
    (∀ q (i : fibre q), Tendsto (fun t => ∫⁻ x, W q t x
      ∂(move q i (A t i.val) - move q i (B i.val)).variation) l (𝓝 0)) →
    ∃ z : ∀ q : SectorWord m, VM q.1 m,
      (∀ q F, MeasurableSet F → HasSum (fun i : fibre q => move q i (B i.val) F) (z q F)) ∧
      (∀ q, c q * (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(z q).variation) ≤
        ∑' i : fibre q, e i.val) ∧
      (∀ q, Tendsto (fun t => ∫⁻ x, W q t x ∂(v t q - z q).variation) l (𝓝 0)) ∧
      (∑' q, ∑' i : fibre q, e i.val) = ∑' i, e i := by
  classical
  intro fibre move dirs W c hSigned hPrice hLim
  have hTable (q : SectorWord m) : ∃ z : VM q.1 m,
      (∀ F, MeasurableSet F → HasSum (fun i : fibre q => move q i (B i.val) F) (z F)) ∧
      c q * (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂z.variation) ≤ ∑' i : fibre q, e i.val ∧
      Tendsto (fun t => ∫⁻ x, W q t x ∂(v t q - z).variation) l (𝓝 0) := by
    by_cases hq : 0 < q.1
    · have hFibreMass : ∀ᶠ t in l, ∀ i : fibre q,
          letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
          nativeJetMass (T t).val κ' ρ R R (dirs q) (move q i (A t i.val)) ≤ e i.val := by
        filter_upwards [hPrice] with t ht i
        rcases i with ⟨i,hi⟩
        change p i = q at hi
        subst q
        exact ht i
      exact finiteWindowPreparedPlaneFibre_of_engineeringPrices p q hq T hT κ κ' ρ R hκ hκ' hρ hR
        A B (fun t => v t q) e he (hSigned.mono fun t ht => ht q) hFibreMass (hLim q)
    · haveI : IsEmpty (fibre q) := ⟨fun i => hq ((show p i.val = q from i.property) ▸ hp i.val)⟩
      refine ⟨0, fun F _ => ?_, by simp, ?_⟩
      · simpa only [VectorMeasure.zero_apply] using
          (hasSum_empty (f := fun i : fibre q => move q i (B i.val) F))
      · apply tendsto_const_nhds.congr'
        filter_upwards [hSigned] with t ht
        have hZero : v t q = 0 := by
          ext F hF
          rw [← (ht q F hF).tsum_eq, tsum_empty, VectorMeasure.zero_apply]
        simp [hZero]
  choose z hz hBound hCompare using hTable
  exact ⟨z,hz,hBound,hCompare,ENNReal.tsum_fiberwise e p⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
