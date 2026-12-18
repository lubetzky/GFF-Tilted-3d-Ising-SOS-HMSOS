-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCutoffFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreEnvelope
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory

/-! # Signed prepared fibres at a fixed cutoff period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At a fixed torus period, total variation convergence implies convergence
in the receiving Steiner weight for any fixed nonempty slot set. -/
theorem fixedTorusSteinerVariation_tendsto_of_etvDist
    {α X : Type*} {l : Filter α} [Fintype X] [Nonempty X]
    (T κ r : ℝ) [Fact (0 < r*T)]
    (U : α → VectorMeasure (X → ℝ × ℝ) ℂ)
    (V : VectorMeasure (X → ℝ × ℝ) ℂ)
    (h : Tendsto (fun t => VectorMeasure.etvDist (U t) V) l (𝓝 0)) :
    Tendsto (fun t => ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x)
      ∂(U t - V).variation) l (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := referencePlanar_torusSteinerWeight_bounded (I := X) (r*T) κ
  have hPrice := ENNReal.Tendsto.const_mul h (a := ENNReal.ofReal B)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hPrice
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPrice
    (fun _ => zero_le) fun t => ?_
  exact (lintegral_mono fun x => hB (r • x)).trans_eq (lintegral_const _)

/-- At a fixed torus period, a summable price on the moving signed rows
passes to their limits. Their setwise sums converge in the receiving weight
on the same word. The index can include the restored contact atom. -/
theorem fixedTorusFibreVariation_tendsto_of_etvDist
    {α I : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot] {m : ℕ}
    (q : SectorWord m) (hq : 0 < q.1)
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (A : α → I → VM q.1 m) (B : I → VM q.1 m) (v : α → VM q.1 m) (z : VM q.1 m)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤)
    (hA : ∀ᶠ t in l, ∀ F, MeasurableSet F → HasSum (fun i => A t i F) (v t F))
    (hB : ∀ F, MeasurableSet F → HasSum (fun i => B i F) (z F))
    (hPrice : ∀ᶠ t in l, ∀ i,
      nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) (A t i) ≤ e i)
    (hLim : ∀ i, Tendsto (fun t => VectorMeasure.etvDist (A t i) (B i)) l (𝓝 0)) :
    Tendsto (fun t => ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
      ∂(v t - z).variation) l (𝓝 0) := by
  letI : Nonempty (Slots q.1 m) := ⟨.inl ⟨0,hq⟩⟩
  let W (x : Pos q.1 m) := referenceUV_torusSteinerWeight (R*T) κ (R • x)
  let c := ENNReal.ofReal (ρ^q.1 * (Real.sqrt R)^q.1 *
    R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) + m) / R^2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let price (i : I) := c⁻¹ * e i
  have hp : (∑' i, price i) < ⊤ := by
    change (∑' i, c⁻¹ * e i) < ⊤
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc)) he
  have hMoving : ∀ᶠ t in l, ∀ i, (∫⁻ x, W x ∂(A t i).variation) ≤ price i := by
    filter_upwards [hPrice] with t ht i
    have h := mul_le_mul' (le_refl c⁻¹) (ht i)
    change c⁻¹ * (c * (∫⁻ x, W x ∂(A t i).variation)) ≤ price i at h
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul] at h
  have hWeighted (i : I) :
      Tendsto (fun t => ∫⁻ x, W x ∂(A t i - B i).variation) l (𝓝 0) :=
    fixedTorusSteinerVariation_tendsto_of_etvDist T κ R (fun t => A t i) (B i) (hLim i)
  have hLimit (i : I) : (∫⁻ x, W x ∂(B i).variation) ≤ price i :=
    weightedVariationMass_le_of_fixedWordLimit W (fun t => A t i) (B i) (price i)
      (hMoving.mono fun _ ht => ht i) (hWeighted i)
  have hDiff : ∀ᶠ t in l, ∀ i, (∫⁻ x, W x ∂(A t i - B i).variation) ≤ price i + price i := by
    filter_upwards [hMoving] with t ht i
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add (ht i) (hLimit i)
  have hFinite : (∑' i, (price i + price i)) ≠ ⊤ := by
    rw [ENNReal.tsum_add]
    exact (ENNReal.add_lt_top.mpr ⟨hp,hp⟩).ne
  exact receivingWord_weightedVariation_tendsto_of_setwise_envelope (fun _ => W)
    A B v z (fun i => price i + price i) hFinite hA hB
    (.of_forall fun _ x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (R • x))
    hDiff hWeighted

private theorem nativeJetMass_limit_le_of_fixedTorus_etvDist
    {α : Type*} {l : Filter α} [l.NeBot] {f m : ℕ} (hf : 0 < f)
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (dirs : Fin f → List (Fin 2))
    (U : α → VM f m) (V : VM f m) (e : ℝ≥0∞)
    (hPrice : ∀ᶠ t in l, nativeJetMass T κ ρ R R dirs (U t) ≤ e)
    (hLim : Tendsto (fun t => VectorMeasure.etvDist (U t) V) l (𝓝 0)) :
    nativeJetMass T κ ρ R R dirs V ≤ e := by
  letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
  let c := ENNReal.ofReal (ρ^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs + m) / R^2)
  have hWeight := fixedTorusSteinerVariation_tendsto_of_etvDist T κ R U V hLim
  have hMass : Tendsto (fun t => nativeJetMass T κ ρ R R dirs (U t - V)) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hWeight (a := c) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    change Tendsto (fun t => c * ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
      ∂(U t - V).variation) l (𝓝 0)
    exact h
  have hAdd := (tendsto_const_nhds (x := e)).add hMass
  rw [add_zero] at hAdd
  apply ge_of_tendsto hAdd
  filter_upwards [hPrice] with t ht
  have hSplit : V.variation ≤ (U t).variation + (U t - V).variation := by
    have h := VectorMeasure.variation_add_le (μ := U t) (ν := V - U t)
    rwa [add_sub_cancel, ← VectorMeasure.variation_neg (V - U t), neg_sub] at h
  refine le_trans ?_ (add_le_add ht le_rfl)
  unfold nativeJetMass
  rw [← mul_add, ← lintegral_add_measure]
  exact mul_le_mul' le_rfl (lintegral_mono' hSplit le_rfl)

/-- The limiting cutoff-free table is the setwise sum of the limiting signed
rows. At each positive receiving word the same choice also gives weighted
cutoff convergence from the moving table, even when its grouping is known
only eventually. -/
theorem finiteWindowPreparedFibre_cutoff_of_rowLimits
    {α I : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]
    [Countable I] {m : ℕ} (T κ ρ R : ℝ) [Fact (0 < R*T)]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R) (p : I → SectorWord m)
    (hp : ∀ i, 0 < (p i).1)
    (A : α → ∀ i, VM (p i).1 m) (B : ∀ i, VM (p i).1 m)
    (v : α → ∀ q : SectorWord m, VM q.1 m) (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let lift (q : SectorWord m) (i : p ⁻¹' {q}) : VM (p i.val).1 m → VM q.1 m :=
      cast (congrArg (fun y : SectorWord m => VM y.1 m) (show p i.val = q from i.property))
    let dirs (i : I) := selectedPlaneDirections ∘ (p i).2.1
    (∀ᶠ t in l, ∀ q F, MeasurableSet F →
      HasSum (fun i : p ⁻¹' {q} => lift q i (A t i.val) F) (v t q F)) →
    (∀ᶠ t in l, ∀ i, nativeJetMass T κ ρ R R (dirs i) (A t i) ≤ e i) →
    (∀ i, Tendsto (fun t => VectorMeasure.etvDist (A t i) (B i)) l (𝓝 0)) →
    ∃ z : ∀ q : SectorWord m, VM q.1 m,
      (∀ q F, MeasurableSet F →
        HasSum (fun i : p ⁻¹' {q} => lift q i (B i.val) F) (z q F)) ∧
      nativeJetFamilyMass (fun q : SectorWord m => q.1) T κ ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) z ≤ ∑' i, e i ∧
      (∀ q, 0 < q.1 →
        nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) (z q) ≤
          ∑' i : p ⁻¹' {q}, e i.val) ∧
      (∀ᶠ t in l, ∀ q, 0 < q.1 →
        nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) (v t q) ≤
          ∑' i : p ⁻¹' {q}, e i.val) ∧
      ∀ q, 0 < q.1 → Tendsto (fun t => ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
        ∂(v t q - z q).variation) l (𝓝 0) := by
  intro lift dirs hA hPrice hLim
  have hRow (i : I) : nativeJetMass T κ ρ R R (dirs i) (B i) ≤ e i :=
    nativeJetMass_limit_le_of_fixedTorus_etvDist (hp i) T κ ρ R (dirs i)
      (fun t => A t i) (B i) (e i) (hPrice.mono fun _ ht => ht i) (hLim i)
  have hMass : nativeJetFamilyMass (fun i => (p i).1) T κ ρ R R dirs B ≤ ∑' i, e i :=
    ENNReal.tsum_le_tsum hRow
  obtain ⟨z,hz,hzMass⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ R R
    hκ hρ hR p hp dirs B (fun _ => rfl) (hMass.trans_lt he)
  refine ⟨z,hz,hzMass.trans hMass,?_,?_,fun q hq => ?_⟩
  · exact finiteWindowPreparedFibre_mass_le_of_rowEnvelope T κ ρ R R hκ hρ hR
      p dirs B (fun _ => rfl) z e he hRow hz
  · filter_upwards [hA,hPrice] with t ht heach
    exact finiteWindowPreparedFibre_mass_le_of_rowEnvelope T κ ρ R R hκ hρ hR
      p dirs (A t) (fun _ => rfl) (v t) e he heach ht
  have hFibre : (∑' i : p ⁻¹' {q}, e i.val) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective e).trans_lt he
  have hRowFibre (i : p ⁻¹' {q}) :
      Tendsto (fun t => VectorMeasure.etvDist (lift q i (A t i.val)) (lift q i (B i.val)))
        l (𝓝 0) := by
    obtain ⟨i,hi⟩ := i
    change p i = q at hi
    subst q
    exact hLim i
  have hPriceFibre : ∀ᶠ t in l, ∀ i : p ⁻¹' {q},
      nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) (lift q i (A t i.val)) ≤ e i.val := by
    filter_upwards [hPrice] with t ht i
    obtain ⟨i,hi⟩ := i
    change p i = q at hi
    subst q
    exact ht i
  exact fixedTorusFibreVariation_tendsto_of_etvDist q hq T κ ρ R hκ hρ hR
    (fun t i => lift q i (A t i.val)) (fun i => lift q i (B i.val)) (fun t => v t q) (z q)
    (fun i => e i.val) hFibre (hA.mono fun _ ht => ht q) (hz q) hPriceFibre hRowFibre

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
