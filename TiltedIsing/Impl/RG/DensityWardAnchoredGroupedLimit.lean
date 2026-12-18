-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredTupleSumLimit

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- Sum anchored retained-subset fibres before taking the volume limit of
an ordinary graph order. The Fourier read holds at any point satisfying
the fibre prices, so several orders can use one common cutoff. -/
theorem wardAnchoredGroupedTuples_tendsto_of_commonVariation_withRead
    {I X : Type*} {K : I → Type*} [∀ i, Fintype (K i)]
    (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (U : X → ∀ i, K i → VectorMeasure (Pos 0 2) ℂ)
    (V : ∀ i, K i → VectorMeasure (Pos 0 2) ℂ)
    (B : I → ℝ≥0∞) (hB : (∑' i, B i) ≠ ⊤)
    (hDom : ∀ᶠ x in l, ∀ i, (∑ k, (U x i k).variation univ) ≤ B i)
    (hLim : ∀ i k, Tendsto (fun x => (U x i k).etvDist (V i k)) l (𝓝 0)) :
    ∃ μ : X → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
      ν.variation univ ≤ ∑' i, B i ∧
      (∀ v, HasSum (fun i => p8IndexedFourierChildReadout (∑ k, V i k) v)
        (p8IndexedFourierChildReadout ν v)) ∧
      (∀ x, (μ x).variation univ ≤ ∑' i, B i) ∧
      (∀ x, (∀ i, (∑ k, (U x i k).variation univ) ≤ B i) → ∀ v, HasSum (fun i => p8IndexedFourierChildReadout (∑ k, U x i k) v)
        (p8IndexedFourierChildReadout (μ x) v)) ∧
      Tendsto (fun x => (μ x).etvDist ν) l (𝓝 0) := by
  have hGrouped (x : X) (hx : ∀ i, (∑ k, (U x i k).variation univ) ≤ B i) (i : I) :
      (∑ k, U x i k).variation univ ≤ B i := by
    have h := VectorMeasure.variation_finsetSum_le Finset.univ (U x i) univ
    exact (by simpa only [Measure.finsetSum_apply] using h :
      (∑ k, U x i k).variation univ ≤ ∑ k, (U x i k).variation univ).trans (hx i)
  have hGroupLimit (i : I) :
      Tendsto (fun x => (∑ k, U x i k).etvDist (∑ k, V i k)) l (𝓝 0) := by
    have hSum : Tendsto (fun x => ∑ k, (U x i k).etvDist (V i k)) l (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum Finset.univ (fun k _ => hLim i k))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le) ?_
    intro x
    have h := VectorMeasure.variation_finsetSum_le Finset.univ (fun k => U x i k - V i k) univ
    simpa only [VectorMeasure.etvDist, Finset.sum_sub_distrib,
      Measure.finsetSum_apply] using h
  obtain ⟨μ, ν, hν, hPlane, hμ, hRead, hLimit⟩ :=
    wardAnchoredTupleSum_tendsto_of_commonVariation_withRead l
      (fun x i => ∑ k, U x i k) (fun i => ∑ k, V i k) B hB (hDom.mono hGrouped) hGroupLimit
  exact ⟨μ, ν, hν, hPlane, hμ, fun x hx => hRead x (hGrouped x hx), hLimit⟩

/-- Sum anchored retained-subset fibres before taking the volume limit of
an ordinary graph order. The common price is charged once per fibre. -/
theorem wardAnchoredGroupedTuples_tendsto_of_commonVariation
    {I X : Type*} {K : I → Type*} [∀ i, Fintype (K i)]
    (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (U : X → ∀ i, K i → VectorMeasure (Pos 0 2) ℂ)
    (V : ∀ i, K i → VectorMeasure (Pos 0 2) ℂ)
    (B : I → ℝ≥0∞) (hB : (∑' i, B i) ≠ ⊤)
    (hDom : ∀ᶠ x in l, ∀ i, (∑ k, (U x i k).variation univ) ≤ B i)
    (hLim : ∀ i k, Tendsto (fun x => (U x i k).etvDist (V i k)) l (𝓝 0)) :
    ∃ μ : X → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
      ν.variation univ ≤ ∑' i, B i ∧
      (∀ v, HasSum (fun i => p8IndexedFourierChildReadout (∑ k, V i k) v)
        (p8IndexedFourierChildReadout ν v)) ∧
      (∀ x, (μ x).variation univ ≤ ∑' i, B i) ∧
      (∀ᶠ x in l, ∀ v, HasSum (fun i => p8IndexedFourierChildReadout (∑ k, U x i k) v)
        (p8IndexedFourierChildReadout (μ x) v)) ∧
      Tendsto (fun x => (μ x).etvDist ν) l (𝓝 0) := by
  obtain ⟨μ, ν, hν, hPlane, hμ, hRead, hLimit⟩ :=
    wardAnchoredGroupedTuples_tendsto_of_commonVariation_withRead l U V B hB hDom hLim
  exact ⟨μ, ν, hν, hPlane, hμ, hDom.mono hRead, hLimit⟩

/-- A signed graph read on the original retained labels agrees with the
Fourier read of the grouped limit measure at any admissible cutoff. -/
theorem wardAnchoredGroupedGraph_tendsto_withRead
    {I X N : Type*} {K : I → Type*} [∀ i, Fintype (K i)]
    (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (U : X → ∀ i, K i → VectorMeasure (Pos 0 2) ℂ)
    (V : ∀ i, K i → VectorMeasure (Pos 0 2) ℂ)
    (B : I → ℝ≥0∞) (hB : (∑' i, B i) ≠ ⊤)
    (hDom : ∀ᶠ x in l, ∀ i, (∑ k, (U x i k).variation univ) ≤ B i)
    (hLim : ∀ i k, Tendsto (fun x => (U x i k).etvDist (V i k)) l (𝓝 0))
    (mode : X → N → Pos 0 2) (graph : X → N → ℂ) :
    ∃ μ : X → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
      ν.variation univ ≤ ∑' i, B i ∧ (∀ x, (μ x).variation univ ≤ ∑' i, B i) ∧
      Tendsto (fun x => (μ x).etvDist ν) l (𝓝 0) ∧
      ∀ x, (∀ i, (∑ k, (U x i k).variation univ) ≤ B i) →
      ∀ n, HasSum (fun a : Σ i, K i => p8IndexedFourierChildReadout (U x a.1 a.2) (mode x n))
        (graph x n) → p8IndexedFourierChildReadout (μ x) (mode x n) = graph x n := by
  classical
  obtain ⟨μ, ν, hν, _, hμ, hRead, hLimit⟩ :=
    wardAnchoredGroupedTuples_tendsto_of_commonVariation_withRead l U V B hB hDom hLim
  refine ⟨μ, ν, hν, hμ, hLimit, fun x hx n hn => (hRead x hx (mode x n)).unique ?_⟩
  refine hn.sigma ?_
  intro i
  convert (hasSum_fintype (fun k : K i => p8IndexedFourierChildReadout (U x i k) (mode x n))) using 1
  dsimp only [p8IndexedFourierChildReadout]
  rw [VectorMeasure.integral_finsetSum_vectorMeasure]
  intro k hk
  have hMass : (U x i k).variation univ < ⊤ :=
    ((Finset.single_le_sum (fun j _ => bot_le) hk).trans (hx i)).trans_lt
      ((ENNReal.le_tsum i).trans_lt hB.lt_top)
  let : IsFiniteMeasure (U x i k).variation := ⟨hMass⟩
  let F (y : Pos 0 2) := ∏ t, o4WardSamplingPhase (mode x n t) (y t)
  have hF : Measurable F := Finset.measurable_prod _ (fun t _ =>
    (o4WardSamplingPhase_continuous (mode x n t)).measurable.comp (measurable_pi_apply t))
  exact Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun y => by
    simp [F, o4WardSamplingPhase_norm])

/-- A common cutoff for the retained-fibre bounds and signed graph reads
gives a common cutoff for the Fourier identities of all anchored orders. -/
theorem wardAnchoredGroupedOrders_tendsto_withRead
    {X N : Type*} {I : ℕ → Type*} {K : ∀ r, I r → Type*} [∀ r i, Fintype (K r i)]
    (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (U : X → ∀ r i, K r i → VectorMeasure (Pos 0 2) ℂ)
    (V : ∀ r i, K r i → VectorMeasure (Pos 0 2) ℂ)
    (B : ∀ r, I r → ℝ≥0∞) (b : ℕ → ℝ≥0∞) (hb : (∑' r, b r) ≠ ⊤)
    (hB : ∀ r, (∑' i, B r i) ≤ b r)
    (hDom : ∀ᶠ x in l, ∀ r i, (∑ k, (U x r i k).variation univ) ≤ B r i)
    (hLim : ∀ r i k, Tendsto (fun x => (U x r i k).etvDist (V r i k)) l (𝓝 0))
    (mode : X → N → Pos 0 2) (graph : X → N → ℕ → ℂ)
    (hGraph : ∀ᶠ x in l, ∀ n r, HasSum
      (fun a : Σ i, K r i => p8IndexedFourierChildReadout (U x r a.1 a.2) (mode x n))
      (graph x n r)) :
    ∃ μ : X → ℕ → VectorMeasure (Pos 0 2) ℂ, ∃ ν : ℕ → VectorMeasure (Pos 0 2) ℂ,
      (∀ x r, (μ x r).variation univ ≤ b r) ∧
      (∀ r, Tendsto (fun x => (μ x r).etvDist (ν r)) l (𝓝 0)) ∧
      ∀ᶠ x in l, ∀ n r, p8IndexedFourierChildReadout (μ x r) (mode x n) = graph x n r := by
  have hFinite (r : ℕ) : (∑' i, B r i) ≠ ⊤ :=
    ((hB r).trans_lt ((ENNReal.le_tsum r).trans_lt hb.lt_top)).ne
  have hOrder (r : ℕ) := wardAnchoredGroupedGraph_tendsto_withRead l (fun x => U x r)
    (V r) (B r) (hFinite r) (hDom.mono fun _ h => h r) (hLim r) mode (fun x n => graph x n r)
  choose μ ν _ hμ hLimit hRead using hOrder
  refine ⟨fun x r => μ r x, ν, fun x r => (hμ r x).trans (hB r), hLimit, ?_⟩
  filter_upwards [hDom,hGraph] with x hx hGraphx n r
  exact hRead r x (hx r) n (hGraphx n r)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
