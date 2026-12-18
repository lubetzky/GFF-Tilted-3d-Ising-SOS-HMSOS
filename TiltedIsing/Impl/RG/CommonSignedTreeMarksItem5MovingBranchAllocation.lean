-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredProductionContraction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingWickField

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingWickField
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Moving center windows on a complete branching allocation -/

public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The center sum on one complete signed channel converges under a
summable majorant for the selected moving rows. The limit rows themselves
are summable under that same majorant. -/
theorem tendsto_centeredChannel_of_dominated
    {ι : Type*} {L : Filter ι} [L.NeBot] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (UF : ι → Fin (r + 1) → Item5InputComponent.Value)
    (U : Fin (r + 1) → Item5InputComponent.Value)
    (Z : ι → Finset (Fin (q + q) → JetLeg × Pt)) (hZ : Tendsto Z L atTop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hslope : ∀ F i, (UF F i).slope = (U i).slope)
    (hreg : ∀ i a' x', Tendsto (fun F => (UF F i).regular (a.words i).length a' x') L
      (𝓝 ((U i).regular (a.words i).length a' x')))
    (B : (Fin (q + q) → JetLeg × Pt) → ℝ) (hB : Summable B) (hB₀ : ∀ z, 0 ≤ B z)
    (hdom : ∀ᶠ F in L, ∀ z ∈ Z F,
      ‖item5CenteredRow a h mask g (UF F) (jetKernelOneStepOccurrences z l x)‖ ≤ B z) :
    let row (K : Fin (r + 1) → Item5InputComponent.Value) :=
      fun z : Fin (q + q) → JetLeg × Pt =>
        item5CenteredRow a h mask g K (jetKernelOneStepOccurrences z l x)
    Summable (row U) ∧
      Tendsto (fun F => ∑ z ∈ Z F, row (UF F) z) L (𝓝 (∑' z, row U z)) := by
  intro row
  let f F := (↑(Z F) : Set _).indicator (row (UF F))
  have hf (z : Fin (q + q) → JetLeg × Pt) :
      Tendsto (fun F => f F z) L (𝓝 (row U z)) :=
    (tendsto_centeredRow_of_pointwise (L := L) a h mask g UF U
      (jetKernelOneStepOccurrences z l x) hslope hreg).congr' <|
        (tendsto_atTop.mp hZ {z}).mono fun F hF =>
          (Set.indicator_of_mem (show z ∈ Z F from hF (Finset.mem_singleton_self _)) _).symm
  have hb : ∀ᶠ F in L, ∀ z, ‖f F z‖ ≤ B z := by
    filter_upwards [hdom] with F hF z
    by_cases hz : z ∈ Z F
    · simpa only [f, Set.indicator_of_mem (show z ∈ (↑(Z F) : Set _) from hz)] using hF z hz
    · simp only [f, Set.indicator_of_notMem (show z ∉ (↑(Z F) : Set _) from hz), norm_zero, hB₀]
  exact ⟨.of_norm_bounded hB (fun z => le_of_tendsto (hf z).norm (hb.mono fun _ hF => hF z)),
    (tendsto_tsum_of_dominated_convergence hB hf hb).congr
      (fun F => (sum_eq_tsum_indicator (s := Z F) (f := row (UF F))).symm)⟩

/-- At a fixed ordered branching allocation, exhausting the common
centers with moving prepared children converges to the production
Gaussian contraction. The finite sums retain the complete sine fibre
at each selected center. -/
theorem Item5CenteredState.tendsto_preparedContraction_of_dominated
    {ι : Type*} {L : Filter ι} [L.NeBot] {r q n j : ℕ} [Nontrivial (Fin (r + 1))]
    {D : KernelChart} (VF : ι → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (Z : ι → Finset (Fin (q + q) → JetLeg × Pt)) (hZ : Tendsto Z L atTop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hp : ∀ f k l y, Tendsto (fun F => (VF F).prepared H Γ f k l y) L
      (𝓝 (V.prepared H Γ f k l y)))
    (ho : ∀ k l y, Tendsto (fun F => (VF F).ordinary.value k l y) L
      (𝓝 (V.ordinary.value k l y))) :
    let S := Finset.univ.pi (fun i => selection D j (subword e owner i))
    let U (W : Item5CenteredState D)
        (c : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) (i : Fin (r + 1)) :=
      W.component H Γ (subword e owner i) (c i (Finset.mem_univ i))
    let K (i : Fin (r + 1)) := V.prepared H Γ (subword e owner i)
    let labels := Finset.univ.filter fun α : Fin (q + q + n) → JetLeg =>
      ∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i
    (∀ (h : ChannelIx a) α, α ∈ labels → Summable (item5RawWickLabelRow h mask K g α x)) →
    (∀ (h : ChannelIx a) α, α ∈ labels → ∀ c ∈ S,
      Summable (item5RawWickLabelRow h mask (fun i => (U V c i).displacedRaw D.p) g α x)) →
    ∀ (B : ChannelIx a → ((i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) →
        (Fin (q + q) → JetLeg × Pt) → ℝ),
      (∀ h c, c ∈ S → Summable (B h c)) →
      (∀ h c z, 0 ≤ B h c z) →
      (∀ h c, c ∈ S → ∀ᶠ F in L, ∀ z ∈ Z F,
        ‖item5CenteredRow a h mask g (U (VF F) c) (jetKernelOneStepOccurrences z l x)‖ ≤ B h c z) →
      Tendsto (fun F => ∑ h : ChannelIx a, ∑ c ∈ S, ∑ z ∈ Z F,
        item5CenteredRow a h mask g (U (VF F) c) (jetKernelOneStepOccurrences z l x)) L
        (𝓝 (jetKernelOneStepContraction a g (sourceRGRawMaskedInput a mask K) l x)) := by
  intro S U K labels hraw hcomponent B hB hB₀ hdom
  have hcenter (h : ChannelIx a) (c) (hc : c ∈ S) :=
    tendsto_centeredChannel_of_dominated a h mask g (fun F => U (VF F) c) (U V c)
      Z hZ l x (fun F i => component_slope_eq (VF F) V H Γ _ _)
      (fun i l y => tendsto_component_regular_of_pointwise VF V H Γ hp ho _ _ _ l y)
      (B h c) (hB h c hc) (hB₀ h c) (hdom h c hc)
  rw [V.preparedContraction_eq_tsum_centerRows_of_summable H Γ e owner a heven mask g root pivot l x
    hraw hcomponent (fun h c hc => (hcenter h c hc).1)]
  exact tendsto_finsetSum Finset.univ fun h _ => tendsto_finsetSum S fun c hc => (hcenter h c hc).2

end TiltedIsing.Impl.RG.Packet3
