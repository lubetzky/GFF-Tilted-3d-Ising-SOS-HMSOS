-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSinePreparedSum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredProductionContraction

/-! # Fixed-label summability of the production prepared row -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Summability of the selected component rows implies summability of
the original prepared row. The finite component expansion is signed,
and each summability hypothesis is on its entire fixed-label row. -/
theorem Item5CenteredState.summable_rawPreparedLabel_of_components
    {D : KernelChart} {j r q n : ℕ} (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1))
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt) :
    let S := Finset.univ.pi (fun i => selection D j (subword e owner i))
    let K (c : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) (i : Fin (r + 1)) :=
      (V.component H Γ (subword e owner i) (c i (Finset.mem_univ i))).displacedRaw D.p
    (∀ c ∈ S, Summable (item5RawWickLabelRow h mask (K c) g α u)) →
      Summable (item5RawWickLabelRow h mask (fun i => V.prepared H Γ (subword e owner i)) g α u) := by
  intro S K hS
  refine (summable_sum (s := S) (fun c hc => hS c hc)).congr fun z => ?_
  by_cases htest : (fun k => (z k).1) = α ∧
      ∀ i : Fin n, (z (Fin.natAdd (q + q) i)).2 = u i
  · simp only [item5RawWickLabelRow, ite_eq_left htest, ← Finset.sum_mul]
    rw [V.preparedProduct_eq_sum_displacedRaw H Γ e d mask owner z]
  · simp only [item5RawWickLabelRow, htest, ite_false, Finset.sum_const_zero]

/-- Production center reassembly needs one absolute estimate per selected
displaced component row. The full prepared coefficient inherits that
summability from the finite component expansion. -/
theorem Item5CenteredState.preparedContraction_eq_tsum_centerRows_of_componentSummability
    {r q n j : ℕ} [Nontrivial (Fin (r + 1))] {D : KernelChart}
    (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let S := Finset.univ.pi (fun i => selection D j (subword e owner i))
    let U (c : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) (i : Fin (r + 1)) :=
      V.component H Γ (subword e owner i) (c i (Finset.mem_univ i))
    let K (i : Fin (r + 1)) := V.prepared H Γ (subword e owner i)
    let labels := Finset.univ.filter fun α : Fin (q + q + n) → JetLeg =>
      ∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i
    (∀ (h : ChannelIx a) α, α ∈ labels → ∀ c ∈ S,
      Summable (item5RawWickLabelRow h mask (fun i => (U c i).displacedRaw D.p) g α x)) →
    (∀ (h : ChannelIx a) c, c ∈ S →
      Summable (fun z : Fin (q + q) → JetLeg × Pt =>
        item5CenteredRow a h mask g (U c) (jetKernelOneStepOccurrences z l x))) →
    jetKernelOneStepContraction a g (sourceRGRawMaskedInput a mask K) l x =
      ∑ h : ChannelIx a, ∑ c ∈ S, ∑' z : Fin (q + q) → JetLeg × Pt,
        item5CenteredRow a h mask g (U c) (jetKernelOneStepOccurrences z l x) := by
  intro S U K labels hcomponent hcenter
  have hraw (h : ChannelIx a) (α) (hα : α ∈ labels) :
      Summable (item5RawWickLabelRow h mask K g α x) :=
    V.summable_rawPreparedLabel_of_components H Γ e owner a h mask g α x (hcomponent h α hα)
  exact V.preparedContraction_eq_tsum_centerRows_of_summable H Γ e owner a heven mask g
    root pivot l x hraw hcomponent hcenter

end TiltedIsing.Impl.RG.Packet3
