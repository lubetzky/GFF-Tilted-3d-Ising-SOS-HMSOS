-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredProductionPlacements

/-! # A branching production contraction on the literal cutoff centers -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem tsum_completeLabels_eq_centers {q n : ℕ}
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (A : (Fin (q + q + n) → JetLeg × Pt) → ℂ)
    (hA : Summable (fun z : Fin (q + q) → JetLeg × Pt =>
      A (jetKernelOneStepOccurrences z l x))) :
    (∑ α ∈ (Finset.univ.filter fun α : Fin (q + q + n) → JetLeg =>
        ∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i),
      ∑' z, if (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = x j then
        A z else 0) =
    ∑' z, A (jetKernelOneStepOccurrences z l x) := by
  let E (z : Fin (q + q) → JetLeg × Pt) := jetKernelOneStepOccurrences z l x
  let labels := Finset.univ.filter fun α : Fin (q + q + n) → JetLeg =>
    ∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i
  let f (α : Fin (q + q + n) → JetLeg) (z : Fin (q + q + n) → JetLeg × Pt) :=
    if (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = x j then
      A z else 0
  have hE : Function.Injective E := by
    intro z z' h
    funext i
    simpa only [E, jetKernelOneStepOccurrences, Fin.append_left] using
      congrFun h (Fin.castAdd n i)
  have hsup (α : Fin (q + q + n) → JetLeg)
      (hα : ∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i) :
      Function.support (f α) ⊆ Set.range E := by
    intro z hz
    have ht : (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = x j := by
      by_contra hn
      exact hz (ite_eq_right hn)
    refine ⟨fun i => z (Fin.castAdd n i), ?_⟩
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [E, jetKernelOneStepOccurrences, Fin.append_left]
    · exact (Fin.append_right _ _ k).trans
        (Prod.ext ((congrFun ht.1 (Fin.natAdd (q + q) k)).trans (hα k)).symm (ht.2 k).symm)
  have hsum (α : Fin (q + q + n) → JetLeg) (_ : α ∈ labels) :
      Summable (fun z => f α (E z)) :=
    .of_norm_bounded hA.norm (fun z => by
      dsimp only [f]
      split <;> simp [E])
  change (∑ α ∈ labels, ∑' z, f α z) = _
  calc
    _ = ∑ α ∈ labels, ∑' z, f α (E z) :=
      Finset.sum_congr rfl (fun α hα => (hE.tsum_eq (hsup α (Finset.mem_filter.mp hα).2)).symm)
    _ = ∑' z, ∑ α ∈ labels, f α (E z) := (Summable.tsum_finsetSum hsum).symm
    _ = _ := by
      apply tsum_congr
      intro z
      have hx : ∀ i : Fin n, (E z (Fin.natAdd (q + q) i)).2 = x i := by
        simp [E, jetKernelOneStepOccurrences]
      have hl : (fun k => (E z k).1) ∈ labels := by
        simp [labels, E, jetKernelOneStepOccurrences]
      simp only [f, hx, implies_true, and_true, Finset.sum_ite_eq, hl, ite_true, E]

/-- At one ordered allocation the original production contraction is
the signed sum of the same complete histories, components and centers
that occur on the common finite cutoff. -/
theorem Item5CenteredState.preparedContraction_eq_tsum_centerRows_of_summable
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
    (∀ (h : ChannelIx a) α, α ∈ labels → Summable (item5RawWickLabelRow h mask K g α x)) →
    (∀ (h : ChannelIx a) α, α ∈ labels → ∀ c ∈ S,
      Summable (item5RawWickLabelRow h mask (fun i => (U c i).displacedRaw D.p) g α x)) →
    (∀ (h : ChannelIx a) c, c ∈ S →
      Summable (fun z : Fin (q + q) → JetLeg × Pt =>
        item5CenteredRow a h mask g (U c) (jetKernelOneStepOccurrences z l x))) →
    jetKernelOneStepContraction a g (sourceRGRawMaskedInput a mask K) l x =
      ∑ h : ChannelIx a, ∑ c ∈ S, ∑' z : Fin (q + q) → JetLeg × Pt,
        item5CenteredRow a h mask g (U c) (jetKernelOneStepOccurrences z l x) := by
  intro S U K labels hraw hcomponent hcenters
  have hprod := V.preparedContraction_eq_sum_centered_of_summable H Γ e owner a heven mask g
    root pivot l x (fun h α hα => hraw h α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩))
    hcomponent
  change _ = (∑ h : ChannelIx a, ∑ c ∈ S, ∑' z : Fin (q + q) → JetLeg × Pt,
    item5CenteredRow a h mask g (U c) (jetKernelOneStepOccurrences z l x))
  rw [hprod]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  refine Eq.trans (Finset.sum_congr rfl (fun α hα => ?_))
    (tsum_completeLabels_eq_centers l x (item5CenteredRow a h mask g (U c)) (hcenters h c hc))
  let E (z : Fin (q + q) → JetLeg × Pt) := jetKernelOneStepOccurrences z l x
  let A (z : Fin (q + q + n) → JetLeg × Pt) :=
    if (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = x j then
      item5CenteredRow a h mask g (U c) z else 0
  apply item5CenteredWickLabelSum_eq_tsum_centers_of_summable
  have hE : Function.Injective E := by
    intro z z' he
    funext i
    simpa only [E, jetKernelOneStepOccurrences, Fin.append_left] using
      congrFun he (Fin.castAdd n i)
  have hsup : Function.support A ⊆ Set.range E := by
    intro z hz
    have ht : (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = x j := by
      by_contra hn
      exact hz (ite_eq_right hn)
    have hl := (Finset.mem_filter.mp hα).2
    refine ⟨fun i => z (Fin.castAdd n i), ?_⟩
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [E, jetKernelOneStepOccurrences, Fin.append_left]
    · exact (Fin.append_right _ _ k).trans
        (Prod.ext ((congrFun ht.1 (Fin.natAdd (q + q) k)).trans (hl k)).symm (ht.2 k).symm)
  have hzero (z) (hz : z ∉ Set.range E) : A z = 0 := by
    by_contra hn
    exact hz (hsup hn)
  have hcut : Summable (A ∘ E) := by
    refine .of_norm_bounded (hcenters h c hc).norm fun z => ?_
    dsimp only [Function.comp_apply, A]
    split
    · exact le_rfl
    · exact by rw [norm_zero]; exact norm_nonneg _
  exact (hE.summable_iff hzero).mp hcut

end TiltedIsing.Impl.RG.Packet3
