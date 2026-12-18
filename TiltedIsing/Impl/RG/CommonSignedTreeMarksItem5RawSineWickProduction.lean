-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSinePreparedSum

/-! # Production contraction as a sum over complete labels and histories -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_cumulant_eq_sum_channels {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        renormalizedVertexBBFChannel a C h.1.val h.2.val := by
  rw [renormalizedVertexCumulant_eq_bbf a heven, Fintype.sum_sigma]
  refine (Finset.sum_coe_sort _ _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro S _
  exact (Finset.sum_coe_sort _ _).symm

/-- Regroup the literal production contraction into complete jet labels
and signed Wick histories. The retained legs are inserted in the same
ordered slots as in the production contraction. -/
theorem item5_contraction_eq_sum_rawWickLabels_of_summable {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hs : ∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (α : Fin (q + q + n) → JetLeg),
      (∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i) →
        Summable (item5RawWickLabelRow h mask K g α x)) :
    jetKernelOneStepContraction a g (sourceRGRawMaskedInput a mask K) l x =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        ∑ α ∈ (Finset.univ.filter fun α : Fin (q + q + n) → JetLeg =>
          ∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i),
          ∑' z, item5RawWickLabelRow h mask K g α x z := by
  let embed (z : Fin (q + q) → JetLeg × Pt) := jetKernelOneStepOccurrences z l x
  let row := fun (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (α : Fin (q + q + n) → JetLeg) => item5RawWickLabelRow h mask K g α x
  let labels := Finset.univ.filter fun α : Fin (q + q + n) → JetLeg =>
    ∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i
  let total z := ∑ h, ∑ α ∈ labels, row h α z
  have hs' (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (α) (hα : α ∈ labels) :
      Summable (row h α) := hs h α (Finset.mem_filter.mp hα).2
  have hsum (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      Summable (fun z => ∑ α ∈ labels, row h α z) :=
    summable_sum (s := labels) (hs' h)
  have hgroup :
      (∑ h, ∑ α ∈ labels, ∑' z, row h α z) = ∑' z, total z := by
    calc
      _ = ∑ h, ∑' z, ∑ α ∈ labels, row h α z :=
        Finset.sum_congr rfl fun h _ =>
          (Summable.tsum_finsetSum (hs' h)).symm
      _ = _ := (Summable.tsum_finsetSum (fun h _ => hsum h)).symm
  have hinj : Function.Injective embed := by
    intro z z' h
    funext i
    simpa only [embed, jetKernelOneStepOccurrences, Fin.append_left] using
      congrFun h (Fin.castAdd n i)
  have hsupport : Function.support total ⊆ Set.range embed := by
    intro z hz
    have hx : ∀ i : Fin n, (z (Fin.natAdd (q + q) i)).2 = x i := by
      by_contra h
      apply hz
      simp [total, row, item5RawWickLabelRow, h]
    have hl : ∀ i : Fin n, (z (Fin.natAdd (q + q) i)).1 = l i := by
      by_contra h
      apply hz
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro α hα
      have hαl := (Finset.mem_filter.mp hα).2
      have hne : (fun k => (z k).1) ≠ α := fun he => h fun i =>
        (congrFun he (Fin.natAdd (q + q) i)).trans (hαl i)
      simp only [row, item5RawWickLabelRow, hne, false_and, ite_false]
    refine ⟨fun i => z (Fin.castAdd n i), ?_⟩
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [embed, jetKernelOneStepOccurrences, Fin.append_left]
    · exact (Fin.append_right _ _ k).trans (Prod.ext (hl k).symm (hx k).symm)
  rw [hgroup, ← hinj.tsum_eq hsupport, jetKernelOneStepContraction]
  apply tsum_congr
  intro z
  have hx : ∀ i : Fin n, (embed z (Fin.natAdd (q + q) i)).2 = x i := fun i => by
    simp only [embed, jetKernelOneStepOccurrences, Fin.append_right]
  have hl : (fun k => (embed z k).1) ∈ labels := by
    simp only [labels, Finset.mem_filter, Finset.mem_univ, true_and, embed,
      jetKernelOneStepOccurrences, Fin.append_right, implies_true]
  have htest (α : Fin (q + q + n) → JetLeg) :
      ((fun k => (embed z k).1) = α ∧
        ∀ i : Fin n, (embed z (Fin.natAdd (q + q) i)).2 = x i) ↔
          (fun k => (embed z k).1) = α :=
    and_iff_left hx
  rw [item5_cumulant_eq_sum_channels a heven, Finset.mul_sum]
  simp only [total, row, item5RawWickLabelRow, htest, Finset.sum_ite_eq, hl, ite_true]
  apply Finset.sum_congr rfl
  intro h _
  have hcov : jetKernelOneStepCovariance g z =
      (fun i k => g (z (Fin.castAdd q i)) (z (Fin.natAdd q k))) := rfl
  simpa only [embed, jetKernelOneStepOccurrences, Fin.append_left] using
    congrArg (fun C => jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask K) (embed z) *
      renormalizedVertexBBFChannel a C h.1.val h.2.val) hcov

/-- Identify the signed complete sine fibres with the production
contraction on one ordered allocation. The labels of the retained
legs are fixed throughout the sum. -/
theorem Item5CenteredState.preparedContraction_eq_sum_centered_of_summable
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
    (∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) α,
      (∀ i : Fin n, α (Fin.natAdd (q + q) i) = l i) →
      Summable (item5RawWickLabelRow h mask K g α x)) →
    (∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) α, α ∈ labels →
      ∀ c, c ∈ S →
      Summable (item5RawWickLabelRow h mask (fun i => (U c i).displacedRaw D.p) g α x)) →
    jetKernelOneStepContraction a g (sourceRGRawMaskedInput a mask K) l x =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, ∑ α ∈ labels,
        ∑ c ∈ S, item5CenteredWickLabelSum h mask (U c) g root pivot α x := by
  intro S U K labels hraw hcomponent
  rw [item5_contraction_eq_sum_rawWickLabels_of_summable a heven mask K g l x hraw]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro α hα
  exact V.rawPreparedLabel_eq_sum_centered_of_summable H Γ e owner h mask g root pivot
    α x (hcomponent h α hα)

end TiltedIsing.Impl.RG.Packet3
