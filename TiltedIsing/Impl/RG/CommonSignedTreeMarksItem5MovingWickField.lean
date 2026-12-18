-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredUnmarkedAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Exhaustion of field Wick rows with moving prepared inputs -/

public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredState

/-- The fixed-history preparation transports pointwise convergence of
the preceding ordinary and positive-source remainders. Both local
insertions have the same prescribed coefficients along the limit. -/
theorem tendsto_prepared_of_pointwise {D : KernelChart} {j : ℕ}
    {ι : Type*} {L : Filter ι} (VF : ι → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (ho : ∀ n a x, Tendsto (fun F => (VF F).ordinary.value n a x) L
      (𝓝 (V.ordinary.value n a x)))
    (hs : ∀ e n a x, Tendsto (fun F => (VF F).source e n a x) L (𝓝 (V.source e n a x)))
    (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Tendsto (fun F => (VF F).prepared H Γ e n a x) L (𝓝 (V.prepared H Γ e n a x)) := by
  cases e with
  | nil =>
    have hvalue : Tendsto (fun F => ((VF F).ordinaryInput H).value n a x) L
        (𝓝 ((V.ordinaryInput H).value n a x)) := by
      by_cases hj : j = 0
      · simpa only [ordinaryInput, ite_eq_left hj] using ho n a x
      · simp only [ordinaryInput, ite_eq_right hj, JetKernel.add]
        exact tendsto_const_nhds.add (ho n a x)
    simp only [prepared, KernelChart.sourceInput, KernelChart.input, JetKernel.add,
      JetKernel.normalize]
    exact (tendsto_const_nhds.mul (hvalue.add tendsto_const_nhds)).add tendsto_const_nhds
  | cons e es =>
    simp only [prepared, KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize]
    exact (tendsto_const_nhds.mul (hs (e, es) n a x)).add tendsto_const_nhds

/-- At a fixed shell the slope labels and coefficients are prescribed
by the common history. Only the regular component changes with the
preceding finite state. -/
theorem component_slope_eq {D : KernelChart} {j : ℕ} (V W : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (e : SourceWord) (c : Item5InputComponent) :
    (V.component H Γ e c).slope = (W.component H Γ e c).slope := by
  cases c <;> rfl

/-- Coefficient convergence of the two previous remainders passes to
each regular entry in a prepared component at fixed history. -/
theorem tendsto_component_regular_of_pointwise {D : KernelChart} {j : ℕ}
    {ι : Type*} {L : Filter ι} (VF : ι → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (hp : ∀ e n a x, Tendsto (fun F => (VF F).prepared H Γ e n a x) L
      (𝓝 (V.prepared H Γ e n a x)))
    (ho : ∀ n a x, Tendsto (fun F => (VF F).ordinary.value n a x) L
      (𝓝 (V.ordinary.value n a x)))
    (e : SourceWord) (c : Item5InputComponent)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Tendsto (fun F => ((VF F).component H Γ e c).regular n a x) L
      (𝓝 ((V.component H Γ e c).regular n a x)) := by
  cases c with
  | regular =>
    by_cases hs : D.loc = .sine ∧ j ≠ 0 ∧ e = []
    · simp only [component, ite_eq_left hs, JetKernel.normalize]
      exact (tendsto_const_nhds (x := (1 + KernelChart.z H)⁻¹ ^ (n / 2))).mul (ho n a x)
    · simpa only [component, ite_eq_right hs] using hp e n a x
  | mass w => exact tendsto_const_nhds
  | oldSlope w i => exact tendsto_const_nhds
  | kinetic w i => exact tendsto_const_nhds
  | quartic => exact tendsto_const_nhds

end Item5CenteredState

private theorem tendsto_centeredRow_of_pointwise {ι : Type*} {L : Filter ι} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx d)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (UF : ι → Fin (r + 1) → Item5InputComponent.Value)
    (U : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (hslope : ∀ F i, (UF F i).slope = (U i).slope)
    (hreg : ∀ i, ∀ a x, Tendsto (fun F => (UF F i).regular (d.words i).length a x) L
      (𝓝 ((U i).regular (d.words i).length a x))) :
    Tendsto (fun F => item5CenteredRow d h mask g (UF F) z) L
      (𝓝 (item5CenteredRow d h mask g U z)) := by
  have haxis (F : ι) (i : Fin (r + 1)) :
      (item5CenteredChild d mask (UF F i) i z).1 =
        (item5CenteredChild d mask (U i) i z).1 := by
    simp only [item5CenteredChild, hslope]
    split <;> simp
  have hchild (i : Fin (r + 1)) :
      Tendsto (fun F => (item5CenteredChild d mask (UF F i) i z).2) L
        (𝓝 (item5CenteredChild d mask (U i) i z).2) := by
    simp only [item5CenteredChild, hslope]
    split
    · split
      · exact hreg i _ _
      · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hwick (F : ι) :
      item5CenteredCovariance g (fun i => (item5CenteredChild d mask (UF F i) i z).1) z =
        item5CenteredCovariance g (fun i => (item5CenteredChild d mask (U i) i z).1) z :=
    congrArg (fun A => item5CenteredCovariance g A z) (funext (haxis F))
  simp only [item5CenteredRow, hwick]
  exact (tendsto_finsetProd Finset.univ fun i _ => hchild i).mul tendsto_const_nhds

namespace Item5UnmarkedFieldAddress

/-- The components of a complete Wick label must be among the prescribed
selections at their actual ordered subwords. -/
def ComponentsAllowed {n : ℕ} {e : SourceWord} (D : KernelChart) (j : ℕ)
    (i : Item5UnmarkedFieldAddress n e) : Prop :=
  ∀ k, i.2.2.2.2 k (Finset.mem_univ k) ∈ Item5CenteredState.selection D j (subword e i.2.1 k)

private theorem mem_window_iff {n : ℕ} {e : SourceWord} (D : KernelChart) (j : ℕ)
    (F : Item5Cutoff) (x : Fin n → Pt) (i : Item5UnmarkedFieldAddress n e) :
    i ∈ window D j (F.1.lattice j) x ↔
      i.1 ∈ ((F.1.lattice j).self n).disjSum ((F.1.lattice j).branch n) ∧
      i.2.2.2.1 ∈ (F.1.lattice j).internalAt
        (fun k : Fin i.1.datum.external => x (Fin.cast i.1.external_eq k)) i.1.datum.pairs ∧
      ComponentsAllowed D j i := by
  rcases i with ⟨d, o, h, z, c⟩
  simp only [window, Item5CenteredUnmarkedAddress.window, Finset.mem_sigma, Finset.mem_univ,
    true_and, ComponentsAllowed]
  refine and_congr_right fun _ => Finset.mem_product.trans (and_congr_right fun _ => ?_)
  exact Finset.mem_pi.trans ⟨fun hm k => hm k (Finset.mem_univ k), fun hm k _ => hm k⟩

/-- Cofinality selects every allowed complete address at positive retained
degree. Its component tuple and its Wick history are held fixed. -/
theorem eventually_mem_window_iff {n : ℕ} {e : SourceWord} (D : KernelChart) (j : ℕ)
    (x : Fin (n + 1) → Pt) (i : Item5UnmarkedFieldAddress (n + 1) e) :
    ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
      i ∈ window D j (F.1.lattice j) x ↔ ComponentsAllowed D j i := by
  let d := i.1
  let y := fun k : Fin d.datum.external => x (Fin.cast d.external_eq k)
  let k₀ := Fin.cast d.external_eq.symm (0 : Fin (n + 1))
  have hcent := tendsto_atTop.mp (Item5Cutoff.tendsto_centers_at j d.datum.pairs y k₀) {i.2.2.2.1}
  have hcolor : ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
      d ∈ ((F.1.lattice j).self (n + 1)).disjSum ((F.1.lattice j).branch (n + 1)) := by
    cases d with
    | inl c =>
      have h := tendsto_atTop.mp (Item5Cutoff.tendsto_self j (n + 1)) {c}
      exact h.mono fun F hF => Finset.inl_mem_disjSum.mpr (hF (Finset.mem_singleton_self c))
    | inr c =>
      have h := tendsto_atTop.mp (Item5Cutoff.tendsto_branch j (n + 1)) {c}
      exact h.mono fun F hF => Finset.inr_mem_disjSum.mpr (hF (Finset.mem_singleton_self c))
  filter_upwards [hcent, hcolor] with F hZ hK
  exact (mem_window_iff D j F x i).trans
    ⟨fun hi => hi.2.2, fun hi => ⟨hK, hZ (Finset.mem_singleton_self _), hi⟩⟩

/-- The moving finite field contraction converges to the signed sum on
all allowed complete labels. The dominated-convergence step uses the
majorant on actual selected rows at the common cutoff. -/
theorem tendsto_unalternated_of_dominated {D : KernelChart} {j n : ℕ}
    (VF : Item5Cutoff → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (e : SourceWord)
    (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    (hp : ∀ f k l y, Tendsto (fun F => (VF F).prepared H Γ f k l y) Item5Cutoff.exhaustion
      (𝓝 (V.prepared H Γ f k l y)))
    (ho : ∀ k l y, Tendsto (fun F => (VF F).ordinary.value k l y) Item5Cutoff.exhaustion
      (𝓝 (V.ordinary.value k l y)))
    (B : Item5UnmarkedFieldAddress (n + 1) e → ℝ) (hB : Summable B) (hB₀ : ∀ i, 0 ≤ B i)
    (hdom : ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion, ∀ i ∈ window D j (F.1.lattice j) x,
      ‖coefficient (VF F) H Γ g a x i‖ ≤ B i) :
    Tendsto (fun F => (VF F).unalternated H Γ (F.1.lattice j) g e (n + 1) a x)
      Item5Cutoff.exhaustion
      (𝓝 (∑' i : Item5UnmarkedFieldAddress (n + 1) e,
        if ComponentsAllowed D j i then coefficient V H Γ g a x i else 0)) := by
  let K (F : Item5Cutoff) := window (e := e) D j (F.1.lattice j) x
  have hrow (i : Item5UnmarkedFieldAddress (n + 1) e) :
      Tendsto (fun F => coefficient (VF F) H Γ g a x i) Item5Cutoff.exhaustion
        (𝓝 (coefficient V H Γ g a x i)) := by
    let d := i.1.datum
    let addr := i.2
    let l := fun k : Fin d.external => a (Fin.cast i.1.external_eq k)
    let y := fun k : Fin d.external => x (Fin.cast i.1.external_eq k)
    let U (W : Item5CenteredState D) (k : Fin (i.1.siblings + 1)) :=
      W.component H Γ (subword e addr.1 k) (addr.2.2.2 k (Finset.mem_univ k))
    have hW := tendsto_centeredRow_of_pointwise (L := Item5Cutoff.exhaustion)
      d.family addr.2.1 d.mask g.value (fun F => U (VF F)) (U V)
      (jetKernelOneStepOccurrences addr.2.2.1 l y)
      (fun F k => Item5CenteredState.component_slope_eq (VF F) V H Γ _ _)
      (fun k l y => Item5CenteredState.tendsto_component_regular_of_pointwise VF V H Γ hp ho _ _ _ l y)
    let c := (e.length.factorial : ℂ)⁻¹ * ((i.1.siblings + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * (∏ k, ((subword e addr.1 k).length.factorial : ℂ))
    exact (tendsto_const_nhds (x := c)).mul hW
  have hmasked (i : Item5UnmarkedFieldAddress (n + 1) e) :
      Tendsto (fun F => if i ∈ K F then coefficient (VF F) H Γ g a x i else 0)
        Item5Cutoff.exhaustion
        (𝓝 (if ComponentsAllowed D j i then coefficient V H Γ g a x i else 0)) := by
    by_cases hi : ComponentsAllowed D j i
    · rw [ite_eq_left hi]
      refine (hrow i).congr' ?_
      filter_upwards [eventually_mem_window_iff D j x i] with F hF
      rw [ite_eq_left (hF.mpr hi)]
    · rw [ite_eq_right hi]
      refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
      filter_upwards [eventually_mem_window_iff D j x i] with F hF
      rw [ite_eq_right (hi ∘ hF.mp)]
  have hbound : ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion, ∀ i,
      ‖(if i ∈ K F then coefficient (VF F) H Γ g a x i else 0)‖ ≤ B i := by
    filter_upwards [hdom] with F hF i
    by_cases hi : i ∈ K F
    · rw [ite_eq_left hi]
      exact hF i hi
    · simp only [ite_eq_right hi, norm_zero, hB₀ i]
  refine (tendsto_tsum_of_dominated_convergence hB hmasked hbound).congr fun F => ?_
  rw [← sum_window (e := e), sum_eq_tsum_indicator]
  apply tsum_congr
  intro i
  by_cases hi : i ∈ K F
  · rw [ite_eq_left hi]
    exact (Set.indicator_of_mem (show i ∈ (↑(K F) : Set _) from hi) _).symm
  · rw [ite_eq_right hi]
    exact (Set.indicator_of_notMem (show i ∉ (↑(K F) : Set _) from hi) _).symm

end Item5UnmarkedFieldAddress

end TiltedIsing.Impl.RG.Packet3
