-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExteriorProbeLimit

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingWickField

/-! # Absolute summability on the original exterior probes -/

public section

open Classical Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem Item5UnmarkedFieldAddress.tendsto_coefficient_of_pointwise
    {D : KernelChart} {j n : ℕ} {e : SourceWord}
    (VF : Item5Cutoff → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hp : ∀ f k l y, Tendsto (fun F => (VF F).prepared H Γ f k l y) Item5Cutoff.exhaustion
      (𝓝 (V.prepared H Γ f k l y)))
    (ho : ∀ k l y, Tendsto (fun F => (VF F).ordinary.value k l y) Item5Cutoff.exhaustion
      (𝓝 (V.ordinary.value k l y)))
    (i : Item5UnmarkedFieldAddress n e) :
    Tendsto (fun F => Item5UnmarkedFieldAddress.coefficient (VF F) H Γ g a x i)
      Item5Cutoff.exhaustion (𝓝 (Item5UnmarkedFieldAddress.coefficient V H Γ g a x i)) := by
  let d := i.1.datum
  let addr := i.2
  let l := fun k : Fin d.external => a (Fin.cast i.1.external_eq k)
  let y := fun k : Fin d.external => x (Fin.cast i.1.external_eq k)
  let U (W : Item5CenteredState D) (k : Fin (i.1.siblings + 1)) :=
    W.component H Γ (subword e addr.1 k) (addr.2.2.2 k (Finset.mem_univ k))
  have hrow := tendsto_centeredRow_of_pointwise (L := Item5Cutoff.exhaustion)
    d.family addr.2.1 d.mask g.value (fun F => U (VF F)) (U V)
    (jetKernelOneStepOccurrences addr.2.2.1 l y)
    (fun F k => Item5CenteredState.component_slope_eq (VF F) V H Γ _ _)
    (fun k l y => Item5CenteredState.tendsto_component_regular_of_pointwise VF V H Γ hp ho _ _ _ l y)
  let c := (e.length.factorial : ℂ)⁻¹ * ((i.1.siblings + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization d.family * (∏ k, ((subword e addr.1 k).length.factorial : ℂ))
  exact (tendsto_const_nhds (x := c)).mul hrow

private theorem Item5UnmarkedFieldAddress.summable_of_movingMajorant
    {D : KernelChart} {j n : ℕ} {e : SourceWord}
    (VF : Item5Cutoff → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    (hp : ∀ f k l y, Tendsto (fun F => (VF F).prepared H Γ f k l y) Item5Cutoff.exhaustion
      (𝓝 (V.prepared H Γ f k l y)))
    (ho : ∀ k l y, Tendsto (fun F => (VF F).ordinary.value k l y) Item5Cutoff.exhaustion
      (𝓝 (V.ordinary.value k l y)))
    (M : Item5UnmarkedFieldAddress (n + 1) e → ℝ) (hM : Summable M) (hM₀ : ∀ i, 0 ≤ M i)
    (hdom : ∀ F : Item5Cutoff, ∀ i ∈ Item5UnmarkedFieldAddress.window D j (F.1.lattice j) x,
      ‖Item5UnmarkedFieldAddress.coefficient (VF F) H Γ g a x i‖ ≤ M i) :
    Summable (fun i : Item5UnmarkedFieldAddress (n + 1) e =>
      if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
        Item5UnmarkedFieldAddress.coefficient V H Γ g a x i else 0) := by
  letI := Item5Cutoff.exhaustion_neBot
  apply Summable.of_norm_bounded hM
  intro i
  by_cases hi : Item5UnmarkedFieldAddress.ComponentsAllowed D j i
  · rw [ite_eq_left hi]
    apply le_of_tendsto (Item5UnmarkedFieldAddress.tendsto_coefficient_of_pointwise VF V H Γ g a x hp ho i).norm
    filter_upwards [Item5UnmarkedFieldAddress.eventually_mem_window_iff D j x i] with F hF
    exact hdom F i (hF.mpr hi)
  · rw [ite_eq_right hi, norm_zero]
    exact hM₀ i

/-- The original field cutoff bounds the complete limiting series
absolutely at every exterior probe with nonzero weight. -/
theorem Item5PrimitivePrefix.summable_exteriorProbe_of_cutoffMass_and_predecessorLimits
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (s : Item5RemainderSlot) (π : Equiv.Perm (Fin s.degree))
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j s (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1) ≤ K)
    (hw : (s.exteriorProbe D π).weight ≠ 0)
    (hn : (s.exteriorProbe D π).slot.degree ≠ 0)
    (ho : ∀ k a x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a x)))
    (hs : ∀ f k a x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a x))) :
    let p := s.exteriorProbe D π
    let H : Hist j := fun i => B.history i.val
    let V := B.centeredProductionState j
    Summable (fun i : Item5UnmarkedFieldAddress p.slot.degree p.slot.word =>
      if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
        Item5UnmarkedFieldAddress.coefficient V H (B.source j) (B.paired j)
          p.slot.legs p.slot.positions i else 0) := by
  intro p H V
  obtain ⟨M, hM, hM₀, hdom⟩ := B.exists_exteriorProbeMajorant_of_cutoffMass hValid j s π hK hmass hw
  let VF (F : Item5Cutoff) := B.centeredPrefix F.1 j
  have hp (f k a x) : Tendsto (fun F => (VF F).prepared H (B.source j) f k a x)
      Item5Cutoff.exhaustion (𝓝 (V.prepared H (B.source j) f k a x)) := by
    rw [show V.prepared H (B.source j) = B.sourcePrepared j from B.centeredProductionState_prepared j]
    exact B.tendsto_preparedInput_of_remainderLimits j ho hs f k a x
  have h (q : Item5RemainderSlot) (hq : q.degree ≠ 0)
      (N : Item5UnmarkedFieldAddress q.degree q.word → ℝ)
      (hN : Summable N) (hN₀ : ∀ i, 0 ≤ N i)
      (hbound : ∀ F : Item5Cutoff,
        ∀ i ∈ Item5UnmarkedFieldAddress.window D j (F.1.lattice j) q.positions,
          ‖Item5UnmarkedFieldAddress.coefficient (VF F) H (B.source j) (B.paired j)
            q.legs q.positions i‖ ≤ N i) :
      Summable (fun i : Item5UnmarkedFieldAddress q.degree q.word =>
        if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
          Item5UnmarkedFieldAddress.coefficient V H (B.source j) (B.paired j)
            q.legs q.positions i else 0) := by
    rcases q with ⟨e, k, a, x⟩
    cases k with
    | zero => exact (hq rfl).elim
    | succ k =>
      exact Item5UnmarkedFieldAddress.summable_of_movingMajorant VF V H (B.source j)
        (B.paired j) a x hp ho N hN hN₀ hbound
  exact h p.slot hn M hM hM₀ hdom

end TiltedIsing.Impl.RG.Packet3
