-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingWickField
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchColorLimit

/-! # Centered production limits at a selected exterior probe -/

public section

open Classical Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Every nonzero exterior probe inherits a summable majorant for all of
its complete field rows from the original occurrence cutoff. The probe
chooses the ordinary or sourced center positions through the same
interface, and its single weight is the only factor removed. -/
theorem exists_exteriorProbeMajorant_of_cutoffMass
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (s : Item5RemainderSlot) (π : Equiv.Perm (Fin s.degree))
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j s (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1) ≤ K)
    (hw : (s.exteriorProbe D π).weight ≠ 0) :
    let p := s.exteriorProbe D π
    let I := Item5UnmarkedFieldAddress p.slot.degree p.slot.word
    ∃ M : I → ℝ, Summable M ∧ (∀ i, 0 ≤ M i) ∧ ∀ F : Item5Cutoff,
      ∀ i ∈ Item5UnmarkedFieldAddress.window D j (F.1.lattice j) p.slot.positions,
        ‖Item5UnmarkedFieldAddress.coefficient (B.centeredPrefix F.1 j)
          (fun k : Fin (j + 1) => B.history k.val) (B.source j) (B.paired j)
          p.slot.legs p.slot.positions i‖ ≤ M i := by
  classical
  intro p I
  let H : Hist j := fun i => B.history i.val
  let W (F : Item5Cutoff) : Finset I :=
    Item5UnmarkedFieldAddress.window D j (F.1.lattice j) p.slot.positions
  let child (i : I) := i.2.addressChildren (D := D) H (B.source j) i.1.datum.mask
    (B.paired j).value (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
    (fun l => p.slot.positions (Fin.cast i.1.external_eq l)) (B.addressRemainder j)
  let A (i : I) := Item5AddressFamily.bind (fun F => if i ∈ W F then {()} else ∅)
    (fun (_ : Unit) => child i)
  let w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal := fun _ _ _ => 1
  let c := ‖p.weight‖ₑ
  have hc : c ≠ 0 := enorm_ne_zero.mpr hw
  have hc' : c ≠ ⊤ := enorm_ne_top
  have hA (i : I) : (A i).Nested := by
    unfold A
    apply Item5AddressFamily.nested_bind
    · intro F G hFG
      by_cases hi : i ∈ W F
      · have h := Item5UnmarkedFieldAddress.window_subset (e := p.slot.word) (hFG.1 j) D j p.slot.positions
        rw [ite_eq_left hi, ite_eq_left (h hi)]
      · rw [ite_eq_right hi]
        exact Finset.empty_subset _
    · intro _
      exact i.2.nested_addressChildren (D := D) _ _ _ _ _ _ (B.nested_addressRemainder j)
  have hmajor (F : Item5Cutoff) :
      (∑' i, (A i).cutoffMass F w) ≤ c⁻¹ * K := by
    have hterm :
        c * (∑ i ∈ W F, (child i).cutoffMass F w) ≤
          (B.addressFieldRows j s (B.addressRemainder j)).cutoffMass F w := by
      let mass (ρ : Equiv.Perm (Fin s.degree)) : ENNReal :=
        let q := s.exteriorProbe D ρ
        ‖q.weight‖ₑ * ∑ i ∈ Item5UnmarkedFieldAddress.window (e := q.slot.word)
          D j (F.1.lattice j) q.slot.positions,
          (i.2.addressChildren (D := D) H (B.source j) i.1.datum.mask (B.paired j).value
            (fun l => q.slot.legs (Fin.cast i.1.external_eq l))
            (fun l => q.slot.positions (Fin.cast i.1.external_eq l))
            (B.addressRemainder j)).cutoffMass F w
      unfold addressFieldRows
      simp only [Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale]
      change mass π ≤ ∑ ρ, mass ρ
      exact Finset.single_le_sum (f := mass) (fun _ _ => zero_le) (Finset.mem_univ π)
    have hd (i : I) : (A i).cutoffMass F w =
        if i ∈ W F then (child i).cutoffMass F w else 0 := by
      simp only [A, Item5AddressFamily.cutoffMass_bind]
      split_ifs <;> simp
    simp_rw [hd]
    rw [tsum_eq_sum (s := W F)]
    · have hsum : (∑ i ∈ W F, if i ∈ W F then (child i).cutoffMass F w else 0) =
          ∑ i ∈ W F, (child i).cutoffMass F w :=
        Finset.sum_congr rfl (fun _ hi => ite_eq_left hi)
      rw [hsum]
      have h := mul_le_mul_right (hterm.trans (hmass F)) c⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul] at h
    · intro i hi
      exact ite_eq_right hi
  have hfinite : c⁻¹ * K < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc)) hK
  have hf (F : Item5Cutoff) :
      (∑' i, (1 : ENNReal) * ∑ a ∈ (A i).select F, ‖(A i).coefficient a‖ₑ) ≤ c⁻¹ * K := by
    simpa only [Item5AddressFamily.cutoffMass, w, one_mul, mul_one] using hmajor F
  obtain ⟨hcap, hbound, _⟩ := Item5AddressFamily.supportedMass_le_of_bounded_cutoffs
    A hA (fun _ => 1) (c⁻¹ * K) hf
  let M (i : I) := ∑' a : (A i).Supported, ‖(A i).coefficient a.val‖ₑ
  have hM : (∑' i, M i) < ⊤ := by simpa only [M, one_mul] using hcap.trans_lt hfinite
  refine ⟨fun i => (M i).toReal, ENNReal.summable_toReal hM.ne,
    fun _ => ENNReal.toReal_nonneg, fun F i hi => ?_⟩
  let V := B.centeredPrefix F.1 j
  let earlier (t : Item5RemainderSlot) := (B.addressRemainder j t).restrict F
  have he (t : Item5RemainderSlot) : (earlier t).value = t.read V := by
    unfold earlier V
    rw [B.restrict_addressRemainder hValid, B.value_expandRemainder F.1 hValid]
  have hv : ((A i).restrict F).value =
      Item5UnmarkedFieldAddress.coefficient V H (B.source j) (B.paired j) p.slot.legs p.slot.positions i := by
    simp only [A, Item5AddressFamily.restrict_bind, Item5FiniteExpansion.value_bind]
    rw [ite_eq_left hi, Finset.sum_singleton]
    unfold child
    rw [i.2.restrict_addressChildren]
    exact i.2.value_expandChildren V H (B.source j) _ _ _ _ earlier he
  have h := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hM.ne i) (hbound F i)
  simpa only [M, hv, toReal_enorm] using h

/-- The same nonzero probe converges to the signed all-label centered
production series. This keeps the complete sine row intact, and requires
only the predecessor coefficient limits and the bound on the original
field occurrences. -/
theorem tendsto_unalternatedExteriorProbe_of_cutoffMass_and_predecessorLimits
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (s : Item5RemainderSlot) (π : Equiv.Perm (Fin s.degree))
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j s (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1) ≤ K)
    (hw : (s.exteriorProbe D π).weight ≠ 0)
    (hn : (s.exteriorProbe D π).slot.degree ≠ 0)
    (hordinary : ∀ k a x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a x)))
    (hsource : ∀ f k a x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a x))) :
    let p := s.exteriorProbe D π
    let H : Hist j := fun i => B.history i.val
    let V := B.centeredProductionState j
    Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).unalternated H (B.source j)
      (F.1.lattice j) (B.paired j) p.slot.word p.slot.degree p.slot.legs p.slot.positions)
      Item5Cutoff.exhaustion
      (𝓝 (∑' i : Item5UnmarkedFieldAddress p.slot.degree p.slot.word,
        if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
          Item5UnmarkedFieldAddress.coefficient V H (B.source j) (B.paired j)
            p.slot.legs p.slot.positions i else 0)) := by
  classical
  intro p H V
  obtain ⟨M, hM, hM₀, hdom⟩ := B.exists_exteriorProbeMajorant_of_cutoffMass hValid j s π hK hmass hw
  have hp (e k a x) : Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).prepared H (B.source j) e k a x)
      Item5Cutoff.exhaustion (𝓝 (V.prepared H (B.source j) e k a x)) := by
    rw [show V.prepared H (B.source j) = B.sourcePrepared j from B.centeredProductionState_prepared j]
    exact B.tendsto_preparedInput_of_remainderLimits j hordinary hsource e k a x
  have ho (k a x) : Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a x)
      Item5Cutoff.exhaustion (𝓝 (V.ordinary.value k a x)) := hordinary k a x
  have hlimit (q : Item5RemainderSlot) (hq : q.degree ≠ 0)
      (N : Item5UnmarkedFieldAddress q.degree q.word → ℝ) (hN : Summable N)
      (hN₀ : ∀ i, 0 ≤ N i)
      (hbound : ∀ F : Item5Cutoff,
        ∀ i ∈ Item5UnmarkedFieldAddress.window D j (F.1.lattice j) q.positions,
          ‖Item5UnmarkedFieldAddress.coefficient (B.centeredPrefix F.1 j)
            H (B.source j) (B.paired j) q.legs q.positions i‖ ≤ N i) :
      Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).unalternated H (B.source j)
        (F.1.lattice j) (B.paired j) q.word q.degree q.legs q.positions) Item5Cutoff.exhaustion
        (𝓝 (∑' i : Item5UnmarkedFieldAddress q.degree q.word,
          if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
            Item5UnmarkedFieldAddress.coefficient V H (B.source j) (B.paired j)
              q.legs q.positions i else 0)) := by
    rcases q with ⟨e, n, a, x⟩
    cases n with
    | zero => exact (hq rfl).elim
    | succ n =>
      exact Item5UnmarkedFieldAddress.tendsto_unalternated_of_dominated
        (fun F => B.centeredPrefix F.1 j) V H (B.source j) (B.paired j) e a x
        hp ho N hN hN₀ (Eventually.of_forall hbound)
  exact hlimit p.slot hn M hM hM₀ hdom

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
