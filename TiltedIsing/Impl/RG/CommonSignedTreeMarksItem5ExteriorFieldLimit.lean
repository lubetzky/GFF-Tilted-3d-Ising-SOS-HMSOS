-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExteriorProbeLimit

/-! # Moving fields with the original exterior restoration -/

public section

open Classical Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The signed limiting field at an arbitrary word uses the original
exterior probes on the complete centered production rows. On the empty
word those probes restore the chart character at each permutation. -/
@[expose] noncomputable def centeredFieldLimit (B : Item5PrimitivePrefix D) (j : ℕ)
    (s : Item5RemainderSlot) : ℂ :=
  let H : Hist j := fun i => B.history i.val
  let V := B.centeredProductionState j
  B.sourcePrepared j s.word s.degree s.legs s.positions +
    ∑ π : Equiv.Perm (Fin s.degree),
      let p := s.exteriorProbe D π
      p.weight * ∑' i : Item5UnmarkedFieldAddress p.slot.degree p.slot.word,
        if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
          Item5UnmarkedFieldAddress.coefficient V H (B.source j) (B.paired j)
            p.slot.legs p.slot.positions i else 0

/-- All finite exterior probes pass to the limit together with the
identity carry. The nonzero probes are controlled on the original
center cutoff at each complete Wick label. -/
theorem tendsto_untrimmed_of_cutoffMass_and_predecessorLimits
    (B : Item5PrimitivePrefix D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (s : Item5RemainderSlot) (hn : s.degree ≠ 0)
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j s (B.addressRemainder j)).cutoffMass F (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a x)))
    (hsource : ∀ f k a x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a x))) :
    let H : Hist j := fun i => B.history i.val
    Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).untrimmed H (B.source j)
      (F.1.lattice j) (B.paired j) s.word s.degree s.legs s.positions)
      Item5Cutoff.exhaustion (𝓝 (B.centeredFieldLimit j s)) := by
  classical
  intro H
  let V (F : Item5Cutoff) := B.centeredPrefix F.1 j
  let u (F : Item5Cutoff) := (V F).unalternated H (B.source j) (F.1.lattice j) (B.paired j)
  have hdeg (π : Equiv.Perm (Fin s.degree)) : (s.exteriorProbe D π).slot.degree = s.degree := by
    rcases s with ⟨e, n, a, x⟩
    cases e <;> cases n <;> rfl
  have hrow (π : Equiv.Perm (Fin s.degree)) :
      let p := s.exteriorProbe D π
      Tendsto (fun F => p.eval (u F)) Item5Cutoff.exhaustion
        (𝓝 (p.weight * ∑' i : Item5UnmarkedFieldAddress p.slot.degree p.slot.word,
          if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
            Item5UnmarkedFieldAddress.coefficient (B.centeredProductionState j) H (B.source j)
              (B.paired j) p.slot.legs p.slot.positions i else 0)) := by
    intro p
    by_cases hz : p.weight = 0
    · simpa only [Item5WeightedProbe.eval, hz, zero_mul] using (tendsto_const_nhds (x := (0 : ℂ)))
    · exact (tendsto_const_nhds (x := p.weight)).mul
        (B.tendsto_unalternatedExteriorProbe_of_cutoffMass_and_predecessorLimits
          hValid j s π hK hmass hz (fun h => hn ((hdeg π).symm.trans h)) hordinary hsource)
  have hcarry := B.tendsto_preparedInput_of_remainderLimits j hordinary hsource
    s.word s.degree s.legs s.positions
  apply (hcarry.add (tendsto_finsetSum Finset.univ (fun π _ => hrow π))).congr
  intro F
  rw [s.sum_exteriorProbe]
  rcases s with ⟨e, n, a, x⟩
  cases e <;> rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
