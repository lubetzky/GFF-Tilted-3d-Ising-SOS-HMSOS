-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestCurrent

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchOccurrenceMass

/-! # A uniform majorant on the actual inherited request coordinates -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5RemainderSlot (trimOccurrenceMass)

private theorem majorant_of_moved_embedding {P I : Type} {J : Pt → Type}
    (move : ∀ u, I ≃ J u) (embed : ∀ u, P ↪ J u) (base : P ↪ I)
    (row : ∀ u, J u → ENNReal) (B : P → ENNReal)
    (hmove : ∀ u a, move u (base a) = embed u a)
    (hB : ∀ u a, row u (embed u a) ≤ B a)
    (hzero : ∀ u a, a ∉ Set.range (embed u) → row u a = 0) :
    ∃ C : I → ENNReal, (∀ u a, row u (move u a) ≤ C a) ∧
      (∑' a, C a) = ∑' a, B a := by
  let C : I → ENNReal := Function.extend base B (fun _ => 0)
  have hC a : C (base a) = B a := base.injective.extend_apply _ _ _
  have hz (a : I) (ha : a ∉ Set.range base) : C a = 0 :=
    Function.extend_apply' B (fun _ => 0) a ha
  have hsupport : Function.support C ⊆ Set.range base := fun a ha => by
    by_contra h
    exact ha (hz a h)
  have hsum : (∑' a : I, C a) = ∑' a : P, C (base a) :=
    (base.injective.tsum_eq hsupport).symm
  refine ⟨C, ?_, hsum.trans (tsum_congr hC)⟩
  intro u a
  by_cases ha : a ∈ Set.range base
  · obtain ⟨a, rfl⟩ := ha
    rw [hmove, hC]
    exact hB u a
  · have hr : move u a ∉ Set.range (embed u) := by
      rintro ⟨i, hi⟩
      exact ha ⟨i, (move u).injective ((hmove u i).trans hi)⟩
    rw [hzero _ _ hr, hz _ ha]

/-- A predecessor majorant pulls back to the actual zero-anchor
inherited request. Its mass is the slice at this allocation, so the
ordered allocation still has to be counted only once. -/
theorem rootedRequest_inheritedSource_envelope_of_predecessor
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    {o f : ℕ} (ho : (item5AllocationSlots v.2.1 k).length = o + 1)
    (hf : (d.family.words k).length = f + 2)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport.marked X Y j
    let p := item5BranchChildSourceSlot d.family pivot v.2.1 k ho hf (v.2.2.2.2.1 k)
    let y u := item5BranchChildSourceAnchor v.2.1 k ho (v.2.2.2.2.1 k).2
      (item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 k)
    let R u := rootedRequest X Y j d pivot v u k
    let I (u : Pt) := Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
      A (R u).1 (R u).2
    let H : Hist j := fun i => X.history i.val
    let N := ‖(1 + KernelChart.z H)⁻¹ ^ ((f + 2) / 2)‖ₑ
    ∀ (B : (Σ z : Item5RelativeSourceSlot o, (A (z.atAnchor 0)).Ix) → ENNReal),
      (∀ u a, item5RelativeOccurrenceRow A (T o) F w κ b s t u a ≤ B a) →
      ∃ C : (I 0).Ix → ENNReal,
        (∀ u a, trimOccurrenceMass (I u) F w (p.weight κ b s t (y u))
          (rootedRequestEquiv X Y j d pivot v u k a) ≤ C a) ∧
        (∑' a, C a) = N * ∑' i : (A (p.atAnchor 0)).Ix, B ⟨p, i⟩ := by
  intro A T p y R I H N B hB
  obtain ⟨embed, hmove, hmass⟩ :=
    rootedRequest_inheritedSource_embed_of_current X Y j d pivot v k hk hh hΓ ho hf
  let row u := trimOccurrenceMass (I u) F w (p.weight κ b s t (y u))
  let major (i : (A (p.atAnchor 0)).Ix) := N * B ⟨p, i⟩
  have hrow (u : Pt) (i : (A (p.atAnchor 0)).Ix) : row u (embed u i) ≤ major i := by
    let q := item5RootedBranchChildRequest d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 k
    let E := item5RootedBranchInheritedSourceEquiv d.family pivot v.2.1 k ho hf A T u
      v.2.2.2.2.1 v.2.2.2.2.2
    let ζ := if v.2.2.2.1.1 k = .regular ∧ d.mask k q.legs then
      (1 + KernelChart.z H)⁻¹ ^ (q.degree / 2) else 0
    have hm : row u (embed u i) = ‖ζ‖ₑ *
        trimOccurrenceMass (A q) F w (p.weight κ b s t (y u)) (E i) :=
      (hmass u F w (p.weight κ b s t (y u))).1 i
    have he := item5RootedBranchInheritedSourceEquiv_mass_eq d.family pivot v.2.1 k ho hf A T
      u v.2.2.2.2.1 v.2.2.2.2.2 F w κ b s t i
    have hN : ‖ζ‖ₑ ≤ N := by
      unfold ζ
      split
      · exact (congrArg (fun n : ℕ => ‖(1 + KernelChart.z H)⁻¹ ^ (n / 2)‖ₑ) hf).le
      · rw [enorm_zero]
        exact zero_le
    rw [hm, he]
    exact mul_le_mul' hN (hB (y u) ⟨p, i⟩)
  have hz u i (hi : i ∉ Set.range (embed u)) : row u i = 0 :=
    (hmass u F w (p.weight κ b s t (y u))).2 i hi
  obtain ⟨C, hC, hsum⟩ := majorant_of_moved_embedding
    (fun u => rootedRequestEquiv X Y j d pivot v u k) embed (embed 0) row major hmove hrow hz
  exact ⟨C, hC, hsum.trans ENNReal.tsum_mul_left⟩

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
