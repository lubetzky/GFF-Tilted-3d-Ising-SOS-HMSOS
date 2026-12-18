-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryArityRows

/-! # Complete placements on a pinned ordinary branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The external pin together with the full internal placement is
equivalent to a complete labelled word with the same occurrence pinned. -/
def item5OrdinaryBranchPlacement (q n : ℕ) (p : Fin n) :
    ((Fin (q + q) → JetLeg × Pt) × ((Fin n → JetLeg) × {x : Fin n → Pt // x p = 0})) ≃
      {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) p)).2 = 0} where
  toFun v := ⟨jetKernelOneStepOccurrences v.1 v.2.1 v.2.2.val, by
    simpa only [jetKernelOneStepOccurrences, Fin.append_right] using v.2.2.property⟩
  invFun z := (z.val ∘ Fin.castAdd n,
    (Prod.fst ∘ z.val ∘ Fin.natAdd (q + q), ⟨Prod.snd ∘ z.val ∘ Fin.natAdd (q + q), z.property⟩))
  left_inv := by
    rintro ⟨z, l, x⟩
    apply Prod.ext
    · funext i
      simp only [jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply]
    · apply Prod.ext
      · funext i
        simp only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply]
      · apply Subtype.ext
        funext i
        simp only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply]
  right_inv := by
    intro z
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply]
    · simp only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply]

private theorem item5OrdinaryBranchPlacement_tsum (q n : ℕ) (p : Fin n)
    (f : (Fin (q + q) → JetLeg × Pt) → (Fin n → JetLeg) → (Fin n → Pt) → ENNReal) :
    (∑' l, ∑' x : {x : Fin n → Pt // x p = 0}, ∑' z, f z l x.val) =
      ∑' v : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) p)).2 = 0},
        f (v.val ∘ Fin.castAdd n) (Prod.fst ∘ v.val ∘ Fin.natAdd (q + q))
          (Prod.snd ∘ v.val ∘ Fin.natAdd (q + q)) := by
  let e := item5OrdinaryBranchPlacement q n p
  rw [← e.tsum_eq]
  change _ = ∑' v : (Fin (q + q) → JetLeg × Pt) ×
    ((Fin n → JetLeg) × {x : Fin n → Pt // x p = 0}), f (e.symm (e v)).1
      (e.symm (e v)).2.1 (e.symm (e v)).2.2.val
  simp only [Equiv.symm_apply_apply]
  rw [ENNReal.tsum_prod']
  calc
    _ = ∑' l, ∑' z, ∑' x : {x : Fin n → Pt // x p = 0}, f z l x.val :=
      tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' z, ∑' l, ∑' x : {x : Fin n → Pt // x p = 0}, f z l x.val := ENNReal.tsum_comm
    _ = _ := tsum_congr fun z =>
      (ENNReal.tsum_prod' (f := fun u : (Fin n → JetLeg) × {x : Fin n → Pt // x p = 0} =>
        f z u.1 u.2.val)).symm

/-- The center cutoff can be enlarged to the complete placements
after the absolute row is formed. A marked child remains selected,
so this introduces no covariance births in the inherited branch. -/
theorem Item5CenteredAddress.sum_ordinary_branch_le_completePlacement
    {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (H H' : Hist j) (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (k : Fin (r + 1)) → (Fin (a.words k).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (p : Fin n)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (Z : (Fin n → Pt) → Finset (Fin (q + q) → JetLeg × Pt))
    (S : SourceWord → Finset Item5InputComponent)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (W : (Fin n → JetLeg) → (Fin n → Pt) → ENNReal) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredAddress a []) :=
      (v.addressChildren (D := D) H H' Γ Γ' mask g g l x old new marked).cutoffMass F w
    (∑' l, ∑' x : {x : Fin n → Pt // x p = 0},
      W l x.val * ∑ v ∈ Item5CenteredAddress.window (Z x.val) S, A l x.val v) ≤
      ∑ h : ChannelIx a, ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 1) => S []), ∑ i : Fin (r + 1),
        ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) p)).2 = 0},
          let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
          let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
          W l x * A l x ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c, .inl i⟩ := by
  intro w A
  let B (h : ChannelIx a) (c : (k : Fin (r + 1)) → k ∈ Finset.univ → Item5InputComponent)
      (i : Fin (r + 1)) (z : Fin (q + q) → JetLeg × Pt)
      (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    W l x * A l x ⟨fun k => k.elim0, h, z, c, .inl i⟩
  calc
    _ ≤ ∑' l, ∑' x : {x : Fin n → Pt // x p = 0},
        ∑ h, ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 1) => S []), ∑ i : Fin (r + 1),
          ∑' z, B h c i z l x.val := by
      apply ENNReal.tsum_le_tsum
      intro l
      apply ENNReal.tsum_le_tsum
      intro x
      rw [sum_cutoffMass_ordinary_inheritedBranch_eq H H' hh Γ Γ' mask g l x.val old new marked
        (Z x.val) S F τ keep, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro h _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro c _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun i _ => ENNReal.sum_le_tsum (Z x.val))
    _ = _ := by
      simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro i _
      exact item5OrdinaryBranchPlacement_tsum q n p (B h c i)

end TiltedIsing.Impl.RG.Packet3
