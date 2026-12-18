-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorSignedGrid

import TiltedIsing.Impl.Sector.FreeCentralSectorCycleLift
import TiltedIsing.Impl.RG.TorusFatTransformationLocality
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # The matching determinant sign is constant on winding parities -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge Equiv Equiv.Perm
open scoped BigOperators Classical

noncomputable section

private abbrev Cell (T : RGTorusShape) := HexCoord ⧸ rgPeriodLattice T.basis

private def cellPerm {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    Perm (Cell T) :=
  (rgBerezinCoordinateIndex T).permCongr (rgBerezinMatchingPermutation M)

private def offset {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) (q : Cell T) : HexCoord :=
  honeycombOffset (rgBerezinMatchingEdgeChoice M ((rgBerezinCoordinateIndex T).symm q)).2

private theorem cellPerm_apply {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (q : Cell T) :
    cellPerm M q = q + QuotientAddGroup.mk' (rgPeriodLattice T.basis) (offset M q) := by
  let e := rgBerezinCoordinateIndex T
  let a := rgBerezinMatchingEdgeChoice M (e.symm q)
  have ha : a.1.1.1 = q := by
    have hb := congrArg e (rgBerezinMatchingEdgeChoice_spec M (e.symm q)).2
    simpa [rgBerezinOrbitPair, rgBerezinBlackEndpoint, a, e] using hb
  change e (rgBerezinMatchingWhiteMap M (e.symm q)) = _
  change e (e.symm (rgBerezinWhiteEndpoint a).1) = _
  rw [e.apply_symm_apply]
  change (quotientNeighbor (rgPeriodLattice T.basis) a.1.1 a.2).1 =
    q + QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset a.2)
  simp only [quotientNeighbor, a.1.2, ite_true, ha]
  rfl

private theorem sum_offset_eq {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    (∑ q : Cell T, offset M q) =
      freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M) := by
  let e := rgBerezinCoordinateIndex T
  have hi : Function.Injective (rgBerezinMatchingEdgeChoice M) := by
    intro b b' h
    exact (rgBerezinMatchingEdgeChoice_spec M b).2.symm.trans
      ((congrArg (fun a => (rgBerezinOrbitPair a).1) h).trans
        (rgBerezinMatchingEdgeChoice_spec M b').2)
  calc
    _ = ∑ b, honeycombOffset (rgBerezinMatchingEdgeChoice M b).2 :=
      e.symm.sum_comp fun b => honeycombOffset (rgBerezinMatchingEdgeChoice M b).2
    _ = ∑ a ∈ M.1, honeycombOffset a.2 := by
      rw [← rgBerezinMatchingEdgeChoice_image M, Finset.sum_image hi.injOn]
    _ = _ := (freeSectorDisplacement_eq_sum M).symm

private theorem offset_zero_iff_fixed {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) (q : Cell T) :
    offset M q = 0 ↔ cellPerm M q = q := by
  rw [cellPerm_apply, add_eq_left]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    let r := (rgBerezinMatchingEdgeChoice M ((rgBerezinCoordinateIndex T).symm q)).2
    have hr : quotientNeighbor (rgPeriodLattice T.basis) (q, true) r =
        quotientNeighbor (rgPeriodLattice T.basis) (q, true) 2 := by
      apply Prod.ext
      · change q + QuotientAddGroup.mk' (rgPeriodLattice T.basis) (offset M q) = q + 0
        rw [h]
      · rfl
    have h' := hi (q, true) hr
    change honeycombOffset r = 0
    rw [h']
    rfl

private theorem offset_mem_steps {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    {q : Cell T} (hq : q ∈ (cellPerm M).support) :
    offset M q = (1, 0) ∨ offset M q = (0, -1) := by
  let r := (rgBerezinMatchingEdgeChoice M ((rgBerezinCoordinateIndex T).symm q)).2
  have hr : r ≠ 2 := by
    intro h
    apply mem_support.mp hq
    apply (offset_zero_iff_fixed M hi q).mp
    change honeycombOffset r = 0
    rw [h]
    rfl
  change honeycombOffset r = (1, 0) ∨ honeycombOffset r = (0, -1)
  have hstep (i : Fin 3) (hi' : i ≠ 2) :
      honeycombOffset i = (1, 0) ∨ honeycombOffset i = (0, -1) := by
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact (hi' rfl).elim
  exact hstep r hr

private theorem sum_offset_cycles {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    (∑ c ∈ (cellPerm M).cycleFactorsFinset, ∑ a ∈ c.support, offset M a) =
      freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M) := by
  let σ := cellPerm M
  have hp : (↑σ.cycleFactorsFinset : Set (Perm (Cell T))).PairwiseDisjoint support :=
    fun _ h₁ _ h₂ hne => (σ.cycleFactorsFinset_pairwise_disjoint h₁ h₂ hne).disjoint_support
  have hs : σ.cycleFactorsFinset.biUnion support = σ.support := by
    ext a
    rw [Finset.mem_biUnion, mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
  rw [← Finset.sum_biUnion hp, hs, ← sum_offset_eq]
  exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq =>
    (offset_zero_iff_fixed M hi q).mpr (notMem_support.mp hq)

private theorem support_card_eq_time {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    ((cellPerm M).support.card : ℤ) =
      freeSectorCycleTime (freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M)) := by
  rw [← sum_offset_eq, map_sum, ← Finset.sum_subset (Finset.subset_univ (cellPerm M).support)
    (fun q _ hq => by rw [(offset_zero_iff_fixed M hi q).mpr (notMem_support.mp hq), map_zero])]
  calc
    _ = ∑ _q ∈ (cellPerm M).support, (1 : ℤ) := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      rcases offset_mem_steps M hi hq with h | h <;> rw [h] <;> rfl

private def periodVector (B : RGPeriodBasis) (j k : ℤ) : HexCoord :=
  j • ((B.a, B.c) : HexCoord) + k • ((B.b, B.d) : HexCoord)

private theorem periodVector_mem (B : RGPeriodBasis) (j k : ℤ) :
    periodVector B j k ∈ rgPeriodLattice B := by
  have h₁ : ((B.a, B.c) : HexCoord) ∈ rgPeriodLattice B :=
    AddSubgroup.subset_closure ⟨(0 : Fin 2), by simp⟩
  have h₂ : ((B.b, B.d) : HexCoord) ∈ rgPeriodLattice B :=
    AddSubgroup.subset_closure ⟨(1 : Fin 2), by simp⟩
  exact (rgPeriodLattice B).add_mem (zsmul_mem h₁ j) (zsmul_mem h₂ k)

private theorem periodVector_coordinates (B : RGPeriodBasis) (j k : ℤ) :
    torusCutCoordinates B (realHex (periodVector B j k)) = realHex (j, k) := by
  apply Prod.ext
  · change B.i₁₁ * ((j * B.a + k * B.b : ℤ) : ℝ) +
      B.i₁₂ * ((j * B.c + k * B.d : ℤ) : ℝ) = (j : ℝ)
    push_cast
    linear_combination (j : ℝ) * B.right₁₁ + (k : ℝ) * B.right₁₂
  · change B.i₂₁ * ((j * B.a + k * B.b : ℤ) : ℝ) +
      B.i₂₂ * ((j * B.c + k * B.d : ℤ) : ℝ) = (k : ℝ)
    push_cast
    linear_combination (j : ℝ) * B.right₂₁ + (k : ℝ) * B.right₂₂

private theorem winding_even_iff_even_cycles {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    (Even (freeSectorMatchingWinding M).1 ∧ Even (freeSectorMatchingWinding M).2) ↔
      Even ((cellPerm M).cycleFactorsFinset.card : ℤ) := by
  let σ := cellPerm M
  let S := σ.cycleFactorsFinset
  let B := T.basis
  let q := QuotientAddGroup.mk' (rgPeriodLattice B)
  let p := freeSectorMatchingWinding M
  have hs := sum_offset_cycles M hi
  change (∑ c ∈ S, ∑ a ∈ c.support, offset M a) =
    freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M) at hs
  change (Even p.1 ∧ Even p.2) ↔ Even (S.card : ℤ)
  have hw := freeSectorMatchingWinding_spec M
  change torusCutCoordinates B (realHex (freeSectorDisplacement
    (rgTorusPerfectMatchingOrientationCounts M))) = realHex p at hw
  by_cases hS : S.Nonempty
  · have hlift (c : ↥S) : ∃ f : FreeSectorLiftedCycle q,
        f.period = ∑ a ∈ c.val.support, offset M a ∧ q f.period = 0 ∧
        (∀ t, q (freeSectorWalkPosition (f.column t) t) ∈ c.val.support) := by
      refine freeSector_exists_liftedCycle q (QuotientAddGroup.mk'_surjective _) _
        (mem_cycleFactorsFinset_iff.mp c.2).1 (offset M) ?_
      intro x hx
      refine ⟨offset_mem_steps M hi (mem_cycleFactorsFinset_support_le c.2 hx), ?_⟩
      rw [(mem_cycleFactorsFinset_iff.mp c.2).2 x hx, cellPerm_apply]
    choose f hfperiod hfzero hfsupport using hlift
    obtain ⟨c, hc⟩ := hS
    let g := f ⟨c, hc⟩
    have hconstant (c' : Perm (Cell T)) (hc' : c' ∈ S) :
        (∑ a ∈ c'.support, offset M a) = g.period := by
      rw [← hfperiod ⟨c', hc'⟩]
      by_cases he : c' = c
      · subst c'; rfl
      · refine (f ⟨c', hc'⟩).period_eq_of_disjoint g (hfzero _) (hfzero _) ?_
        intro t ht
        have hpair := (σ.cycleFactorsFinset_pairwise_disjoint hc' hc he).disjoint_support
        exact (Finset.disjoint_left.mp hpair) (hfsupport ⟨c', hc'⟩ t) (ht ▸ hfsupport _ t)
    rw [Finset.sum_congr rfl hconstant, Finset.sum_const] at hs
    obtain ⟨j, k, hcoordinates⟩ := rgPeriodCoordinates_integer B g.period
      ((QuotientAddGroup.eq_zero_iff _).mp (hfzero ⟨c, hc⟩))
    have hperiod : g.period = periodVector B j k := by
      have h₁ : B.i₁₁ * (g.period.1 : ℝ) + B.i₁₂ * (g.period.2 : ℝ) = j :=
        congrArg Prod.fst hcoordinates
      have h₂ : B.i₂₁ * (g.period.1 : ℝ) + B.i₂₂ * (g.period.2 : ℝ) = k :=
        congrArg Prod.snd hcoordinates
      apply Prod.ext
      · change g.period.1 = j * B.a + k * B.b
        exact_mod_cast (show (g.period.1 : ℝ) = j * (B.a : ℝ) + k * (B.b : ℝ) by
          linear_combination -(g.period.1 : ℝ) * B.left₁₁ - (g.period.2 : ℝ) * B.left₁₂ +
            (B.a : ℝ) * h₁ + (B.b : ℝ) * h₂)
      · change g.period.2 = j * B.c + k * B.d
        exact_mod_cast (show (g.period.2 : ℝ) = j * (B.c : ℝ) + k * (B.d : ℝ) by
          linear_combination -(g.period.1 : ℝ) * B.left₂₁ - (g.period.2 : ℝ) * B.left₂₂ +
            (B.c : ℝ) * h₁ + (B.d : ℝ) * h₂)
    have hhalf : ¬(Even j ∧ Even k) := by
      rintro ⟨hj, hk⟩
      obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp hj
      obtain ⟨v, hv⟩ := even_iff_exists_two_mul.mp hk
      let l := periodVector B u v
      have he : g.period = (2 : ℤ) • l := by
        rw [hperiod, hu, hv]
        apply Prod.ext
        · change (2 * u) * B.a + (2 * v) * B.b = 2 * (u * B.a + v * B.b)
          ring
        · change (2 * u) * B.c + (2 * v) * B.d = 2 * (u * B.c + v * B.d)
          ring
      have ht : g.width = 2 * freeSectorCycleTime l := by
        rw [← g.period_time, he, map_zsmul]
        rfl
      have hx : g.period.1 = 2 * l.1 := congrArg Prod.fst he
      have h := g.no_short_parallel_period l
        ((QuotientAddGroup.eq_zero_iff _).mpr (periodVector_mem B u v))
        (by have := g.width_pos; omega) (by rw [ht, hx]; ring)
      have := g.width_pos
      omega
    have hdisplacement : freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M) =
        periodVector B ((S.card : ℤ) * j) ((S.card : ℤ) * k) := by
      rw [← hs, hperiod]
      apply Prod.ext
      · change (S.card : ℤ) * (j * B.a + k * B.b) =
          (S.card : ℤ) * j * B.a + (S.card : ℤ) * k * B.b
        ring
      · change (S.card : ℤ) * (j * B.c + k * B.d) =
          (S.card : ℤ) * j * B.c + (S.card : ℤ) * k * B.d
        ring
    rw [hdisplacement, periodVector_coordinates] at hw
    have h₁ : (S.card : ℤ) * j = p.1 := by
      exact_mod_cast (show (((S.card : ℤ) * j : ℤ) : ℝ) = (p.1 : ℝ) from congrArg Prod.fst hw)
    have h₂ : (S.card : ℤ) * k = p.2 := by
      exact_mod_cast (show (((S.card : ℤ) * k : ℤ) : ℝ) = (p.2 : ℝ) from congrArg Prod.snd hw)
    rw [← h₁, ← h₂, Int.even_iff, Int.even_iff, Int.even_iff,
      Int.mul_emod (S.card : ℤ) j 2, Int.mul_emod (S.card : ℤ) k 2]
    rw [Int.even_iff, Int.even_iff] at hhalf
    have hj := Int.emod_nonneg j (by decide : (2 : ℤ) ≠ 0)
    have hj' := Int.emod_lt_of_pos j (by decide : (0 : ℤ) < 2)
    have hk := Int.emod_nonneg k (by decide : (2 : ℤ) ≠ 0)
    have hk' := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
    have hcases := show j % 2 = 0 ∨ j % 2 = 1 by omega
    have hcases' := show k % 2 = 0 ∨ k % 2 = 1 by omega
    rcases hcases with hj | hj <;> rcases hcases' with hk | hk
    · exact (hhalf ⟨hj, hk⟩).elim
    · simp [hj, hk]
    · simp [hj, hk]
    · simp [hj, hk]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [he, Finset.sum_empty] at hs
    rw [← hs] at hw
    have hp : realHex p = 0 := by simpa [torusCutCoordinates, realHex] using hw.symm
    have h₁ : p.1 = 0 := by
      exact_mod_cast (show (p.1 : ℝ) = 0 from congrArg Prod.fst hp)
    have h₂ : p.2 = 0 := by
      exact_mod_cast (show (p.2 : ℝ) = 0 from congrArg Prod.snd hp)
    simp [he, h₁, h₂]

private theorem support_card_same_parity {T : RGTorusShape}
    (M N : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (h₁ : Even ((freeSectorMatchingWinding M).1 - (freeSectorMatchingWinding N).1))
    (h₂ : Even ((freeSectorMatchingWinding M).2 - (freeSectorMatchingWinding N).2)) :
    Even ((cellPerm M).support.card - ((cellPerm N).support.card : ℤ)) := by
  rw [support_card_eq_time M hi, support_card_eq_time N hi,
    freeSectorMatchingWinding_displacement, freeSectorMatchingWinding_displacement]
  simp only [map_add, map_zsmul]
  change Even (_ * _ + _ * _ - (_ * _ + _ * _))
  rw [show (freeSectorMatchingWinding M).1 * freeSectorCycleTime (T.basis.a, T.basis.c) +
      (freeSectorMatchingWinding M).2 * freeSectorCycleTime (T.basis.b, T.basis.d) -
      ((freeSectorMatchingWinding N).1 * freeSectorCycleTime (T.basis.a, T.basis.c) +
        (freeSectorMatchingWinding N).2 * freeSectorCycleTime (T.basis.b, T.basis.d)) =
      ((freeSectorMatchingWinding M).1 - (freeSectorMatchingWinding N).1) *
        freeSectorCycleTime (T.basis.a, T.basis.c) +
      ((freeSectorMatchingWinding M).2 - (freeSectorMatchingWinding N).2) *
        freeSectorCycleTime (T.basis.b, T.basis.d) by ring]
  exact (h₁.mul_right _).add (h₂.mul_right _)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Any two labelled torus matchings with
the same winding modulo two have the same determinant sign. The distinct
neighbour hypothesis follows uniformly at large scale from bounded shape.
Simple monotone cycles have a common period that is indivisible by two.
Thus the parity of the number of cycles is read off from the total winding. -/
theorem freeSectorMatchingSign_eq_of_evenWinding {T : RGTorusShape}
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (M N : RGTorusPerfectEdgeMatching T)
    (h₁ : Even ((freeSectorMatchingWinding M).1 - (freeSectorMatchingWinding N).1))
    (h₂ : Even ((freeSectorMatchingWinding M).2 - (freeSectorMatchingWinding N).2)) :
    rgBerezinMatchingSign M = rgBerezinMatchingSign N := by
  have hc : Even ((cellPerm M).cycleFactorsFinset.card : ℤ) ↔
      Even ((cellPerm N).cycleFactorsFinset.card : ℤ) := by
    rw [← winding_even_iff_even_cycles M hi, ← winding_even_iff_even_cycles N hi]
    simp only [Int.even_iff] at h₁ h₂ ⊢
    omega
  have ht := support_card_same_parity M N hi h₁ h₂
  have he : Even ((cellPerm M).cycleType.sum + (cellPerm M).cycleType.card) ↔
      Even ((cellPerm N).cycleType.sum + (cellPerm N).cycleType.card) := by
    rw [sum_cycleType, sum_cycleType, cycleType_def, cycleType_def,
      Multiset.card_map, Multiset.card_map]
    change Even ((cellPerm M).support.card + (cellPerm M).cycleFactorsFinset.card) ↔
      Even ((cellPerm N).support.card + (cellPerm N).cycleFactorsFinset.card)
    simp only [Int.even_iff] at ht hc
    simp only [Nat.even_iff]
    omega
  have hsign : sign (cellPerm M) = sign (cellPerm N) := by
    rw [sign_of_cycleType, sign_of_cycleType]
    by_cases hp : Even ((cellPerm M).cycleType.sum + (cellPerm M).cycleType.card)
    · rw [hp.neg_one_pow, (he.mp hp).neg_one_pow]
    · rw [(Nat.not_even_iff_odd.mp hp).neg_one_pow,
        (Nat.not_even_iff_odd.mp (mt he.mpr hp)).neg_one_pow]
  unfold cellPerm at hsign
  rw [sign_permCongr, sign_permCongr] at hsign
  simp [rgBerezinMatchingSign, hsign]

end

end TiltedIsing.Impl.RG

end
