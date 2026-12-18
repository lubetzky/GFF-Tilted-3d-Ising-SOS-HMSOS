-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchBound
public import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchSelection
public import TiltedIsing.Impl.RG.TorusFirstTreesOccurrencePatchIdentification
import Mathlib.Tactic

/-! # Three-direction stencil of the actual torus fat column

The column acts on the original black values. An active patch retains
the incoming orientations in that patch. The identity block retains
one black value. The resulting uniform three-term bound is used for
exceptional columns (Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section
namespace TiltedIsing.Impl.RG

open Classical Lozenge Dimers
open scoped BigOperators

/-- Incoming black neighbor of a white quotient vertex in one orientation. -/
@[expose] def torusFirstTreesIncomingBlack {T : RGTorusShape}
    (v : {v : QuotientHexVertex (rgPeriodLattice T.basis) // v.2 = false})
    (r : Fin 3) : RGTorusBlackVertex T :=
  ⟨quotientNeighbor (rgPeriodLattice T.basis) v.val r, by
    simp [quotientNeighbor, v.property]⟩

/-- A matrix entry decomposes into the three physical incoming
orientations at the white vertex. Parallel quotient edges are counted
with their orientation labels. -/
theorem torusFirstTrees_torusPatchKernel_incoming
    {T : RGTorusShape} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (b : RGTorusBlackVertex T)
    (v : {v : QuotientHexVertex (rgPeriodLattice T.basis) // v.2 = false}) :
    torusEntropyPatches_actualBerezinPatchKernel T w y b v =
      ∑ r : Fin 3, if b = torusFirstTreesIncomingBlack (T := T) v r then
        rgBerezinLiquidEdgeWeight w r * y r else 0 := by
  classical
  let L := rgPeriodLattice T.basis
  let ix := rgBerezinCoordinateIndex T
  unfold torusEntropyPatches_actualBerezinPatchKernel
  rw [rgBerezinTorusKernel_apply_eq_directions]
  apply Finset.sum_congr rfl
  intro r _
  have hb : rgBerezinBlackEndpoint (rgBerezinEdgeAt (ix.symm b.val.1) r) = b.val := by
    change (ix (ix.symm b.val.1), true) = b.val
    exact Prod.ext (ix.apply_symm_apply _) b.property.symm
  have he : (rgBerezinOrbitPair (rgBerezinEdgeAt (ix.symm b.val.1) r)).2 = ix.symm v.val.1 ↔
      b = torusFirstTreesIncomingBlack (T := T) v r := by
    change ix.symm (quotientNeighbor L
        (rgBerezinBlackEndpoint (rgBerezinEdgeAt (ix.symm b.val.1) r)) r).1 =
      ix.symm v.val.1 ↔ _
    rw [hb, ix.symm.injective.eq_iff]
    have hc : (quotientNeighbor L b.val r).2 = v.val.2 := by
      simp [quotientNeighbor, b.property, v.property]
    constructor
    · intro h
      have h' : quotientNeighbor L b.val r = v.val := Prod.ext h hc
      apply Subtype.ext
      change b.val = quotientNeighbor L v.val r
      rw [← h']
      exact (quotientNeighbor_involutive L r b.val).symm
    · intro h
      have h' := congrArg Subtype.val h
      change b.val = quotientNeighbor L v.val r at h'
      rw [h']
      exact congrArg Prod.fst (quotientNeighbor_involutive L r v.val)
  dsimp only [ix] at he
  simp only [he]
  rfl

/-- A selected patch column acts by summing its retained incoming
orientations. The support injectivity makes each inner sum have
at most one term. -/
theorem torusFirstTrees_fatPatchColumn_retainedDirections
    {T : RGTorusShape} {n t : ℕ} (ST : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    {V : Type*} [AddCommMonoid V] [Module ℂ V] (f : Fin n → V)
    (j : Fin n) (hj : ST.patch j ≠ none) :
    (∑ i, rgTorusPatchMatrix ST
      (torusEntropyPatches_actualBerezinPatchKernel T w y) i j • f i) =
      ∑ r : Fin 3, ∑ i : Fin n,
        if ST.patch i = ST.patch j ∧
          ST.black i = torusFirstTreesIncomingBlack (T := T) (ST.white j) r then
          (rgBerezinLiquidEdgeWeight w r * y r) • f i else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ST.patch i = ST.patch j
  · have hi : ST.patch i ≠ none := h ▸ hj
    simp only [rgTorusPatchMatrix, hi, ite_false,
      show ST.patch j = ST.patch i from h.symm, ite_true, true_and]
    rw [torusFirstTrees_torusPatchKernel_incoming, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  · have hne : i ≠ j := fun e => h (congrArg ST.patch e)
    simp [rgTorusPatchMatrix, h, Ne.symm h, hne]

/-- For unitary twists the transformed value has norm at most three
times the uniform ordinary value bound. This estimate also covers
the identity complement. -/
theorem torusFirstTrees_fatPatchColumn_norm_le
    {T : RGTorusShape} {n t : ℕ} (ST : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : Fin n → V) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) (j : Fin n) :
    ‖∑ i, rgTorusPatchMatrix ST
      (torusEntropyPatches_actualBerezinPatchKernel T w y) i j • f i‖ ≤ 3 * B := by
  classical
  by_cases hj : ST.patch j = none
  · have hsum :
        (∑ i, rgTorusPatchMatrix ST
          (torusEntropyPatches_actualBerezinPatchKernel T w y) i j • f i) = f j := by
      rw [Finset.sum_eq_single j]
      · simp [rgTorusPatchMatrix, hj]
      · intro i _ hi
        by_cases hp : ST.patch i = none
        · simp [rgTorusPatchMatrix, hp, hi]
        · simp [rgTorusPatchMatrix, hp, Ne.symm hp, hj]
      · simp
    rw [hsum]
    exact (hf j).trans (by linarith)
  rw [torusFirstTrees_fatPatchColumn_retainedDirections ST w y f j hj]
  apply (norm_sum_le _ _).trans
  have hdir (r : Fin 3) : ‖rgBerezinLiquidEdgeWeight w r * y r‖ ≤ 1 :=
    rgBerezinEdgeCoefficient_norm_le_one w y hy T
      (torusFirstTreesIncomingBlack (T := T) (ST.white j) r, r)
  calc
    _ ≤ ∑ _r : Fin 3, B := by
      apply Finset.sum_le_sum
      intro r _
      by_cases h : ∃ i, ST.patch i = ST.patch j ∧
        ST.black i = torusFirstTreesIncomingBlack (T := T) (ST.white j) r
      · obtain ⟨i, hi⟩ := h
        rw [Finset.sum_eq_single i]
        · rw [if_pos hi, norm_smul]
          simpa using mul_le_mul (hdir r) (hf i) (norm_nonneg _) zero_le_one
        · intro k _ hk
          exact if_neg (fun h => hk (ST.black_injective (h.2.trans hi.2.symm)))
        · simp
      · have h' (i : Fin n) : ¬ (ST.patch i = ST.patch j ∧
            ST.black i = torusFirstTreesIncomingBlack (T := T) (ST.white j) r) :=
          fun hi => h ⟨i, hi⟩
        simpa [h'] using hB
    _ = 3 * B := by simp [nsmul_eq_mul]

/-- Centre of the selected column in physical quotient coordinates.
Active columns use the white endpoint of the patch stencil. The
identity complement keeps the original black position. -/
@[expose] noncomputable def torusFirstTreesFatColumnCentre {T : RGTorusShape} {n t : ℕ}
    (ST : RGTorusPatchSupport T n t) (j : Fin n) : HexCoord ⧸ rgPeriodLattice T.basis :=
  if ST.patch j = none then (ST.black j).val.1 else (ST.white j).val.1

/-- The retained orientations dominate a transformed contraction by
three translations of the ordinary kernel at its physical centre.
The bound includes winding charts and multiple orientation orbits with
the same quotient endpoints (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_fatPatchColumn_norm_le_displacementStencil
    {T : RGTorusShape} {n t : ℕ} (ST : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (g : (HexCoord ⧸ rgPeriodLattice T.basis) → ℂ)
    (x : HexCoord ⧸ rgPeriodLattice T.basis) (j : Fin n) :
    ‖∑ i, rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y) i j *
      g (x - (ST.black i).val.1)‖ ≤
      ∑ r : Fin 3, ‖g (x - torusFirstTreesFatColumnCentre ST j +
        (honeycombOffset r : HexCoord ⧸ rgPeriodLattice T.basis))‖ := by
  classical
  let f (i : Fin n) := g (x - (ST.black i).val.1)
  let term (r : Fin 3) := ‖g (x - torusFirstTreesFatColumnCentre ST j +
    (honeycombOffset r : HexCoord ⧸ rgPeriodLattice T.basis))‖
  change ‖∑ i, rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y) i j •
      f i‖ ≤ ∑ r, term r
  by_cases hj : ST.patch j = none
  · have hsum :
        (∑ i, rgTorusPatchMatrix ST
          (torusEntropyPatches_actualBerezinPatchKernel T w y) i j • f i) = f j := by
      rw [Finset.sum_eq_single j]
      · simp [rgTorusPatchMatrix, hj]
      · intro i _ hi
        by_cases hp : ST.patch i = none
        · simp [rgTorusPatchMatrix, hp, hi]
        · simp [rgTorusPatchMatrix, hp, Ne.symm hp, hj]
      · simp
    rw [hsum]
    have heq : ‖f j‖ = term 2 := by
      simp only [f, term, torusFirstTreesFatColumnCentre, hj, ite_true,
        show honeycombOffset (2 : Fin 3) = (0 : HexCoord) from rfl, QuotientAddGroup.mk_zero, add_zero]
    rw [heq]
    exact Finset.single_le_sum (f := term) (fun i _ => norm_nonneg _) (Finset.mem_univ (2 : Fin 3))
  rw [torusFirstTrees_fatPatchColumn_retainedDirections ST w y f j hj]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r _
  by_cases h : ∃ i, ST.patch i = ST.patch j ∧
      ST.black i = torusFirstTreesIncomingBlack (T := T) (ST.white j) r
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [if_pos hi, norm_smul]
      have hdir := rgBerezinEdgeCoefficient_norm_le_one w y hy T
        (torusFirstTreesIncomingBlack (T := T) (ST.white j) r, r)
      have hf : ‖f i‖ = term r := by
        unfold f term torusFirstTreesFatColumnCentre
        rw [if_neg hj, hi.2]
        have hw : (ST.white j).val.2 = false := (ST.white j).property
        simp only [torusFirstTreesIncomingBlack, quotientNeighbor, hw, Bool.false_eq_true, ite_false]
        congr 2 <;> abel
      rw [hf]
      exact mul_le_of_le_one_left (norm_nonneg _) hdir
    · intro k _ hk
      exact if_neg (fun h => hk (ST.black_injective (h.2.trans hi.2.symm)))
    · simp
  · have hn (i : Fin n) : ¬ (ST.patch i = ST.patch j ∧
      ST.black i = torusFirstTreesIncomingBlack (T := T) (ST.white j) r) :=
      fun hi => h ⟨i, hi⟩
    simpa [hn] using (show 0 ≤ term r from norm_nonneg _)

end TiltedIsing.Impl.RG
