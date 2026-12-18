-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageReindex
public import TiltedIsing.Impl.RG.TorusFirstStepImageRows
import TiltedIsing.Impl.RG.InfraredTorusDistance
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedNorm

/-! # Same-colour collisions in the rooted first-step rows -/

public section

open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The pinned leg and this tail leg are the same exterior generator on
the quotient. The pinned position remains zero in the planar row. -/
@[expose] def TorusFirstStepRootCollision {Γ : AddSubgroup HexCoord} {n : ℕ}
    (q : TorusFirstStepImageRow Γ n) (i : Fin (n + 1)) : Prop :=
  q.2 i = 0 ∧ q.1 i.succ = q.1 0

/-- A repeated tail makes the signed row vanish on both sides. The equal
characters are those attached to the two equal-colour occurrences. -/
theorem torusFirstStep_imageRows_eq_zero_of_repeatedTail
    [LinearOrder FieldOccurrence] (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (K : Finset FieldOccurrence → ℂ) {n : ℕ}
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar (rgPeriodLattice T.basis) ℂ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) {i j : Fin (n + 1)}
    (hij : i ≠ j) (hx : q.2 i = q.2 j) (hb : q.1 i.succ = q.1 j.succ)
    (hτ : τ q.1 i = τ q.1 j) :
    torusFirstStepImageTorusRow T y terms n q = 0 ∧
      torusFirstStepImageBulkRow (rgPeriodLattice T.basis) K n τ q = 0 := by
  refine ⟨torusFirstStep_imageTorusRow_eq_zero_of_repeated T y terms n q ?_,
    torusFirstStep_imageBulkRow_eq_zero_of_repeatedTail _ K τ q hij hx hb hτ⟩
  intro hinj
  apply (Fin.succ_injective _).ne hij
  apply hinj
  change torusFirstStepImageSiteIndex T (q.2 i) (q.1 i.succ) =
    torusFirstStepImageSiteIndex T (q.2 j) (q.1 j.succ)
  rw [hx, hb]

/-- At a pinned-root collision the torus row vanishes. In the signed
bulk row the zero lift of the colliding leg also vanishes. Every
remaining image has a nonzero period as its displacement from the root
and pays the winding length of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem torusFirstStep_imageRows_rootCollision_of_systole
    [LinearOrder FieldOccurrence] (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (K : Finset FieldOccurrence → ℂ) {n : ℕ}
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar (rgPeriodLattice T.basis) ℂ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) {i : Fin (n + 1)}
    (hi : TorusFirstStepRootCollision q i) (N s : ℝ) (hs : 0 ≤ s)
    (hsystole : ∀ p ∈ rgPeriodLattice T.basis, p ≠ 0 → N ≤ momentumNorm (p.1, p.2)) :
    let Γ := rgPeriodLattice T.basis
    let x (γ : Fin (n + 1) → Γ) := finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ)
    let v (γ : Fin (n + 1) → Γ) :=
      fun j => firstTreePlanarOccurrence ((Fin.cons (α := fun _ => HexCoord) 0 (x γ)) j, q.1 j)
    let value (γ : Fin (n + 1) → Γ) :=
      (∏ j, τ q.1 j (γ j)) * initialEndpoint_orderedSupport K (v γ)
    torusFirstStepImageTorusRow T y terms n q = 0 ∧
      torusFirstStepImageBulkRow Γ K n τ q = ∑' γ, (if x γ i = 0 then 0 else value γ) ∧
      ∀ γ, x γ i ≠ 0 → x γ i ∈ Γ ∧
        Real.sqrt (N * s) ≤ Real.sqrt (s * momentumNorm ((x γ i).1, (x γ i).2)) := by
  intro Γ x v value
  obtain ⟨hx, hb⟩ := hi
  refine ⟨torusFirstStep_imageTorusRow_eq_zero_of_repeated T y terms n q ?_, ?_, ?_⟩
  · intro hinj
    apply i.succ_ne_zero
    apply hinj
    change torusFirstStepImageSiteIndex T (q.2 i) (q.1 i.succ) =
      torusFirstStepImageSiteIndex T 0 (q.1 0)
    rw [hx, hb]
  · change (∑' γ, value γ) = _
    apply tsum_congr
    intro γ
    split_ifs with hzero
    · have hv : ¬ Function.Injective (v γ) := by
        intro hinj
        apply i.succ_ne_zero
        apply hinj
        change firstTreePlanarOccurrence (x γ i, q.1 i.succ) =
          firstTreePlanarOccurrence (0, q.1 0)
        rw [hzero, hb]
      simp only [value, initialEndpoint_orderedSupport_repeated K _ hv, mul_zero]
    · rfl
  · intro γ hne
    have hmem : x γ i ∈ Γ := by
      apply (QuotientAddGroup.eq_zero_iff _).1
      change (infraredTorusImageEquiv Γ (q.2 i, γ i) : HexCoord ⧸ Γ) = 0
      rw [infraredTorusImageEquiv_quotient, hx]
    refine ⟨hmem, Real.sqrt_le_sqrt ?_⟩
    rw [mul_comm N s]
    exact mul_le_mul_of_nonneg_left (hsystole _ hmem hne) hs

/-- With the two regular closing masks of
`TorusFirstStepCommonBBFImageIdentification`, no single nonzero
signed summand can contribute to the bulk row alone. -/
theorem torusFirstStep_commonClosing_no_bulkOnly_term
    {Γ : AddSubgroup HexCoord} {E : Type*} (net : E → HexCoord) (z : ℂ)
    (htorus : (if ∀ e, (net e : HexCoord ⧸ Γ) = 0 then z else 0) = 0) :
    (if ∀ e, net e = 0 then z else 0) = 0 := by
  split_ifs with h
  · have hquot : ∀ e, (net e : HexCoord ⧸ Γ) = 0 := by
      intro e
      rw [h e]
      rfl
    rwa [ite_eq_left hquot] at htorus
  · rfl

/-- Encode a bulk-only winding family in the existing two closing masks.
For each signed bulk image the exact-closing copy and its negative
period-closing copy cancel on the torus. Only the first copy contributes
in the plane, so the winding difference has the correct negative sign.
Both copies carry the original spatial length in the absolute budget. -/
theorem torusFirstStep_rootCollision_pairedClosing_of_summable
    {Γ : AddSubgroup HexCoord} {J : Type*} (period : J → Γ)
    (hperiod : ∀ j, (period j).val ≠ 0) (value : J → ℂ)
    (ell : J → ℝ) (c N s : ℝ) (hlen : ∀ j, Real.sqrt (N * s) ≤ ell j)
    (habs : Summable (fun j => ‖value j‖))
    (hweight : Summable (fun j => Real.exp (c * ell j) * ‖value j‖)) :
    let net : J ⊕ J → HexCoord := Sum.elim (fun _ => 0) (fun j => (period j).val)
    let f : J ⊕ J → ℂ := Sum.elim value (fun j => -value j)
    let length : J ⊕ J → ℝ := Sum.elim ell ell
    (∑' i, if (net i : HexCoord ⧸ Γ) = 0 then f i else 0) = 0 ∧
    (∑' i, if net i = 0 then f i else 0) = (∑' j, value j) ∧
    (∀ i, net i ≠ 0 → Real.sqrt (N * s) ≤ length i) ∧
    Summable (fun i => ‖f i‖) ∧
    Summable (fun i => Real.exp (c * length i) * ‖f i‖) ∧
    (∑' i, Real.exp (c * length i) * ‖f i‖) =
      2 * ∑' j, Real.exp (c * ell j) * ‖value j‖ := by
  intro net f length
  have hquot (i : J ⊕ J) : (net i : HexCoord ⧸ Γ) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).2
    cases i with
    | inl j => exact Γ.zero_mem
    | inr j => exact (period j).property
  have hclose (i : J ⊕ J) :
      (if net i = 0 then f i else 0) = Sum.elim value (fun _ => (0 : ℂ)) i := by
    cases i with
    | inl j => simp [net, f]
    | inr j => simp [net, f, hperiod j]
  have hnorm (i : J ⊕ J) : ‖f i‖ = Sum.elim (fun j => ‖value j‖) (fun j => ‖value j‖) i := by
    cases i <;> simp [f]
  let mass (j : J) := Real.exp (c * ell j) * ‖value j‖
  have hmass (i : J ⊕ J) :
      Real.exp (c * length i) * ‖f i‖ = Sum.elim mass mass i := by
    cases i <;> simp [length, f, mass]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hquot, ite_true, f]
    calc
      _ = (∑' j, value j) + ∑' j, -value j :=
        Summable.tsum_sum (f := Sum.elim value (fun j => -value j))
          habs.of_norm habs.of_norm.neg
      _ = 0 := by rw [tsum_neg, add_neg_cancel]
  · simp only [hclose]
    calc
      _ = (∑' j, value j) + ∑' _ : J, (0 : ℂ) :=
        Summable.tsum_sum (f := Sum.elim value (fun _ => 0))
          habs.of_norm (by simp)
      _ = _ := by rw [tsum_zero, add_zero]
  · intro i hi
    cases i with
    | inl j => exact (hi rfl).elim
    | inr j => exact hlen j
  · simp only [hnorm]
    exact Summable.sum _ habs habs
  · simp only [hmass]
    exact Summable.sum (Sum.elim mass mass) hweight hweight
  · simp only [hmass, two_mul]
    exact Summable.tsum_sum (f := Sum.elim mass mass) hweight hweight

/-- Reduce the signed comparison to the collision-free rows. The
repeated-tail case cancels on both sides. A remaining pinned-root
collision contributes the negative of its signed bulk image series to
the difference in the two rows. -/
theorem torusFirstStep_imageRow_difference_of_collisionFree
    [LinearOrder FieldOccurrence] (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (K : Finset FieldOccurrence → ℂ) {n : ℕ}
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar (rgPeriodLattice T.basis) ℂ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hτ : ∀ i j, q.1 i.succ = q.1 j.succ → τ q.1 i = τ q.1 j)
    (regularDifference : ℂ) :
    let Γ := rgPeriodLattice T.basis
    let occurrences (i : Fin (n + 2)) : QuotientHexVertex Γ :=
      (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 q.2 i, q.1 i)
    let A := torusFirstStepImageTorusRow T y terms n q
    let B := torusFirstStepImageBulkRow Γ K n τ q
    (Function.Injective occurrences → A - B = regularDifference) →
    A - B =
      if ∃ i j : Fin (n + 1), i ≠ j ∧ q.2 i = q.2 j ∧ q.1 i.succ = q.1 j.succ then 0
      else if ∃ j, TorusFirstStepRootCollision q j then -B else regularDifference := by
  intro Γ occurrences A B hregular
  split_ifs with ht hr
  · obtain ⟨i, j, hne, hpos, hcolour⟩ := ht
    obtain ⟨hA, hB⟩ := torusFirstStep_imageRows_eq_zero_of_repeatedTail T y terms K τ q
      hne hpos hcolour (hτ i j hcolour)
    change A = 0 at hA
    change B = 0 at hB
    rw [hA, hB, sub_zero]
  · obtain ⟨j, hj⟩ := hr
    have hA : A = 0 :=
      (torusFirstStep_imageRows_rootCollision_of_systole T y terms K τ q hj 0 0
        le_rfl (fun p _ _ => momentumNorm_nonneg (p.1, p.2))).1
    rw [hA, zero_sub]
  · apply hregular
    intro i j
    refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
    · refine Fin.cases (fun _ => rfl) (fun j h => ?_) j
      exact (hr ⟨j, (Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩).elim
    · refine Fin.cases (fun h => ?_) (fun j h => ?_) j
      · exact (hr ⟨i, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩).elim
      · by_contra hne
        exact ht ⟨i, j, fun h => hne (congrArg Fin.succ h),
          (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

end TiltedIsing.Impl.RG
