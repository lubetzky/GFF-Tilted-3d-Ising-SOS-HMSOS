-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedVacuumSum

import Mathlib.Tactic

/-! # Reindex the weighted connected scalar by source-pinned Wick placements -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Read the ordered nonempty source word at the original pinned tuple. -/
@[expose] def item5VacuumPinnedWord {m : ℕ} {u : Pt} (p : Item5PinnedSources m u) : PosWord :=
  (p.val 0, List.ofFn (p.val ∘ Fin.succ))

/-- The pinned read retains every source slot, even when edges coincide. -/
theorem item5VacuumPinnedWord_cons {m : ℕ} {u : Pt} (p : Item5PinnedSources m u) :
    (item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2 = List.ofFn p.val := by
  rw [List.ofFn_succ]
  rfl

/-- The discrete data of an actual complete vacuum address at fixed color. -/
abbrev Item5VacuumDiscrete {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) :=
  Σ h : ChannelIx d.family, (Fin (r + 1) → Item5InputComponent) × Item5WickMark h

/-- A complete vacuum row grouped by its ordered allocation. Each child
carries relative fields and source offsets, and the first source fixes the
common translation of the rooted placement. -/
abbrev Item5VacuumRootedLabel {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (m : ℕ) :=
  Σ owner : Fin (m + 1) → Fin (r + 1), Item5VacuumDiscrete d ×
    (((i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i) ×
      {x : Fin (r + 1) → Pt // x (owner 0) = 0})

/-- Read the original source order from the pinned vacuum word. -/
theorem item5VacuumPinnedWord_length {m : ℕ} {u : Pt} (p : Item5PinnedSources m u) :
    ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2).length = m + 1 :=
  (congrArg List.length (item5VacuumPinnedWord_cons p)).trans List.length_ofFn

/-- Transport the owner map along the ordered pinned word. -/
@[expose] def item5VacuumPinnedOwnerEquiv {m r : ℕ} {u : Pt} (p : Item5PinnedSources m u) :=
  Equiv.arrowCongr (finCongr (item5VacuumPinnedWord_length p)) (Equiv.refl (Fin (r + 1)))

/-- Group the vacuum mark and component choices before the center and source placement. -/
@[expose] def item5VacuumGroupEquiv {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) :
    (Σ p : Item5PinnedSources m u,
      Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) ≃
    (Σ _owner : Fin (m + 1) → Fin (r + 1), Item5VacuumDiscrete d ×
      ((Fin (vacuumPairs d + vacuumPairs d) → JetLeg × Pt) × Item5PinnedSources m u)) where
  toFun v :=
    ⟨item5VacuumPinnedOwnerEquiv v.1 v.2.1,
      ⟨v.2.2.1, (fun i => v.2.2.2.2.1 i (Finset.mem_univ i)), v.2.2.2.2.2⟩,
      v.2.2.2.1, v.1⟩
  invFun v :=
    ⟨v.2.2.2, (item5VacuumPinnedOwnerEquiv v.2.2.2).symm v.1, v.2.1.1, v.2.2.1,
      (fun i _ => v.2.1.2.1 i), v.2.1.2.2⟩
  left_inv := by
    rintro ⟨p, owner, h, centers, c, mark⟩
    change (⟨p, (item5VacuumPinnedOwnerEquiv p).symm (item5VacuumPinnedOwnerEquiv p owner), h, centers,
      (fun i _ => c i (Finset.mem_univ i)), mark⟩ :
      Σ p : Item5PinnedSources m u,
        Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨owner, ⟨h, c, mark⟩, centers, p⟩
    change (⟨item5VacuumPinnedOwnerEquiv p ((item5VacuumPinnedOwnerEquiv p).symm owner),
      ⟨h, (fun i => c i), mark⟩, centers, p⟩ :
      Σ _owner : Fin (m + 1) → Fin (r + 1), Item5VacuumDiscrete d ×
        ((Fin (vacuumPairs d + vacuumPairs d) → JetLeg × Pt) × Item5PinnedSources m u)) = _
    rw [Equiv.apply_symm_apply]

/-- The weighted vacuum sum uses exactly the original addresses after
restoring the pinned tuple and the complete center placement. -/
@[expose] noncomputable def item5VacuumRootedLabelEquiv {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) :
    (Σ p : Item5PinnedSources m u,
      Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) ≃
      Item5VacuumRootedLabel d m :=
  (item5VacuumGroupEquiv d u).trans
    (Equiv.sigmaCongrRight fun owner =>
      Equiv.prodCongr (Equiv.refl _) (d.vacuumPinnedPlacementEquiv owner u))

/-- Sum the complete weighted rows with the color and allocation fixed
before the relative child configurations and free pivots. The observable
uses the same original weighted cutoff row on either side. -/
theorem Item5Observation.tsum_weightedVacuumRow_eq_rooted
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (κ τ : ℝ) (tag : Bool) (tags : Set (Option ℕ)) (u : Pt) :
    (∑' p : Item5PinnedSources m u, ∑' v,
      weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord p) v) =
      ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' v : Item5VacuumRootedLabel d m,
        let w := (item5VacuumRootedLabelEquiv d u).symm v
        weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord w.1) ⟨⟨r, d⟩, w.2⟩ := by
  classical
  let row (p : Item5PinnedSources m u) (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
      (a : Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) :=
    weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord p) ⟨⟨r, d⟩, a⟩
  calc
    _ = ∑' p, ∑' r, ∑' d, ∑' a, row p r d a := by
      apply tsum_congr
      intro p
      rw [ENNReal.tsum_sigma']
      exact ENNReal.tsum_sigma' _
    _ = ∑' r, ∑' d, ∑' p, ∑' a, row p r d a := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun r => ENNReal.tsum_comm
    _ = _ := by
      refine tsum_congr fun r => tsum_congr fun d => ?_
      let f (w : Σ p : Item5PinnedSources m u,
          Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) :=
        row w.1 r d w.2
      exact (ENNReal.tsum_sigma' f).symm.trans ((item5VacuumRootedLabelEquiv d u).symm.tsum_eq f).symm

end TiltedIsing.Impl.RG.Packet3
