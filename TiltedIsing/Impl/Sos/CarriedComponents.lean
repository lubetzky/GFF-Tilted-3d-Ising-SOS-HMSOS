-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CarriedSelection
public import TiltedIsing.Impl.Sos.TwoStepHistoryAdmissibility
public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

import TiltedIsing.Impl.Models.Basic
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty

/-! # Histories obtained by deleting carried components

The retained outer patch and its exact energy are already established in
`CarriedSelection`. This module turns every retained inner defect into a defect over the
recomputed intermediate. The construction uses the agreement of the two intermediate
surfaces on the complete two-square neighborhood of that defect
(§3.2.1 [`sec:sos-histories`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Pointwise x₂ monotonicity of a graph HMSOS surface. -/
theorem carriedHmsos_antitoneIn1 (σ : Cube → Bool)
    (hσ : IsHMSOSSurface σ) : AntitoneIn 1 σ := by
  intro c
  have hh := hσ.2 c.1 c.2.1
  change σ (c.1, c.2.1 + 1, c.2.2) ≤ σ c
  rw [hσ.1 (c.1, c.2.1 + 1) c.2.2,
    hσ.1 (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1 + 1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := lt_of_lt_of_le hz hh
    simp [stepCube, setCubeCoord, cubeCoord, hz, hz']
  · simp [stepCube, setCubeCoord, cubeCoord, hz]

theorem carriedHmsos_antitoneIn2 (σ : Cube → Bool)
    (hσ : IsHMSOSSurface σ) : AntitoneIn 2 σ := by
  intro c
  change σ (c.1, c.2.1, c.2.2 + 1) ≤ σ c
  rw [hσ.1 (c.1, c.2.1) (c.2.2 + 1), hσ.1 (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 + 1 < TiltedIsing.columnHeight σ (c.1, c.2.1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := by omega
    simp [stepCube, setCubeCoord, cubeCoord, hz, hz']
  · simp [stepCube, setCubeCoord, cubeCoord, hz]

/-- A positive x₃ step projects to a star-adjacent direction-one sorting square. -/
theorem carriedAxisOnePlane_step_adj (c : Cube) :
    SqStarAdj (axisPlanePoint 1 c) (axisPlanePoint 1 (stepCube c 2)) := by
  simp [SqStarAdj, axisPlanePoint, stepCube, setCubeCoord, cubeCoord]

/-- The endpoint adjacent to a supported square belongs to its two-square neighborhood. -/
theorem carried_mem_nbhd2_of_adjacent {D : Set Square} {p q : Square}
    (hp : p ∈ D) (hpq : SqStarAdj p q) : q ∈ nbhd2 D := by
  exact Interface.mem_nbhd2_of_sqStarDist_le hp <| by
    rw [sqStarDist_eq_supDist]
    have hs := hpq.2
    have hx : Int.natAbs (q.1 - p.1) = Int.natAbs (p.1 - q.1) := by
      rw [show q.1 - p.1 = -(p.1 - q.1) by omega, Int.natAbs_neg]
    have hy : Int.natAbs (q.2 - p.2) = Int.natAbs (p.2 - q.2) := by
      rw [show q.2 - p.2 = -(p.2 - q.2) by omega, Int.natAbs_neg]
    rw [hx, hy, hs]
    decide

/-- A defect state agrees with its reference on every transverse fiber outside its support. -/
theorem carried_fiber_eq_of_outside_support
    {H : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 H) {c : Cube}
    (hc : (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∉
      d.support) : fiber 1 d.configuration c = fiber 1 H c := by
  have hbase : fiber 1 d.configuration (c.1, 0, c.2.2) =
      fiber 1 H (c.1, 0, c.2.2) := by
    by_contra hne
    have hs : axisPlanePoint 1 c ∈ axisDefectSupport 1 d.configuration H := by
      change fiber 1 d.configuration (c.1, 0, c.2.2) ≠
        fiber 1 H (c.1, 0, c.2.2)
      simpa [fiber, setCubeCoord] using hne
    have hq : (QuotientAddGroup.mk (axisPlanePoint 1 c) :
        AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.support := by
      have hs' : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support := by
        rw [← d.supportLiftEq]
        exact hs
      simpa [axisSupportLift] using hs'
    exact hc hq
  have hEq (σ : Cube → Bool) : fiber 1 σ (c.1, 0, c.2.2) = fiber 1 σ c := by
    funext z
    simp [fiber, setCubeCoord, cubeCoord]
  calc
    fiber 1 d.configuration c = fiber 1 d.configuration (c.1, 0, c.2.2) :=
      (hEq d.configuration).symm
    _ = fiber 1 H (c.1, 0, c.2.2) := hbase
    _ = fiber 1 H c := hEq H

/-- Rebased singleton states retain their original values on the defect support. -/
theorem carried_rebase_singleton_eq_on_support
    {H H' : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 H)
    (hsep : AxisDefectFamilySeparated ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H)))
    (c : Cube) (hc : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support) :
    rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H)) hsep H' c =
      d.configuration c := by
  exact rebaseAxisDefectPatch_eq_on_support {d} hsep H' d (by simp) c hc

/-- Rebased singleton states use the new reference outside the defect support. -/
theorem carried_rebase_singleton_eq_of_outside_support
    {H H' : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 H)
    (hsep : AxisDefectFamilySeparated ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H)))
    (c : Cube) (hc : (QuotientAddGroup.mk (axisPlanePoint 1 c) :
      AxisSquareTorus n Θ₁ Θ₂ 1) ∉ d.support) :
    rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H)) hsep H' c =
      H' c := by
  have hlift : axisPlanePoint 1 c ∉ axisSupportLift 1 d.support := by
    simpa [axisSupportLift] using hc
  unfold rebaseAxisDefectPatch
  have hno : ¬ ∃ e ∈ ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H)),
      axisPlanePoint 1 c ∈ axisSupportLift 1 e.support := by
    rintro ⟨e, he, hes⟩
    have : e = d := by simpa using he
    subst e
    exact hlift hes
  rw [if_neg hno]

private theorem carriedStarAdjVerticalSub (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z - 1) := by
  refine ⟨?_, ?_⟩
  · intro he
    have hz : z = z - 1 := by simpa using congrArg (fun q : Cube => q.2.2) he
    omega
  · change (x - x) ^ 2 + (y - y) ^ 2 + (z - (z - 1)) ^ 2 ≤ 2
    have hz : z - (z - 1) = 1 := by omega
    rw [hz]
    norm_num

private theorem carriedStarAdjVerticalAdd (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z + 1) := by
  refine ⟨?_, ?_⟩
  · intro he
    have hz : z = z + 1 := by simpa using congrArg (fun q : Cube => q.2.2) he
    omega
  · change (x - x) ^ 2 + (y - y) ^ 2 + (z - (z + 1)) ^ 2 ≤ 2
    have hz : z - (z + 1) = -1 := by omega
    rw [hz]
    norm_num

private theorem carriedOccupiedPathDown (σ : Cube → Bool) (hmono : AntitoneIn 2 σ)
    (x y : ℤ) {z₀ z₁ : ℤ} (hle : z₀ ≤ z₁)
    (hstart : σ (x, y, z₁) = true) :
    OccupiedPath σ (x, y, z₁) (x, y, z₀) ∧ σ (x, y, z₀) = true := by
  exact Int.leInductionDown (m := z₁)
    (motive := fun z _ => OccupiedPath σ (x, y, z₁) (x, y, z) ∧ σ (x, y, z) = true)
    ⟨Relation.ReflTransGen.refl, hstart⟩
    (fun z _ ih => by
      have hstep : stepCube (x, y, z - 1) 2 = (x, y, z) := by
        simp [stepCube, setCubeCoord, cubeCoord]
      have hm : σ (x, y, z) ≤ σ (x, y, z - 1) := by
        have hh := hmono (x, y, z - 1)
        change σ (stepCube (x, y, z - 1) 2) ≤ σ (x, y, z - 1) at hh
        rw [hstep] at hh
        exact hh
      have hprev : σ (x, y, z - 1) = true := by
        by_cases h : σ (x, y, z - 1) = true
        · exact h
        · have hf : σ (x, y, z - 1) = false := Bool.eq_false_of_not_eq_true h
          have hbad : (true : Bool) ≤ false := by simpa [ih.2, hf] using hm
          exact False.elim ((not_le_of_gt (by decide : (false : Bool) < true)) hbad)
      exact ⟨ih.1.tail ⟨ih.2, hprev, carriedStarAdjVerticalSub x y z⟩, hprev⟩)
    z₀ hle

private theorem carriedVacantPathUp (σ : Cube → Bool) (hmono : AntitoneIn 2 σ)
    (x y : ℤ) {z₀ z₁ : ℤ} (hle : z₀ ≤ z₁)
    (hstart : σ (x, y, z₀) = false) :
    VacantPath σ (x, y, z₀) (x, y, z₁) ∧ σ (x, y, z₁) = false := by
  exact Int.leInduction (m := z₀)
    (motive := fun z _ => VacantPath σ (x, y, z₀) (x, y, z) ∧ σ (x, y, z) = false)
    ⟨Relation.ReflTransGen.refl, hstart⟩
    (fun z _ ih => by
      have hstep : stepCube (x, y, z) 2 = (x, y, z + 1) := by
        simp [stepCube, setCubeCoord, cubeCoord]
      have hm : σ (x, y, z + 1) ≤ σ (x, y, z) := by
        have hh := hmono (x, y, z)
        change σ (stepCube (x, y, z) 2) ≤ σ (x, y, z) at hh
        rw [hstep] at hh
        exact hh
      have hnext : σ (x, y, z + 1) = false := by
        by_cases h : σ (x, y, z + 1) = false
        · exact h
        · have ht : σ (x, y, z + 1) = true := Bool.eq_true_of_not_eq_false h
          have hbad : (true : Bool) ≤ false := by simpa [ht, ih.2] using hm
          exact False.elim ((not_le_of_gt (by decide : (false : Bool) < true)) hbad)
      exact ⟨ih.1.tail ⟨ih.2, hnext, carriedStarAdjVerticalAdd x y z⟩, hnext⟩)
    z₁ hle

private theorem carriedOccupiedPathToBubblePath {σ : Cube → Bool} {c d : Cube}
    (p : OccupiedPath σ c d) (hc : σ c = true) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans hc.symm⟩

private theorem carriedVacantPathToBubblePath {σ : Cube → Bool} {c d : Cube}
    (p : VacantPath σ c d) (hc : σ c = false) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans hc.symm⟩

/-- A periodic configuration antitone in the vertical coordinate is bubble-free: each phase
continues vertically to its appropriate tilted slab end (the paper,
Definition 1.2 [`def:interface-model`]). -/
theorem sosAntitoneIn2_isBubbleFree (M : ℕ) (σ : Cube → Bool)
    (hmono : AntitoneIn 2 σ) :
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ := by
  intro c
  by_cases hc : σ c = true
  · let b : ℝ := -(M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
    let L : ℤ := Int.floor (b - 1 / 2) - 1
    have hL : (L : ℝ) + 1 / 2 < b := by
      calc
        (L : ℝ) + 1 / 2 = (Int.floor (b - 1 / 2) : ℝ) - 1 / 2 := by
          dsimp [L]
          push_cast
          ring
        _ ≤ (b - 1 / 2) - 1 / 2 := by linarith [Int.floor_le (b - 1 / 2)]
        _ < b := by linarith
    let d : Cube := (c.1, c.2.1, min c.2.2 L)
    have hdz : d.2.2 ≤ c.2.2 := min_le_left _ _
    have hdL : d.2.2 ≤ L := min_le_right _ _
    have hdR : (d.2.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdL
    have hbottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d := by
      unfold TiltedIsing.InBottomSlab
      dsimp [d, b]
      linarith
    have hp := carriedOccupiedPathDown σ hmono c.1 c.2.1 hdz hc
    have hp' : OccupiedPath σ c d := by simpa [d] using hp.1
    exact ⟨d, carriedOccupiedPathToBubblePath hp' hc,
      by simpa [hc] using hbottom⟩
  · have hcfalse : σ c = false := Bool.eq_false_of_not_eq_true hc
    let b : ℝ := (M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
    let R : ℤ := Int.ceil (b - 1 / 2) + 1
    have hR : b < (R : ℝ) + 1 / 2 := by
      calc
        b = (b - 1 / 2) + 1 / 2 := by ring
        _ ≤ (Int.ceil (b - 1 / 2) : ℝ) + 1 / 2 := by
          linarith [Int.le_ceil (b - 1 / 2)]
        _ < (Int.ceil (b - 1 / 2) : ℝ) + 3 / 2 := by norm_num
        _ = (R : ℝ) + 1 / 2 := by dsimp [R]; push_cast; ring
    let d : Cube := (c.1, c.2.1, max c.2.2 R)
    have hdz : c.2.2 ≤ d.2.2 := le_max_left _ _
    have hdR : R ≤ d.2.2 := le_max_right _ _
    have hdR' : (R : ℝ) ≤ (d.2.2 : ℝ) := by exact_mod_cast hdR
    have htop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M d := by
      unfold TiltedIsing.InTopSlab
      dsimp [d, b]
      linarith
    have hp := carriedVacantPathUp σ hmono c.1 c.2.1 hdz hcfalse
    have hp' : VacantPath σ c d := by simpa [d] using hp.1
    exact ⟨d, carriedVacantPathToBubblePath hp' hcfalse,
      by simpa [hcfalse] using htop⟩

/-- The retained outer family has the same source monotonicity as the original HMSOS
intermediate. We invoke the per-defect characterization with an empty inner family to record
the intermediate clause alone (§3.2.1 [`sec:sos-histories`]). -/
theorem sosSelectedIntermediate_hmsos
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    IsHMSOSSurface (sosSelectedIntermediate h keep) := by
  let H' := sosSelectedIntermediate h keep
  let empty : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H') := ∅
  have houter : ∀ d ∈ sosSelectedOuterSubfamily h keep,
      IsHMSOSSurface d.configuration := by
    intro d hd
    exact (twoStepHistory_perDefectAdmissible h).1 d (Finset.mem_filter.mp hd).1
  have hiff := twoStepHistory_perDefectAdmissibility_iff φ hφ
    (sosSelectedOuterSubfamily h keep)
    (sosSelectedOuterSubfamily_separated h keep)
    H' (sosSelectedIntermediate_periodic h keep) rfl
    empty (by
      intro d hd e he hne
      change d ∈ (∅ : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H')) at hd
      cases hd)
    H' (by
      funext c
      simp [empty, combineAxisDefectFamily])
  have hresult := hiff.2 ⟨houter, by
    intro d hd
    change d ∈ (∅ : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H')) at hd
    cases hd⟩
  exact hresult.1

/-- Retained components leave their inner two-square neighborhoods unchanged after recomputing
the intermediate. -/
theorem carried_selected_local_eq
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : HistoryInnerDefect h)
    (hkeep : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g))) :
    ∀ c : Cube, axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
      sosSelectedIntermediate h keep c = h.intermediate c :=
  sosSelectedIntermediate_eq_on_retainedInnerNeighborhood h keep g hkeep

/-- A support point belongs to its radius-two neighborhood. -/
theorem carried_selected_support_mem_nbhd2
    {H : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 H)
    (v : Square) (hv : v ∈ axisSupportLift 1 d.support) : v ∈
      nbhd2 (axisSupportLift 1 d.support) := by
  apply Interface.mem_nbhd2_of_sqStarDist_le hv
  simp [sqStarDist_eq_supDist]

/-- The rebased inner defect stays SOS-monotone when the old and new intermediate agree on its
two-square neighborhood. The mixed support-boundary cases use exactly that locality
(§3.2.1 [`sec:sos-histories`]). -/
theorem carried_inner_rebase_antitoneIn2
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : HistoryInnerDefect h)
    (hkeep : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g)))
    (hnew : IsHMSOSSurface (sosSelectedIntermediate h keep)) :
    AntitoneIn 2
      (rebaseAxisDefectPatch ({g.val} : Finset
        (AxisTorusDefect n Θ₁ Θ₂ 1 h.intermediate))
        (by
          intro a ha b hb hab q hq r hr
          have ha' : a = g.val := Finset.mem_singleton.mp ha
          have hb' : b = g.val := Finset.mem_singleton.mp hb
          subst a
          subst b
          exact (hab rfl).elim)
        (sosSelectedIntermediate h keep)) := by
  let d := g.val
  let H := h.intermediate
  let H' := sosSelectedIntermediate h keep
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H) := {d}
  have hsep : AxisDefectFamilySeparated F := by
    intro a ha b hb hab q hq r hr
    have ha' : a = d := Finset.mem_singleton.mp ha
    have hb' : b = d := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact (hab rfl).elim
  let cfg : Cube → Bool := rebaseAxisDefectPatch F hsep H'
  have hlocal := carried_selected_local_eq h keep g hkeep
  have hdmono : AntitoneIn 2 d.configuration :=
    (twoStepHistory_perDefectAdmissible h).2 d g.property
  have hnewmono : AntitoneIn 2 H' := carriedHmsos_antitoneIn2 H' hnew
  intro c
  let q : AxisSquareTorus n Θ₁ Θ₂ 1 := QuotientAddGroup.mk (axisPlanePoint 1 c)
  let r : AxisSquareTorus n Θ₁ Θ₂ 1 :=
    QuotientAddGroup.mk (axisPlanePoint 1 (stepCube c 2))
  have hadj := carriedAxisOnePlane_step_adj c
  change (rebaseAxisDefectPatch F hsep H' (stepCube c 2)) ≤
    rebaseAxisDefectPatch F hsep H' c
  by_cases hq : q ∈ d.support
  · have hp : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support := by
      simpa [q, axisSupportLift] using hq
    have hqnb := carried_selected_support_mem_nbhd2 d (axisPlanePoint 1 c) hp
    have hcfgc := carried_rebase_singleton_eq_on_support (H' := H') d hsep c hp
    by_cases hr : r ∈ d.support
    · have hp' : axisPlanePoint 1 (stepCube c 2) ∈ axisSupportLift 1 d.support := by
        simpa [r, axisSupportLift] using hr
      have hcfgstep := carried_rebase_singleton_eq_on_support (H' := H') d hsep
        (stepCube c 2) hp'
      change cfg (stepCube c 2) ≤ cfg c
      calc
        cfg (stepCube c 2) = d.configuration (stepCube c 2) := hcfgstep
        _ ≤ d.configuration c := hdmono c
        _ = cfg c := hcfgc.symm
    · have hp' : axisPlanePoint 1 (stepCube c 2) ∉ axisSupportLift 1 d.support := by
        simpa [r, axisSupportLift] using hr
      have hcfgstep := carried_rebase_singleton_eq_of_outside_support (H' := H') d hsep
        (stepCube c 2) hr
      have hnewstep : H' (stepCube c 2) = H (stepCube c 2) := by
        apply hlocal
        exact carried_mem_nbhd2_of_adjacent hp hadj
      have hdstep : d.configuration (stepCube c 2) = H (stepCube c 2) := by
        have hf := carried_fiber_eq_of_outside_support d hr
        have hv := congrFun hf (cubeCoord (stepCube c 2) 1)
        simpa [fiber, setCubeCoord, cubeCoord] using hv
      change cfg (stepCube c 2) ≤ cfg c
      calc
        cfg (stepCube c 2) = H' (stepCube c 2) := hcfgstep
        _ = H (stepCube c 2) := hnewstep
        _ = d.configuration (stepCube c 2) := hdstep.symm
        _ ≤ d.configuration c := hdmono c
        _ = cfg c := hcfgc.symm
  · have hcfgc := carried_rebase_singleton_eq_of_outside_support (H' := H') d hsep c hq
    by_cases hr : r ∈ d.support
    · have hp' : axisPlanePoint 1 (stepCube c 2) ∈ axisSupportLift 1 d.support := by
        simpa [r, axisSupportLift] using hr
      have hcfgstep := carried_rebase_singleton_eq_on_support (H' := H') d hsep
        (stepCube c 2) hp'
      have hnewc : H' c = H c := by
        apply hlocal
        exact carried_mem_nbhd2_of_adjacent hp'
          (sqStarGraph.adj_symm hadj)
      have hdc : d.configuration c = H c := by
        have hf := carried_fiber_eq_of_outside_support d hq
        have hv := congrFun hf (cubeCoord c 1)
        simpa [fiber, setCubeCoord, cubeCoord] using hv
      change cfg (stepCube c 2) ≤ cfg c
      calc
        cfg (stepCube c 2) = d.configuration (stepCube c 2) := hcfgstep
        _ ≤ d.configuration c := hdmono c
        _ = H c := hdc
        _ = H' c := hnewc.symm
        _ = cfg c := hcfgc.symm
    · have hcfgstep := carried_rebase_singleton_eq_of_outside_support (H' := H') d hsep
        (stepCube c 2) hr
      change cfg (stepCube c 2) ≤ cfg c
      calc
        cfg (stepCube c 2) = H' (stepCube c 2) := hcfgstep
        _ ≤ H' c := hnewmono c
        _ = cfg c := hcfgc.symm

/-- Rebase an inner state onto the recomputed intermediate. Its support is unchanged, its
Tetris image is the new intermediate, and its binary state remains an admissible isolated SOS
defect (§3.2.1 [`sec:sos-histories`]). -/
noncomputable def sosSelectedInnerDefect
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : HistoryInnerDefect h)
    (hkeep : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g))) :
    AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep) := by
  classical
  let d := g.val
  let H := h.intermediate
  let H' := sosSelectedIntermediate h keep
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H) := {d}
  have hsep : AxisDefectFamilySeparated F := by
    intro a ha b hb hab q hq r hr
    have ha' : a = d := Finset.mem_singleton.mp ha
    have hb' : b = d := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact (hab rfl).elim
  let cfg := rebaseAxisDefectPatch F hsep H'
  have hperiodic : ∃ M : ℕ, cfg ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    have hp := rebaseAxisDefectPatch_periodic F hsep
      ⟨H', sosSelectedIntermediate_periodic h keep⟩
    simpa [cfg] using hp
  have hcfgAnti := carried_inner_rebase_antitoneIn2 h keep g hkeep
    (sosSelectedIntermediate_hmsos h keep)
  refine ⟨cfg, d.support, ?_, ?_, ?_, d.connected⟩
  · exact ⟨hperiodic.choose, hperiodic.choose_spec,
      sosAntitoneIn2_isBubbleFree hperiodic.choose cfg hcfgAnti⟩
  · have hnewHmsos := sosSelectedIntermediate_hmsos h keep
    have hcfgEnds := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hperiodic.choose cfg
      hperiodic.choose_spec 1
    have hdEnds := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ d.periodicBubbleFree.choose
      d.configuration d.periodicBubbleFree.choose_spec.1 1
    have hHEnds := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂
      (sosSelectedIntermediate_periodic h keep).choose H'
      (sosSelectedIntermediate_periodic h keep).choose_spec 1
    funext c
    let q : AxisSquareTorus n Θ₁ Θ₂ 1 := QuotientAddGroup.mk (axisPlanePoint 1 c)
    by_cases hq : q ∈ d.support
    · have hp : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support := by
        simpa [q, axisSupportLift] using hq
      have hfiber : fiber 1 cfg c = fiber 1 d.configuration c := by
        funext z
        have hpz : axisPlanePoint 1 (setCubeCoord c 1 z) ∈
            axisSupportLift 1 d.support := by
          simpa [axisPlanePoint, setCubeCoord, cubeCoord, axisSupportLift] using hp
        exact carried_rebase_singleton_eq_on_support (H' := H') d hsep
          (setCubeCoord c 1 z) hpz
      have hlocal := carried_selected_local_eq h keep g hkeep
      calc
        tetris 1 cfg c = tetris 1 d.configuration c := by
          rw [tetris_apply 1 cfg hcfgEnds c, tetris_apply 1 d.configuration hdEnds c, hfiber]
        _ = h.intermediate c := congrFun d.tetrisImage c
        _ = H' c := (hlocal c (by
          exact carried_selected_support_mem_nbhd2 d (axisPlanePoint 1 c) hp)).symm
    · have hfiber : fiber 1 cfg c = fiber 1 H' c := by
        funext z
        have hqz : (QuotientAddGroup.mk
            (axisPlanePoint 1 (setCubeCoord c 1 z)) : AxisSquareTorus n Θ₁ Θ₂ 1) ∉
            d.support := by
          simpa [q, axisPlanePoint, setCubeCoord, cubeCoord] using hq
        exact carried_rebase_singleton_eq_of_outside_support (H' := H') d hsep
          (setCubeCoord c 1 z) hqz
      have hanti1 := carriedHmsos_antitoneIn1 H' hnewHmsos
      have hfix : tetris 1 H' = H' := tetris_eq_self_of_antitone 1 H'
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂
          (sosSelectedIntermediate_periodic h keep).choose H'
          (sosSelectedIntermediate_periodic h keep).choose_spec 1) hanti1
      calc
        tetris 1 cfg c = tetris 1 H' c := by
          rw [tetris_apply 1 cfg hcfgEnds c, tetris_apply 1 H' hHEnds c, hfiber]
        _ = H' c := congrFun hfix c
  · ext v
    change (fiber 1 cfg (v.1, 0, v.2) ≠ fiber 1 H' (v.1, 0, v.2)) ↔
      v ∈ axisSupportLift 1 d.support
    by_cases hv : v ∈ axisSupportLift 1 d.support
    · have hcfgFiber : fiber 1 cfg (v.1, 0, v.2) =
          fiber 1 d.configuration (v.1, 0, v.2) := by
        funext z
        exact carried_rebase_singleton_eq_on_support (H' := H') d hsep (v.1, z, v.2) hv
      have hnewFiber : fiber 1 H' (v.1, 0, v.2) =
          fiber 1 H (v.1, 0, v.2) := by
        funext z
        apply carried_selected_local_eq h keep g hkeep
        exact carried_selected_support_mem_nbhd2 d v hv
      rw [hcfgFiber, hnewFiber, ← d.supportLiftEq]
      exact Iff.rfl
    · have hcfgFiber : fiber 1 cfg (v.1, 0, v.2) =
          fiber 1 H' (v.1, 0, v.2) := by
        funext z
        have hvz : (QuotientAddGroup.mk
            (axisPlanePoint 1 (v.1, z, v.2)) : AxisSquareTorus n Θ₁ Θ₂ 1) ∉
            d.support := by
          simpa [axisPlanePoint, axisSupportLift] using hv
        exact carried_rebase_singleton_eq_of_outside_support (H' := H') d hsep
          (v.1, z, v.2) hvz
      rw [hcfgFiber]
      simp [hv]

/-- The finite index type of inner defects retained by a component selection. -/
abbrev SosSelectedInnerIndex (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :=
  {g : HistoryInnerDefect h //
    keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g))}

/-- Transport a retained inner defect to the recomputed intermediate reference. -/
noncomputable def sosSelectedInnerRebaseIndex
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) :
    AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep) :=
  sosSelectedInnerDefect h keep g.1 g.2

@[simp] theorem sosSelectedInnerRebaseIndex_support
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) :
    (sosSelectedInnerRebaseIndex h keep g).support = g.1.val.support := rfl

/-- The index type has exactly the original inner defects retained by the selection. -/
theorem sosSelectedInnerIndex_val_mem_iff
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 h.intermediate) :
    d ∈ sosSelectedInnerSubfamily h keep ↔
      ∃ g : SosSelectedInnerIndex h keep, g.1.val = d := by
  classical
  constructor
  · intro hd
    rcases Finset.mem_filter.mp hd with ⟨hmem, ⟨hmem', hk⟩⟩
    let g : HistoryInnerDefect h := ⟨d, hmem⟩
    have hk' : keep ((historyOverlapGraph h).connectedComponentMk (Sum.inr g)) := by
      simpa [g] using hk
    exact ⟨⟨g, hk'⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact Finset.mem_filter.mpr ⟨g.1.property,
      ⟨g.1.property, g.2⟩⟩

/-- On a retained support the transported state keeps the original defect values. -/
theorem sosSelectedInnerRebaseIndex_eq_on_support
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ axisSupportLift 1 g.1.val.support) :
    (sosSelectedInnerRebaseIndex h keep g).configuration c =
      g.1.val.configuration c := by
  let d := g.1.val
  let H' := sosSelectedIntermediate h keep
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 h.intermediate) := {d}
  have hsep : AxisDefectFamilySeparated F := by
    intro a ha b hb hab q hq r hr
    have ha' : a = d := Finset.mem_singleton.mp ha
    have hb' : b = d := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact (hab rfl).elim
  change rebaseAxisDefectPatch F hsep H' c = d.configuration c
  exact carried_rebase_singleton_eq_on_support d hsep c hc

/-- Recomputing the intermediate reference leaves each retained inner defect's isolated energy
excess unchanged (§3.2.1 [`sec:sos-histories`]). -/
theorem sosSelectedInnerRebaseIndex_excess
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) :
    (TiltedIsing.isingEnergy n
        (sosSelectedInnerRebaseIndex h keep g).configuration : ℤ) -
        TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep) =
      (TiltedIsing.isingEnergy n g.1.val.configuration : ℤ) -
        TiltedIsing.isingEnergy n h.intermediate := by
  let d := g.1.val
  let H := h.intermediate
  let H' := sosSelectedIntermediate h keep
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H) := {d}
  have hsep : AxisDefectFamilySeparated F := by
    intro a ha b hb hab q hq r hr
    have ha' : a = d := Finset.mem_singleton.mp ha
    have hb' : b = d := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact (hab rfl).elim
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨H, h.intermediatePeriodic⟩
  let τ' : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨H', sosSelectedIntermediate_periodic h keep⟩
  have href : ∀ e ∈ F, ∀ b : Bond,
      (axisPlanePoint 1 b.1 ∈ axisSupportLift 1 e.support ∨
        axisPlanePoint 1 (b.1 + TiltedIsing.unitVec b.2) ∈ axisSupportLift 1 e.support) →
      τ'.1 b.1 = τ.1 b.1 ∧
        τ'.1 (b.1 + TiltedIsing.unitVec b.2) = τ.1 (b.1 + TiltedIsing.unitVec b.2) := by
    intro e he b hb
    have heq : e = d := by simpa [F] using he
    subst e
    have hnb := axisBondColumns_mem_nbhd2 1 (axisSupportLift 1 d.support) b hb
    have hlocal := sosSelectedIntermediate_eq_on_retainedInnerNeighborhood
      h keep g.1 g.2
    exact ⟨hlocal b.1 hnb.1, hlocal _ hnb.2⟩
  have henergy := rebaseAxisDefectPatch_energy_of_reference_eq τ τ' F hsep href
  have hcfg : (sosSelectedInnerRebaseIndex h keep g).configuration =
      rebaseAxisDefectPatch F hsep H' := by
    rfl
  rw [hcfg]
  simpa [F, τ, τ'] using henergy

/-- The retained inner family over the recomputed intermediate. Its members are exactly the
transported states indexed by retained history defects. -/
noncomputable def sosSelectedRebasedInnerFamily
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep)) := by
  classical
  exact Finset.univ.image (sosSelectedInnerRebaseIndex h keep)

theorem sosSelectedInnerRebaseIndex_injective
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    Function.Injective (sosSelectedInnerRebaseIndex h keep) := by
  intro g k hEq
  have hsupp := congrArg
    (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep) => d.support) hEq
  have hvalSupport : g.1.val.support = k.1.val.support := by
    simpa using hsupp
  have hnonempty := h.innerSupportsNonempty g.1.val g.1.property
  obtain ⟨q, hq⟩ := hnonempty
  have hqk : q ∈ k.1.val.support := by rw [← hvalSupport]; exact hq
  have hval : g.1.val = k.1.val := by
    by_contra hne
    exact (h.innerSeparated g.1.val g.1.property k.1.val k.1.property hne
      q hq q hqk (Or.inl rfl))
  exact Subtype.ext (Subtype.ext hval)

theorem sosSelectedRebasedInnerFamily_separated
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    AxisDefectFamilySeparated (sosSelectedRebasedInnerFamily h keep) := by
  classical
  intro d hd e he hne q hq r hr
  rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
  rcases Finset.mem_image.mp he with ⟨k, -, rfl⟩
  have hgk : g ≠ k := by
    intro heq
    exact hne (congrArg (sosSelectedInnerRebaseIndex h keep) heq)
  have hq' : q ∈ g.1.val.support := by simpa using hq
  have hr' : r ∈ k.1.val.support := by simpa using hr
  simpa using h.innerSeparated g.1.val g.1.property k.1.val k.1.property
    (by
      intro heq
      exact hgk (Subtype.ext (Subtype.ext heq))) q hq' r hr'

theorem sosSelectedRebasedInnerFamily_support_mem_iff
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (q : AxisSquareTorus n Θ₁ Θ₂ 1) :
    (∃ d ∈ sosSelectedRebasedInnerFamily h keep, q ∈ d.support) ↔
      ∃ d ∈ sosSelectedInnerSubfamily h keep, q ∈ d.support := by
  classical
  constructor
  · rintro ⟨d, hd, hq⟩
    rcases Finset.mem_image.mp hd with ⟨g, -, hgd⟩
    have hSupportEq := congrArg
      (fun e : AxisTorusDefect n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep) => e.support)
      hgd
    have hqNew : q ∈ (sosSelectedInnerRebaseIndex h keep g).support := by
      rw [hSupportEq]
      exact hq
    have hq' : q ∈ g.1.val.support := by
      simpa using hqNew
    exact ⟨g.1.val, (sosSelectedInnerIndex_val_mem_iff h keep _).2 ⟨g, rfl⟩, hq'⟩
  · rintro ⟨d, hd, hq⟩
    obtain ⟨g, rfl⟩ := (sosSelectedInnerIndex_val_mem_iff h keep d).1 hd
    exact ⟨sosSelectedInnerRebaseIndex h keep g,
      Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩,
      by simpa [sosSelectedInnerRebaseIndex_support] using hq⟩

/-- Repatching the transported inner defects gives exactly the retained final surface. -/
theorem sosSelectedRebasedInnerFamily_patch_eq
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    combineAxisDefectFamily n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep)
        (sosSelectedRebasedInnerFamily h keep)
        (sosSelectedRebasedInnerFamily_separated h keep) =
      sosSelectedFinal h keep := by
  classical
  funext c
  let q : AxisSquareTorus n Θ₁ Θ₂ 1 :=
    QuotientAddGroup.mk (axisPlanePoint 1 c)
  by_cases hs : ∃ d ∈ sosSelectedRebasedInnerFamily h keep, q ∈ d.support
  · obtain ⟨d, hd, hdq⟩ := hs
    rcases Finset.mem_image.mp hd with ⟨g, -, hgd⟩
    have hdq' : q ∈ (sosSelectedInnerRebaseIndex h keep g).support := by
      rw [hgd]
      exact hdq
    have hqNew : axisPlanePoint 1 c ∈ axisSupportLift 1
        (sosSelectedInnerRebaseIndex h keep g).support := by
      change q ∈ (sosSelectedInnerRebaseIndex h keep g).support
      exact hdq'
    have hqOld : axisPlanePoint 1 c ∈ axisSupportLift 1 g.1.val.support := by
      change q ∈ g.1.val.support
      simpa using hdq'
    have hdOld : g.1.val ∈ sosSelectedInnerSubfamily h keep :=
      (sosSelectedInnerIndex_val_mem_iff h keep _).2 ⟨g, rfl⟩
    have hdNew : sosSelectedInnerRebaseIndex h keep g ∈
        sosSelectedRebasedInnerFamily h keep :=
      Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
    change combineAxisDefectFamily n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep)
        (sosSelectedRebasedInnerFamily h keep)
        (sosSelectedRebasedInnerFamily_separated h keep) c =
      rebaseAxisDefectPatch (sosSelectedInnerSubfamily h keep)
        (sosSelectedInnerSubfamily_separated h keep)
        (sosSelectedIntermediate h keep) c
    rw [combineAxisDefectFamily_eq_on_support
      (sosSelectedRebasedInnerFamily h keep)
      (sosSelectedRebasedInnerFamily_separated h keep)
      (sosSelectedInnerRebaseIndex h keep g) hdNew c hqNew]
    rw [rebaseAxisDefectPatch_eq_on_support
      (sosSelectedInnerSubfamily h keep)
      (sosSelectedInnerSubfamily_separated h keep)
      (sosSelectedIntermediate h keep) g.1.val hdOld c hqOld]
    exact sosSelectedInnerRebaseIndex_eq_on_support h keep g c hqOld
  · have hnoOld : ∀ d ∈ sosSelectedInnerSubfamily h keep, q ∉ d.support := by
      intro d hd hqd
      exact hs ((sosSelectedRebasedInnerFamily_support_mem_iff h keep q).2
        ⟨d, hd, hqd⟩)
    have hnoNew : ∀ d ∈ sosSelectedRebasedInnerFamily h keep,
        axisPlanePoint 1 c ∉ axisSupportLift 1 d.support := by
      intro d hd hds
      apply hs
      refine ⟨d, hd, ?_⟩
      simpa [q, axisSupportLift] using hds
    rw [combineAxisDefectFamily_eq_off_support
      (sosSelectedRebasedInnerFamily h keep)
      (sosSelectedRebasedInnerFamily_separated h keep) c hnoNew]
    unfold sosSelectedFinal rebaseAxisDefectPatch
    have hnone : ¬ ∃ d ∈ sosSelectedInnerSubfamily h keep,
        axisPlanePoint 1 c ∈ axisSupportLift 1 d.support := by
      rintro ⟨d, hd, hds⟩
      exact hnoOld d hd (by simpa [q, axisSupportLift] using hds)
    simp [hnone]

theorem sosSelectedInnerRebaseIndex_isSos
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (g : SosSelectedInnerIndex h keep) :
    IsSosInputSurface (sosSelectedInnerRebaseIndex h keep g).configuration := by
  exact carried_inner_rebase_antitoneIn2 h keep g.1 g.2
    (sosSelectedIntermediate_hmsos h keep)

/-- The admissible two-step history obtained by retaining exactly the selected overlap
components and transporting their inner defects to the recomputed intermediate. -/
noncomputable def sosSelectedTwoStepHistory
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    twoStepHistory n Θ₁ Θ₂ φ hφ := by
  classical
  let F := sosSelectedOuterSubfamily h keep
  let I := sosSelectedRebasedInnerFamily h keep
  let Isep := sosSelectedRebasedInnerFamily_separated h keep
  let H' := sosSelectedIntermediate h keep
  let S' := combineAxisDefectFamily n Θ₁ Θ₂ 1 H' I Isep
  have hHperiodic := sosSelectedIntermediate_periodic h keep
  have hHmsos := sosSelectedIntermediate_hmsos h keep
  have hFsep := sosSelectedOuterSubfamily_separated h keep
  have hIperiodic : ∃ M : ℕ, S' ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    let τ : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨H', hHperiodic⟩
    have hp := rebaseAxisDefectPatch_periodic I Isep τ
    have he : rebaseAxisDefectPatch I Isep H' = S' := by
      funext c
      dsimp [S']
      exact rebaseAxisDefectPatch_eq_of_reference_eq I Isep H' c rfl
    rw [← he]
    exact hp
  have houter : ∀ d ∈ F, IsHMSOSSurface d.configuration := by
    intro d hd
    exact (twoStepHistory_perDefectAdmissible h).1 d
      (Finset.mem_filter.mp hd).1
  have hinner : ∀ d ∈ I, IsSosInputSurface d.configuration := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
    exact sosSelectedInnerRebaseIndex_isSos h keep g
  have hiff := twoStepHistory_perDefectAdmissibility_iff φ hφ F hFsep
    H' hHperiodic (by rfl) I Isep S' (by rfl)
  have hSos := (hiff.2 ⟨houter, hinner⟩).2
  have houterNonempty : ∀ d ∈ F, d.support.Nonempty := by
    intro d hd
    exact h.outerSupportsNonempty d (Finset.mem_filter.mp hd).1
  have hinnerNonempty : ∀ d ∈ I, d.support.Nonempty := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
    simpa using h.innerSupportsNonempty g.1.val g.1.property
  have houterTetris : tetris 0 H' = φ.1 := sosSelectedIntermediate_tetrisImage h keep
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨H', hHperiodic⟩
  have hτ : tetris 1 τ.1 = τ.1 := by
    exact tetris_eq_self_of_antitone 1 H'
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hHperiodic.choose H'
        hHperiodic.choose_spec 1)
      (carriedHmsos_antitoneIn1 H' hHmsos)
  have hinnerTetris : tetris 1 S' = H' := by
    have h := combineAxisDefectFamily_tetrisImage 1 τ I Isep hτ (by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
      exact (sosSelectedInnerRebaseIndex h keep g).tetrisImage)
    simpa [S', τ] using h
  refine ⟨F, houterNonempty, hFsep, H', hHperiodic, hHmsos, ?_, houterTetris,
    I, hinnerNonempty, Isep, S', hIperiodic, hSos, rfl, hinnerTetris⟩
  rfl

/-- Deleting whole selected history components gives an admissible two-step history over the
recomputed intermediate. Its inner defects are the transported retained defects, their isolated
energy excesses are unchanged, and the total history excess is exactly the sum of the retained
outer and inner excesses (§3.2.1 [`sec:sos-histories`]).

* The input is a two-step history `h` over the monotone periodic reference `φ`.
* `keep` selects whole connected components of `historyOverlapGraph h`.
* The result history has the selected outer defects and recomputed intermediate, as stated by
  the first two equalities; the third clause identifies its transported inner family by `HEq`
  because the defect carrier depends on the intermediate reference.
* The fourth clause identifies the resulting final surface with the patch of those retained
  defects over the recomputed intermediate.
* The fifth clause preserves each retained inner defect's isolated excess relative to its
  intermediate reference.
* The last clause states additivity of the retained outer and inner excesses in the resulting
  history (§3.2.1 [`sec:sos-histories`]).
-/
theorem sosCarriedDeletion
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) :
    ∃ h' : twoStepHistory n Θ₁ Θ₂ φ hφ,
      h'.outerDefects = sosSelectedOuterSubfamily h keep ∧
      h'.intermediate = sosSelectedIntermediate h keep ∧
      HEq h'.innerDefects (sosSelectedRebasedInnerFamily h keep) ∧
      h'.finalSurface = sosSelectedFinal h keep ∧
      (∀ g : SosSelectedInnerIndex h keep,
        (TiltedIsing.isingEnergy n
            (sosSelectedInnerRebaseIndex h keep g).configuration : ℤ) -
            TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep) =
          (TiltedIsing.isingEnergy n g.1.val.configuration : ℤ) -
            TiltedIsing.isingEnergy n h.intermediate) ∧
      twoStepHistory.excess h' =
        (∑ d ∈ sosSelectedOuterSubfamily h keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        ∑ d ∈ sosSelectedInnerSubfamily h keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n h.intermediate) := by
  let h' := sosSelectedTwoStepHistory h keep
  have hfinal : h'.finalSurface = sosSelectedFinal h keep := by
    change combineAxisDefectFamily n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep)
      (sosSelectedRebasedInnerFamily h keep)
      (sosSelectedRebasedInnerFamily_separated h keep) = sosSelectedFinal h keep
    exact sosSelectedRebasedInnerFamily_patch_eq h keep
  refine ⟨h', rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rfl
  · exact hfinal
  · intro g
    exact sosSelectedInnerRebaseIndex_excess h keep g
  · change
      ((TiltedIsing.isingEnergy n h'.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1) +
        ((TiltedIsing.isingEnergy n h'.finalSurface : ℝ) -
          TiltedIsing.isingEnergy n h'.intermediate) = _
    rw [hfinal]
    change
      ((TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep) : ℝ) -
          TiltedIsing.isingEnergy n φ.1) +
        ((TiltedIsing.isingEnergy n (sosSelectedFinal h keep) : ℝ) -
          TiltedIsing.isingEnergy n (sosSelectedIntermediate h keep)) = _
    rw [sosSelectedIntermediate_energy h keep, sosSelectedFinal_energy h keep]

/-- If two direction-zero inverse-step supports touch or are star-adjacent on the quotient,
their reference footprints share the direction-zero dot above a common nearby transverse square
(§3.2.1 [`sec:sos-histories`]). -/
theorem sosOuterFootprints_inter_of_supportTouch
    (hφ : IsMonotoneSurface φ.1)
    (d e : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1)
    {q r : AxisSquareTorus n Θ₁ Θ₂ 0}
    (hq : q ∈ d.support) (hr : r ∈ e.support)
    (htouch : q = r ∨ AxisQuotientSqStarAdj 0 q r) :
    (axisReferenceFootprint 0 φ.1 (nbhd2 (axisSupportLift 0 d.support)) ∩
      axisReferenceFootprint 0 φ.1 (nbhd2 (axisSupportLift 0 e.support))).Nonempty := by
  obtain ⟨x, hxD, hxE⟩ : ∃ x : Square,
      x ∈ nbhd2 (axisSupportLift 0 d.support) ∧
      x ∈ nbhd2 (axisSupportLift 0 e.support) := by
    rcases htouch with hqr | hadj
    · obtain ⟨x, hxq⟩ := QuotientAddGroup.mk_surjective q
      have hxqd : x ∈ axisSupportLift 0 d.support := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.support
        rw [hxq]
        exact hq
      have hxqe : x ∈ axisSupportLift 0 e.support := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ e.support
        rw [hxq, hqr]
        exact hr
      refine ⟨x, ?_, ?_⟩
      · exact Interface.mem_nbhd2_of_sqStarDist_le hxqd (by simp [sqStarDist_eq_supDist])
      · exact Interface.mem_nbhd2_of_sqStarDist_le hxqe (by simp [sqStarDist_eq_supDist])
    · obtain ⟨x, y, hxq, hyr, hxy⟩ := hadj
      have hxqd : x ∈ axisSupportLift 0 d.support := by
        change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.support
        rw [hxq]
        exact hq
      have hyre : y ∈ axisSupportLift 0 e.support := by
        change (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ e.support
        rw [hyr]
        exact hr
      have hdist : sqStarDist x y ≤ 2 := by
        rw [sqStarDist_eq_supDist, hxy.2]
        decide
      exact ⟨x, Interface.mem_nbhd2_of_sqStarDist_le hxqd
        (by simp [sqStarDist_eq_supDist]),
        Interface.mem_nbhd2_of_sqStarDist_le hyre hdist⟩
  obtain ⟨c, hc, htop, hbottom⟩ := axisReferenceDot_exists 0 φ.1 hφ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ φ.property.choose φ.1
      φ.property.choose_spec 0) x
  let face : OrientedReferenceFace := ((c, 0), true)
  have hstep : axisPlanePoint 0 (c + TiltedIsing.unitVec 0) = axisPlanePoint 0 c := by
    simp [axisPlanePoint, TiltedIsing.unitVec]
  have hface (N : Set Square) (hN : x ∈ N) :
      face ∈ axisReferenceFootprint 0 φ.1 N := by
    refine ⟨?_, ?_, ?_⟩
    · change φ.1 c ≠ φ.1 (c + TiltedIsing.unitVec 0) ∧ φ.1 c = true
      exact ⟨by simp [htop, hbottom], htop⟩
    · simpa [face, hc] using hN
    · simpa [face, hstep, hc] using hN
  exact ⟨face, hface _ hxD, hface _ hxE⟩

/-- One independently admissible component is a genuine connected component of an actual
two-step history; its footprint uses the common oriented reference lift
(§3.2.1 [`sec:sos-histories`]). -/
structure SosIndependentHistoryComponent (n Θ₁ Θ₂ : ℕ+)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) where
  history : twoStepHistory n Θ₁ Θ₂ φ hφ
  component : (historyOverlapGraph history).ConnectedComponent

/-- The reference footprint assigned to an independent component. -/
def sosIndependentHistoryComponentFootprint
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (X : SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ) :
    Set OrientedReferenceFace := Interface.historyFootprint X.history X.component

/-- The admissible one-component history supplied by the deletion construction. -/
noncomputable def sosIndependentHistoryComponentHistory
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (X : SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ) :
    twoStepHistory n Θ₁ Θ₂ φ hφ :=
  sosSelectedTwoStepHistory X.history (fun C => C = X.component)

/-- Every retained outer defect footprint lies inside its component footprint. -/
theorem sosIndependentHistoryComponent_outerFootprint_subset
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (X : SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (a : HistoryOuterDefect (sosIndependentHistoryComponentHistory X)) :
    Interface.historyOuterFootprint X.history
        ⟨a.val, (Finset.mem_filter.mp a.property).1⟩ ⊆
      sosIndependentHistoryComponentFootprint X := by
  intro q hq
  obtain ⟨ha, hkeep⟩ := (Finset.mem_filter.mp a.property).2
  let a₀ : HistoryOuterDefect X.history := ⟨a.val, (Finset.mem_filter.mp a.property).1⟩
  have hmem : (Sum.inl a₀ : HistoryDefect X.history) ∈ X.component.supp := by
    apply (SimpleGraph.ConnectedComponent.mem_supp_iff X.component (Sum.inl a₀)).2
    simpa [sosIndependentHistoryComponentHistory, a₀] using hkeep
  exact Set.mem_iUnion₂.mpr ⟨Sum.inl a₀, hmem,
    by simpa [a₀, historyAssignedFootprint] using hq⟩

/-- The outer defects selected from a finite collection of independent history components. -/
noncomputable def sosIndependentOuterFamily {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) :=
  I.biUnion fun i => (sosIndependentHistoryComponentHistory (X i)).outerDefects

/-- Pairwise disjoint component footprints force compatibility of the union of their outer
defect families (§3.2.1 [`sec:sos-histories`]). -/
theorem sosIndependentOuterFamily_separated {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    AxisDefectFamilySeparated (sosIndependentOuterFamily I X) := by
  classical
  intro d hd e he hne q hq r hr htouch
  rcases Finset.mem_biUnion.mp hd with ⟨i, hi, hdi⟩
  rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩
  by_cases hij : i = j
  · subst j
    exact (sosIndependentHistoryComponentHistory (X i)).outerSeparated
      d hdi e hej hne q hq r hr htouch
  · obtain ⟨face, hfaceD, hfaceE⟩ :=
      sosOuterFootprints_inter_of_supportTouch hφ d e hq hr htouch
    have hfaceI : face ∈ sosIndependentHistoryComponentFootprint (X i) := by
      apply sosIndependentHistoryComponent_outerFootprint_subset (X i)
        ⟨d, hdi⟩ hfaceD
    have hfaceJ : face ∈ sosIndependentHistoryComponentFootprint (X j) := by
      apply sosIndependentHistoryComponent_outerFootprint_subset (X j)
        ⟨e, hej⟩ hfaceE
    exact (Set.disjoint_left.mp (hdisj i hi j hj hij)) hfaceI hfaceJ

/-- Every isolated outer configuration in the finite union is an HMSOS inverse step. -/
theorem sosIndependentOuterFamily_localHmsos {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ) :
    ∀ d ∈ sosIndependentOuterFamily I X, IsHMSOSSurface d.configuration := by
  classical
  intro d hd
  rcases Finset.mem_biUnion.mp hd with ⟨i, _, hdi⟩
  exact (twoStepHistory_perDefectAdmissible
    (sosIndependentHistoryComponentHistory (X i))).1 d hdi

/-- Outer defect subfamilies belonging to different independent components are disjoint as
finsets. A repeated defect would contribute one common reference face to both component
footprints, contradicting their disjointness. -/
theorem sosIndependentOuterFamily_pairwiseDisjoint {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    Set.PairwiseDisjoint (I : Set ι)
      (fun i => (sosIndependentHistoryComponentHistory (X i)).outerDefects) := by
  classical
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro d hdi hdj
  have hdi' : d ∈ sosSelectedOuterSubfamily (X i).history
      (fun C => C = (X i).component) := by
    simpa [sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using hdi
  have hdj' : d ∈ sosSelectedOuterSubfamily (X j).history
      (fun C => C = (X j).component) := by
    simpa [sosIndependentHistoryComponentHistory, sosSelectedTwoStepHistory] using hdj
  have hdOrigI := (Finset.mem_filter.mp hdi').1
  obtain ⟨q, hq⟩ := (X i).history.outerSupportsNonempty d hdOrigI
  obtain ⟨face, hfaceI, hfaceJ⟩ :=
    sosOuterFootprints_inter_of_supportTouch hφ d d hq hq (Or.inl rfl)
  have hfaceI' : face ∈ sosIndependentHistoryComponentFootprint (X i) := by
    apply sosIndependentHistoryComponent_outerFootprint_subset (X i) ⟨d, hdi⟩ hfaceI
  have hfaceJ' : face ∈ sosIndependentHistoryComponentFootprint (X j) := by
    apply sosIndependentHistoryComponent_outerFootprint_subset (X j) ⟨d, hdj⟩ hfaceJ
  exact (Set.disjoint_left.mp (hdisj i hi j hj hij)) hfaceI' hfaceJ'

private def sosAxisHistoryPoint (i : Fin 3) (c : Cube) :
    AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)

private theorem sosAxisPlanePoint_step_sqStarAdj {i j : Fin 3} (hij : i ≠ j)
    (c : Cube) : SqStarAdj (axisPlanePoint i c) (axisPlanePoint i (stepCube c j)) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp only [SqStarAdj, axisPlanePoint, stepCube, setCubeCoord, cubeCoord]
    constructor
    · intro heq
      injection heq with h₁ h₂
      all_goals omega
    · norm_num

/-- Local monotonicity of the isolated defects passes to a separated patch family.
This is the insertion direction of the one-step per-defect criterion. -/
theorem sosCombineAxisDefectFamily_antitone_of_local
    {i j : Fin 3} (hij : i ≠ j) (τ : PeriodicTorusSurface n Θ₁ Θ₂)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1))
    (hD : AxisDefectFamilySeparated D) (H : Cube → Bool)
    (hH : H = combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD)
    (hτ : AntitoneIn j τ.1)
    (hlocal : ∀ d ∈ D, AntitoneIn j d.configuration) :
    AntitoneIn j H := by
  classical
  intro c
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  let r : AxisSquareTorus n Θ₁ Θ₂ i :=
    QuotientAddGroup.mk (axisPlanePoint i (stepCube c j))
  have hstep : AxisQuotientSqStarAdj i q r := by
    exact ⟨axisPlanePoint i c, axisPlanePoint i (stepCube c j), rfl, rfl,
      sosAxisPlanePoint_step_sqStarAdj hij c⟩
  by_cases hq : ∃ d ∈ D, q ∈ d.support
  · obtain ⟨d, hd, hqd⟩ := hq
    have hqPlane : axisPlanePoint i c ∈ axisSupportLift i d.support := by
      change q ∈ d.support at hqd
      simpa [q, sosAxisHistoryPoint, axisSupportLift] using hqd
    by_cases hr : ∃ e ∈ D, r ∈ e.support
    · obtain ⟨e, he, hre⟩ := hr
      have hde : d = e := by
        by_contra hne
        exact hD d hd e he hne q hqd r hre (Or.inr hstep)
      subst e
      have hrPlane : axisPlanePoint i (stepCube c j) ∈ axisSupportLift i d.support := by
        change r ∈ d.support
        simpa [r, sosAxisHistoryPoint, axisSupportLift] using hre
      rw [hH, combineAxisDefectFamily_eq_on_support D hD d hd c hqPlane,
        combineAxisDefectFamily_eq_on_support D hD d hd (stepCube c j) hrPlane]
      exact hlocal d hd c
    · have hstepOff : combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD
          (stepCube c j) = τ.1 (stepCube c j) := by
        apply combineAxisDefectFamily_eq_off_support D hD
        intro e he hmem
        apply hr ⟨e, he, ?_⟩
        simpa [r, axisSupportLift] using hmem
      have hdOff : d.configuration (stepCube c j) = τ.1 (stepCube c j) := by
        apply axisTorusDefect_eq_off_support
        intro hmem
        apply hr ⟨d, hd, ?_⟩
        simpa [r, axisSupportLift] using hmem
      rw [hH]
      calc
        combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD (stepCube c j) =
            τ.1 (stepCube c j) := hstepOff
        _ = d.configuration (stepCube c j) := hdOff.symm
        _ ≤ d.configuration c := hlocal d hd c
        _ = combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD c := by
          rw [combineAxisDefectFamily_eq_on_support D hD d hd c hqPlane]
  · by_cases hr : ∃ e ∈ D, r ∈ e.support
    · obtain ⟨e, he, hre⟩ := hr
      have hrPlane : axisPlanePoint i (stepCube c j) ∈ axisSupportLift i e.support := by
        change r ∈ e.support
        simpa [r, sosAxisHistoryPoint, axisSupportLift] using hre
      have hqOff : combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD c = τ.1 c := by
        apply combineAxisDefectFamily_eq_off_support D hD
        intro d hd hmem
        apply hq ⟨d, hd, ?_⟩
        simpa [q, axisSupportLift] using hmem
      have heOff : e.configuration c = τ.1 c := by
        apply axisTorusDefect_eq_off_support
        intro hmem
        apply hq ⟨e, he, ?_⟩
        simpa [q, axisSupportLift] using hmem
      rw [hH]
      calc
        combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD (stepCube c j) =
            e.configuration (stepCube c j) :=
          combineAxisDefectFamily_eq_on_support D hD e he (stepCube c j) hrPlane
        _ ≤ e.configuration c := hlocal e he c
        _ = combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD c := by
          rw [heOff, hqOff]
    · have hbothOff (x : Cube) (hx : ¬ ∃ d ∈ D,
          sosAxisHistoryPoint i x ∈ d.support) :
          combineAxisDefectFamily n Θ₁ Θ₂ i τ.1 D hD x = τ.1 x := by
        apply combineAxisDefectFamily_eq_off_support D hD
        intro d hd hmem
        exact hx ⟨d, hd, by simpa [sosAxisHistoryPoint, axisSupportLift] using hmem⟩
      have hqOff := hbothOff c (by simpa [q, sosAxisHistoryPoint] using hq)
      have hrOff := hbothOff (stepCube c j) (by simpa [r, sosAxisHistoryPoint] using hr)
      rw [hH, hqOff, hrOff]
      exact hτ c

private theorem sosGraph_of_antitoneIn2 (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hmono (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hanti rfl
  have heval := congrFun heq z
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using heval

/-- The finite outer union is an HMSOS intermediate, with the same Tetris image and exact
first-stage energy sum as its component histories (§3.2.1 [`sec:sos-histories`]). -/
theorem sosIndependentOuterFamily_intermediate
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    let F := sosIndependentOuterFamily I X
    let HF := sosIndependentOuterFamily_separated I X hdisj
    let H := combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 F HF
    ∃ hHperiodic : ∃ M : ℕ, H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M,
      IsHMSOSSurface H ∧ tetris 0 H = φ.1 ∧
        (TiltedIsing.isingEnergy n H : ℝ) - TiltedIsing.isingEnergy n φ.1 =
          ∑ i ∈ I,
            ((TiltedIsing.isingEnergy n
                (sosIndependentHistoryComponentHistory (X i)).intermediate : ℝ) -
              TiltedIsing.isingEnergy n φ.1) := by
  classical
  dsimp only
  let F := sosIndependentOuterFamily I X
  let hF := sosIndependentOuterFamily_separated I X hdisj
  let H := combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 F hF
  have hperiodic : ∃ M : ℕ, H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    let h := rebaseAxisDefectPatch_periodic F hF φ
    have he : rebaseAxisDefectPatch F hF φ.1 = H := by
      funext c
      exact rebaseAxisDefectPatch_eq_of_reference_eq F hF φ.1 c rfl
    rw [← he]
    exact h
  have hanti₁ : AntitoneIn 1 H :=
    sosCombineAxisDefectFamily_antitone_of_local (i := 0) (j := 1) (by decide)
      φ F hF H rfl hφ.2.1 (by
        intro d hd
        rcases Finset.mem_biUnion.mp hd with ⟨i, hi, hdi⟩
        exact carriedHmsos_antitoneIn1 d.configuration
          ((twoStepHistory_perDefectAdmissible
            (sosIndependentHistoryComponentHistory (X i))).1 d hdi))
  have hanti₂ : AntitoneIn 2 H :=
    sosCombineAxisDefectFamily_antitone_of_local (i := 0) (j := 2) (by decide)
      φ F hF H rfl hφ.2.2 (by
        intro d hd
        rcases Finset.mem_biUnion.mp hd with ⟨i, hi, hdi⟩
        exact carriedHmsos_antitoneIn2 d.configuration
          ((twoStepHistory_perDefectAdmissible
            (sosIndependentHistoryComponentHistory (X i))).1 d hdi))
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hperiodic.choose H
    hperiodic.choose_spec 2
  have hHmsos : IsHMSOSSurface H := by
    refine ⟨sosGraph_of_antitoneIn2 H hends hanti₂, ?_⟩
    exact columnHeight_antitone_x2 H hends hanti₁
  have hTetris : tetris 0 H = φ.1 := by
    apply combineAxisDefectFamily_tetrisImage 0 φ F hF
    · exact tetris_eq_self_of_antitone 0 φ.1
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ φ.property.choose φ.1
          φ.property.choose_spec 0) hφ.1
    · intro d hd
      rcases Finset.mem_biUnion.mp hd with ⟨i, hi, hdi⟩
      exact d.tetrisImage
  have hEnergyInt : (TiltedIsing.isingEnergy n H : ℤ) -
      TiltedIsing.isingEnergy n φ.1 =
        ∑ d ∈ F, ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
          TiltedIsing.isingEnergy n φ.1) := by
    simpa [H] using combineAxisDefectFamily_energy φ F hF
  have hEnergyIntTotal : (TiltedIsing.isingEnergy n H : ℤ) -
      TiltedIsing.isingEnergy n φ.1 =
        ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).intermediate : ℤ) -
            TiltedIsing.isingEnergy n φ.1) := by
    rw [hEnergyInt]
    calc
      (∑ d ∈ F, ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
          TiltedIsing.isingEnergy n φ.1)) =
          ∑ i ∈ I, ∑ d ∈ (sosIndependentHistoryComponentHistory (X i)).outerDefects,
            ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
              TiltedIsing.isingEnergy n φ.1) := by
        dsimp [F, sosIndependentOuterFamily]
        exact Finset.sum_biUnion (sosIndependentOuterFamily_pairwiseDisjoint I X hdisj)
      _ = ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).intermediate : ℤ) -
            TiltedIsing.isingEnergy n φ.1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hEi := sosSelectedIntermediate_energy (X i).history
          (fun C => C = (X i).component)
        exact_mod_cast hEi.symm
  have hEnergy : (TiltedIsing.isingEnergy n H : ℝ) -
      TiltedIsing.isingEnergy n φ.1 =
        ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1) := by
    exact_mod_cast hEnergyIntTotal
  · exact ⟨hperiodic, hHmsos, hTetris, hEnergy⟩

end

end TiltedIsing.Impl.Sos

end
