-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBranch

import Mathlib.Tactic

/-! # Placement cutoffs for the signed sine fibres -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The internal placement of a completed sine label at one choice of
its contracted displacement bits. -/
def item5SineInternalPlacement {q n : ℕ}
    (axis : Fin (q + q + n) → Option (Fin 2)) (z : Fin (q + q + n) → JetLeg × Pt)
    (u v : Fin q → Bool) : Fin (q + q) → JetLeg × Pt :=
  fun i => wickSineDisplaced axis z u v (Fin.castAdd n i)

/-- Restrict positions without splitting any signed summand of this
complete label. The constant membership bit selects the complete
label itself, as in a range cutoff before signed displacement. -/
def Item5SineFibreSelected {q n : ℕ}
    (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (axis : Fin (q + q + n) → Option (Fin 2)) (z : Fin (q + q + n) → JetLeg × Pt)
    (keep : Bool) : Prop :=
  ∀ u v, item5SineInternalPlacement axis z u v ∈ Z ↔ keep = true

/-- The raw placement mask gives exactly the centered selected-child
term when it selects a complete signed fibre. This identity keeps
all signed displacements together before any norm is used. -/
theorem item5_sine_wickChildChange_on_selected_fibre {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (t : h.1.val → ℝ)
    (axis : Fin (q + q + n) → Option (Fin 2)) (z : Fin (q + q + n) → JetLeg × Pt)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (keep : Bool)
    (hZ : Item5SineFibreSelected Z axis z keep)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (K K' : Fin (r + 1) → ℂ) (i : Fin (r + 1)) :
    let l := fun b : Fin q => Fin.castAdd n (Fin.castAdd q b)
    let r := fun d : Fin q => Fin.castAdd n (Fin.natAdd q d)
    let C (u v : Fin q → Bool) : Matrix (Fin q) (Fin q) ℂ := fun b d =>
      g ((z (l b)).1, sineWickSite (axis (l b)) (z (l b)).2 (u b))
        ((z (r d)).1, sineWickSite (axis (r d)) (z (r d)).2 (v d))
    let E : Matrix (Fin q) (Fin q) ℂ := fun b d =>
      sineWickCovariance g (axis (l b)) (axis (r d)) (z (l b)) (z (r d))
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      if item5SineInternalPlacement axis z u v ∈ Z then
        ((∏ b, (sineWickWeight (axis (l b)) (u b) : ℂ)) *
          (∏ d, (sineWickWeight (axis (r d)) (v d) : ℂ))) *
          item5WickChildChange a h t (C u v) K K' i
      else 0) =
      if keep then item5WickChildChange a h t E K K' i else 0 := by
  classical
  intro l r C E
  have hmem (u v : Fin q → Bool) : item5SineInternalPlacement axis z u v ∈ Z ↔
      keep = true := hZ u v
  simp only [hmem]
  cases keep with
  | false => simp
  | true =>
    simp only [ite_true]
    exact item5_wickChildChange_sum_displacements a h t
      (fun b u => (sineWickWeight (axis (l b)) u : ℂ))
      (fun d v => (sineWickWeight (axis (r d)) v : ℂ))
      (fun b d u v => g ((z (l b)).1, sineWickSite (axis (l b)) (z (l b)).2 u)
        ((z (r d)).1, sineWickSite (axis (r d)) (z (r d)).2 v)) K K' i

/-- A nonempty finite site window cannot be closed under both sites
around every center. Taking a cutoff on centers before evaluating
the signed pair avoids this restriction. -/
theorem item5_no_nonempty_finite_sine_site_window_closed (Z : Finset Pt) (hne : Z.Nonempty) :
    ¬ ∀ x : Pt, sineWickSite (some 0) x false ∈ Z ↔ sineWickSite (some 0) x true ∈ Z := by
  intro h
  obtain ⟨z, hz, hmax⟩ := Z.exists_max_image Prod.fst hne
  let x : Pt := z + (1, 0)
  have hminus : sineWickSite (some 0) x false = z := by
    simp [sineWickSite, sineAxis, x]
  have hplus := (h x).mp (hminus.symm ▸ hz)
  have hb := hmax _ hplus
  simp [sineWickSite, sineAxis, x] at hb

/-- Keeping one of the sites can change a zero central difference
into a nonzero one even for a constant line. -/
theorem item5_sine_site_cutoff_changes_constant :
    (∑ b : Bool, sineWickWeight (some 0) b) = 0 ∧
    (∑ b : Bool, if sineWickSite (some 0) (0 : Pt) b = (1, 0)
      then sineWickWeight (some 0) b else 0) = 1 / 2 := by
  norm_num [Fintype.sum_bool, sineWickWeight, sineWickSite, sineAxis]

end TiltedIsing.Impl.RG.Packet3
