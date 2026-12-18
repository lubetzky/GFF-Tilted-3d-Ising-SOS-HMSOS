-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponents

import TiltedIsing.Impl.RG.CoefficientRgRawKernelSpatial
import Mathlib.Tactic

/-! # The centered input masses of the grouped sine row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

section Row

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- After the signed displacement sum there is one centered relative
configuration for a slope leaf in a specified occurrence ordering. -/
@[expose] def WickSineLeaf.center {i : Fin (r + 1)} (leaf : WickSineLeaf d i) :
    {y : Fin (d.words i).length → JetLeg × Pt // (y leaf.fixed).2 = 0} :=
  ⟨fun k => (jetQuadraticWord leaf.flavor JetMultiIndex.zero
    (leaf.order.symm (Fin.cast leaf.length_eq k)), 0), rfl⟩

/-- The centered relative word is determined by its complete labels and
by the two coincident positions. -/
theorem WickSineLeaf.eq_center_of_matching {i : Fin (r + 1)} (leaf : WickSineLeaf d i)
    (y : {y : Fin (d.words i).length → JetLeg × Pt // (y leaf.fixed).2 = 0})
    (hpos : (y.val leaf.moving).2 = 0)
    (htags : (fun k : Fin 2 => (y.val (Fin.cast leaf.length_eq.symm (leaf.order k))).1) =
      jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    y = leaf.center := by
  apply Subtype.ext
  funext k
  apply Prod.ext
  · simpa only [WickSineLeaf.center, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
      using congrFun htags (leaf.order.symm (Fin.cast leaf.length_eq k))
  · change (y.val k).2 = 0
    have hcases (k : Fin (d.words i).length) : k = leaf.fixed ∨ k = leaf.moving := by
      have hn := fun he => leaf.fixed_ne_moving (Fin.cast_injective leaf.length_eq he)
      have hw (a b c : Fin 2) (hne : b ≠ c) : a = b ∨ a = c := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      rcases hw (Fin.cast leaf.length_eq k) (Fin.cast leaf.length_eq leaf.fixed)
        (Fin.cast leaf.length_eq leaf.moving) hn with he | he
      · exact Or.inl (Fin.cast_injective leaf.length_eq he)
      · exact Or.inr (Fin.cast_injective leaf.length_eq he)
    rcases hcases k with rfl | rfl
    · exact y.property
    · exact hpos

/-- On the center word the slope amplitude has exactly the coefficient
norm, including the exterior and orientation phases. -/
theorem WickSineLeaf.norm_amplitude {i : Fin (r + 1)} (leaf : WickSineLeaf d i) :
    ‖leaf.amplitude‖ = ‖leaf.coefficient‖ := by
  have hsign : ‖(Equiv.Perm.sign leaf.order : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign leaf.order) with h | h <;> simp [h]
  have hI : ‖(if leaf.moveBlack then -Complex.I else Complex.I)‖ = 1 := by
    cases leaf.moveBlack <;> simp
  rw [WickSineLeaf.amplitude, norm_mul, norm_mul, hsign, hI, mul_one, mul_one]

/-- Relative coefficients used after grouping the sine sites. Ordinary
inputs keep their original mask and relative kernel. A slope keeps
its mask and phase and is supported at the center word. -/
@[expose] noncomputable def wickSineCenteredInput
    {p : Fin 2 → ℝ × ℝ} (s : ℝ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) {i : Fin (r + 1)}
    (leaf : Option (WickSineLeaf d i)) (pivot : Fin (d.words i).length) :
    {y : Fin (d.words i).length → JetLeg × Pt //
      (y (leaf.elim pivot WickSineLeaf.fixed)).2 = 0} → ℂ :=
  match leaf with
  | none => fun y => jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
      i (fun k => (y.val k).1) (fun k => (y.val k).2)
  | some leaf => fun y =>
      if y = leaf.center ∧ mask i (fun k => (leaf.center.val k).1) then leaf.amplitude else 0

/-- On a centered slope the spatial weight equals one. Summing over all
relative positions and labels gives the coefficient mass when the
compatible ordered labels pass the mask. -/
theorem wickSineCenteredInput_mass_of_some {p : Fin 2 → ℝ × ℝ}
    (s κ : ℝ) (hs : 0 ≤ s)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) {i : Fin (r + 1)}
    (leaf : WickSineLeaf d i) (pivot : Fin (d.words i).length) :
    let A (y : {y : Fin (d.words i).length → JetLeg × Pt // (y leaf.fixed).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
        ‖wickSineCenteredInput s mask K (some leaf) pivot y‖
    HasSum A (if mask i (fun k => (leaf.center.val k).1) then ‖leaf.coefficient‖ else 0) := by
  intro A
  have hzero :
      wickSpatialLength (wickSpatialSites s (fun k => (leaf.center.val k).2)) = 0 := by
    rw [wickSpatialLength_sites_eq_of_degree_le_four (by rw [leaf.length_eq]; decide) s hs]
    simp [WickSineLeaf.center, jetPositionDiameter, rgIntegerDisplacement]
  apply (hasSum_ite_eq leaf.center
    (if mask i (fun k => (leaf.center.val k).1) then ‖leaf.coefficient‖ else 0)).congr_fun
  intro y
  by_cases hy : y = leaf.center
  · subst y
    by_cases hm : mask i (fun k => (leaf.center.val k).1) <;>
      simp [A, hzero, wickSineCenteredInput, hm, WickSineLeaf.norm_amplitude]
  · simp [A, wickSineCenteredInput, hy]

/-- The absolute input factor of a signed fibre is evaluated entirely
in the centered relative words. The exact Fermi character of an
ordinary child has unit modulus. -/
theorem wickSineCenteredInput_norm_eq_of_spatial
    {p : Fin 2 → ℝ × ℝ} (s : ℝ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (x : {x : Fin (r + 1) → Pt // x root = 0}) (i : Fin (r + 1)) :
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root (wickSinePivot L pivot)
    let z := (e.symm (fun i => (y i).val, x)).val
    let l k := (z ((d.words i).get k)).1
    let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
    (∀ leaf, L i = some leaf →
      (fun k : Fin 2 => l (Fin.cast leaf.length_eq.symm (leaf.order k))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
    ‖(L i).elim (M i l (fun k => (z ((d.words i).get k)).2))
      (fun leaf => if mask i l then leaf.amplitude else 0)‖ =
      ‖wickSineCenteredInput s mask K (L i) (pivot i) (y i).val‖ := by
  intro e z l M htags
  have hz (k : Fin (d.words i).length) :
      z ((d.words i).get k) = (((y i).val.val k).1, ((y i).val.val k).2 + x.val i) :=
    jetKernelOneStepSpatialEquiv_symm_word d root (wickSinePivot L pivot) (fun i => (y i).val) x i k
  have hl : l = fun k => ((y i).val.val k).1 := by
    funext k
    have hk := congrArg Prod.fst (hz k)
    exact hk
  have hp : (fun k => (z ((d.words i).get k)).2) = fun k => ((y i).val.val k).2 + x.val i :=
    funext fun k => congrArg Prod.snd (hz k)
  rw [hl, hp]
  rw [hl] at htags
  have work (leaf : Option (WickSineLeaf d i))
      (Y : {Y : {Y : Fin (d.words i).length → JetLeg × Pt //
        (Y (leaf.elim (pivot i) WickSineLeaf.fixed)).2 = 0} //
        wickSineRelativeCenter leaf Y.val})
      (htag : ∀ a, leaf = some a →
        (fun k : Fin 2 => (Y.val.val (Fin.cast a.length_eq.symm (a.order k))).1) =
          jetQuadraticWord a.flavor JetMultiIndex.zero) :
      let α k := (Y.val.val k).1
      ‖leaf.elim (M i α (fun k => (Y.val.val k).2 + x.val i))
        (fun a => if mask i α then a.amplitude else 0)‖ =
        ‖wickSineCenteredInput s mask K leaf (pivot i) Y.val‖ := by
    intro α
    cases leaf with
    | none =>
      exact jetKernelOneStepMaskedInput_norm_translate d mask
        (fun i => (K i).rescaleJets s) i α (fun k => (Y.val.val k).2) (x.val i)
    | some a =>
      have hEq := a.eq_center_of_matching Y.val Y.property (htag a rfl)
      simp only [α, Option.elim_some, wickSineCenteredInput, hEq, true_and]
  exact work (L i) (y i) htags

end Row

end TiltedIsing.Impl.RG.Packet3
