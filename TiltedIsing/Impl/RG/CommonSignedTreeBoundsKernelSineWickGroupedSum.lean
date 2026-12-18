-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFibreSites

import Mathlib.Tactic

/-! # Signed reindexing of the complete spatial sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

private theorem tsum_eq_grouped_on_support {Z Y B : Type*} [Fintype B]
    (S : Z → Prop) (e : Y × B ≃ {z : Z // S z})
    (A : Z → ℂ) (hA : Summable A) (hzero : ∀ z, ¬ S z → A z = 0) :
    (∑' z, A z) = ∑' y : Y, ∑ b : B, A (e (y, b)).val := by
  have hsub : Summable (fun z : {z : Z // S z} => A z.val) :=
    hA.comp_injective Subtype.val_injective
  have hp : Summable (fun z : Y × B => A (e z).val) := e.summable_iff.mpr hsub
  calc
    _ = ∑' z : {z : Z // S z}, A z.val := by
      let V : Set Z := {z | S z}
      change (∑' z, A z) = ∑' z : V, A z.val
      rw [tsum_subtype V A]
      apply tsum_congr
      intro z
      change A z = Set.indicator V A z
      by_cases h : z ∈ V
      · simp [h]
      · simp [h, hzero z (show ¬ S z from h)]
    _ = ∑' z : Y × B, A (e z).val := (e.tsum_eq (fun z => A z.val)).symm
    _ = _ := by
      rw [hp.tsum_prod' (fun _ => Summable.of_finite)]
      simp only [tsum_fintype]

/-- Restrict a convergent signed term to the true slope support and
group its displaced sites at each centered position. The summable
integrand may already include a complete-label mask, a fixed external
position restriction or a fixed-trim sampler. Only the original
support and absolute convergence of that integrand are needed. -/
theorem wickSineSpatialSupport_tsum_eq_grouped {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length) :
    let k := wickSinePivot L pivot
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root k
    let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z ((d.words root).get (k root))).2 = 0}
    let Y := (i : Fin (r + 1)) → {y : {y : Fin (d.words i).length → JetLeg × Pt //
      (y (k i)).2 = 0} // wickSineRelativeCenter (L i) y.val}
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let S (z : Z) := ∀ i, wickSineRelativeSupport (L i) ((e z).1 i).val
    ∀ (A : Z → ℂ), Summable A → (∀ z, ¬ S z → A z = 0) →
      (∑' z, A z) =
        ∑' u : Y × X, ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
          A (((wickSineSpatialSupportEquiv L root pivot).symm (u.1, b, u.2)).val) := by
  intro k e Z Y X S A hA hzero
  let B := (i : Fin (r + 1)) → wickSineChoice (L i)
  let E : (Y × X) × B ≃ {z : Z // S z} :=
    ((Equiv.prodAssoc Y X B).trans (Equiv.prodCongr (Equiv.refl Y) (Equiv.prodComm X B))).trans
      (wickSineSpatialSupportEquiv L root pivot).symm
  exact tsum_eq_grouped_on_support S E A hA hzero

end TiltedIsing.Impl.RG.Packet3
