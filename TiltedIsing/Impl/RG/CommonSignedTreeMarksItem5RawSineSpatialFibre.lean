-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport

/-! # Signed spatial fibre on a complete mixed source color -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- On the original spatial support of a complete Wick history, sum exactly
one signed displacement choice per ordinary slope child. The other raw
children keep their absolute positions, so this also applies to a fixed
nonempty allocated source word without a field translation law. -/
theorem wickHistory_sum_spatialRawSineFibre {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (s : ℝ)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (x : {x : Fin (r + 1) → Pt // x root = 0}) (t : Pt)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (((sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient).rescaleJets s).value) :
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root (wickSinePivot L pivot)
    let translate (v : Fin (q + q + n) → JetLeg × Pt) :=
      fun k => ((v k).1, (v k).2 + t)
    let z := translate (e.symm (fun i => (y i).val, x)).val
    let M := sourceRGRawMaskedInput d mask K
    let C₁ (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let C₂ (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
    let l i k := (z ((d.words i).get k)).1
    let A i := (L i).elim (M i (l i) (fun k => (z ((d.words i).get k)).2))
      (fun leaf => if mask i (l i) then leaf.amplitude else 0)
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      sineWickCovariance g (wickSineAxis L (C₁ i)) (wickSineAxis L (C₂ j))
        (z (C₁ i)) (z (C₂ j))
    (∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
    (∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
      let z' := translate ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val
      jetKernelOneStepInputProduct d M z' *
        renormalizedVertexBBFChannel d (fun i j => g (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val) =
      (∏ i, A i) * renormalizedVertexBBFChannel d E h.1.val h.2.val := by
  intro e translate z M C₁ C₂ l A E htags
  have hpositions (i : Fin (r + 1)) (k : Fin (d.words i).length) :
      (z ((d.words i).get k)).2 = ((y i).val.val k).2 + x.val i + t :=
    congrArg (fun a : JetLeg × Pt => a.2 + t)
      (jetKernelOneStepSpatialEquiv_symm_word d root (wickSinePivot L pivot)
        (fun i => (y i).val) x i k)
  have hcenter (i : Fin (r + 1)) (leaf : WickSineLeaf d i) (hi : L i = some leaf) :
      (z ((d.words i).get leaf.moving)).2 = (z ((d.words i).get leaf.fixed)).2 := by
    have hm : ((y i).val.val leaf.moving).2 = 0 := by
      simpa only [wickSineRelativeCenter, hi, Option.elim_some] using (y i).property
    have hf : ((y i).val.val leaf.fixed).2 = 0 := by
      simpa only [wickSinePivot, hi, Option.elim_some] using (y i).val.property
    rw [hpositions, hpositions, hm, hf]
  have hsite (o : Option (Fin 2)) (a : Pt) (b : Bool) :
      sineWickSite o a b + t = sineWickSite o (a + t) b := by
    cases o <;> cases b <;> simp [sineWickSite, sub_eq_add_neg, add_right_comm]
  have hshift (v : Fin (q + q + n) → JetLeg × Pt) (u w : Fin q → Bool) :
      translate (wickSineDisplaced (wickSineAxis L) v u w) =
        wickSineDisplaced (wickSineAxis L) (translate v) u w := by
    funext k
    apply Prod.ext
    · rfl
    · exact hsite _ _ _
  let F (u w : Fin q → Bool) :=
    let z' := wickSineDisplaced (wickSineAxis L) z u w
    jetKernelOneStepInputProduct d M z' *
      renormalizedVertexBBFChannel d (fun i j => g (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val
  let u (b : (i : Fin (r + 1)) → wickSineChoice (L i)) (i : Fin q) :=
    wickSineOccurrenceChoice L b (C₁ i)
  let v (b : (i : Fin (r + 1)) → wickSineChoice (L i)) (j : Fin q) :=
    wickSineOccurrenceChoice L b (C₂ j)
  calc
    _ = ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i), F (u b) (v b) := by
      apply Finset.sum_congr rfl
      intro b _
      apply congrArg (fun z' => jetKernelOneStepInputProduct d M z' *
        renormalizedVertexBBFChannel d (fun i j => g (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val)
      exact (congrArg translate (wickSineSpatialSupportEquiv_symm_sites L root pivot y b x)).trans
        (hshift _ (u b) (v b))
    _ = _ := (wickSineChoice_sum L F).trans
      (wickHistory_sum_maskedRawSineFibre s h mask K L g z hK hcenter htags)

end TiltedIsing.Impl.RG.Packet3
