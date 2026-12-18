-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing

/-! # Reindexing a Wick placement pinned at a retained field -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- With the pin at a field, every allocated source offset is free.
The field pin fixes its own child's center, including when that child
receives no sources. -/
@[expose] noncomputable def routeBFieldPinnedPlacementEquiv
    {r N m : ℕ} (A : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin m → Fin r) :
    ({z : Fin N → JetLeg × Pt // (z ((A.words root).get (pivot root))).2 = 0} ×
      (Fin m → CoefficientRgEdge)) ≃
    (((v : Fin r) →
      {z : Fin (A.words v).length → JetLeg × Pt // (z (pivot v)).2 = 0} ×
        ({l : Fin m // owner l = v} → CoefficientRgEdge)) ×
      {x : Fin r → Pt // x root = 0}) :=
  let E := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) A root pivot
  let fibres := Equiv.piCongrFiberwise (f := owner)
    (fun v => Equiv.refl ({l : Fin m // owner l = v} → CoefficientRgEdge))
  (E.prodCongr (Equiv.refl _)).trans
    { toFun := fun ((z,x),e) =>
        (fun v => (z v, fibres (fun l => item5TranslateSource (-x.val (owner l)) (e l)) v), x)
      invFun := fun (y,x) =>
        ((fun v => (y v).1,x),
          fun l => item5TranslateSource (x.val (owner l)) ((y (owner l)).2 ⟨l,rfl⟩))
      left_inv := by
        rintro ⟨⟨z,x⟩,e⟩
        refine Prod.ext rfl (funext fun l => ?_)
        change item5TranslateSource (x.val (owner l))
          (item5TranslateSource (-x.val (owner l)) (e l)) = e l
        unfold item5TranslateSource
        rw [item5SourceAt_anchor, item5SourceAt_direction, add_assoc, neg_add_cancel, add_zero,
          item5SourceAt_reconstruct]
      right_inv := by
        rintro ⟨y,x⟩
        refine Prod.ext (funext fun v => Prod.ext rfl (funext fun l => ?_)) rfl
        obtain ⟨l,hl⟩ := l
        subst v
        change item5TranslateSource (-x.val (owner l))
          (item5TranslateSource (x.val (owner l)) ((y (owner l)).2 ⟨l,rfl⟩)) = _
        unfold item5TranslateSource
        rw [item5SourceAt_anchor, item5SourceAt_direction, add_assoc, add_neg_cancel, add_zero,
          item5SourceAt_reconstruct] }

/-- The inverse restores the original occurrence order and adds the
allocated child's center to both fields and sources. -/
theorem routeBFieldPinnedPlacementEquiv_symm_word
    {r N m : ℕ} (A : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin m → Fin r)
    (y : (v : Fin r) →
      {z : Fin (A.words v).length → JetLeg × Pt // (z (pivot v)).2 = 0} ×
        ({l : Fin m // owner l = v} → CoefficientRgEdge))
    (x : {x : Fin r → Pt // x root = 0}) :
    let w := (routeBFieldPinnedPlacementEquiv A root pivot owner).symm (y,x)
    (∀ v k, w.1.val ((A.words v).get k) = (((y v).1.val k).1, ((y v).1.val k).2 + x.val v)) ∧
    (∀ l, w.2 l = item5TranslateSource (x.val (owner l)) ((y (owner l)).2 ⟨l,rfl⟩)) := by
  intro w
  exact ⟨jetKernelOneStepSpatialEquiv_symm_word A root pivot (fun v => (y v).1) x, fun _ => rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
