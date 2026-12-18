-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldPinnedPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import all TiltedIsing.Impl.RG.RouteBReferenceRootedChild
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement

/-! # Signed incoming coefficients in the retained-field placement -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Reconstruct the child of a field-pinned matching with its actual
mask and its ordered source allocation. The complete word translates
by its own child center and contributes its Fermi character there. -/
theorem routeB_fieldPinnedInputProduct_of_covariant
    {p : Fin 2 → ℝ × ℝ} {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f)) (root : Fin r)
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin m → Fin r)
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (y : (v : Fin r) →
      {z : Fin (A.words v).length → JetLeg × Pt // (z (pivot v)).2 = 0} ×
        ({l : Fin m // owner l = v} → CoefficientRgEdge))
    (x : {x : Fin r → Pt // x root = 0}) :
    let w := (routeBFieldPinnedPlacementEquiv A root pivot owner).symm (y,x)
    let e := List.ofFn w.2
    let own := owner ∘ Fin.cast List.length_ofFn
    let a v k := ((y v).1.val k).1
    let z v k := ((y v).1.val k).2
    jetKernelOneStepInputProduct A (sourceRGRawMaskedInput A mask (fun v => U (subword e own v))) w.1.val =
      (∏ v, sourceRGRawMaskedInput A mask (fun v => U ((item5AllocationSlots owner v).map (y v).2))
        v (a v) (z v)) *
      ∏ v, renormalizedLatticeCharacter (jetWordMomentum p (a v)) (x.val v) := by
  classical
  intro w e own a z
  obtain ⟨hField,hSource⟩ := routeBFieldPinnedPlacementEquiv_symm_word A root pivot owner y x
  change (∀ v k, w.1.val ((A.words v).get k) = (a v k,z v k + x.val v)) at hField
  change (∀ l, w.2 l = item5TranslateSource (x.val (owner l)) ((y (owner l)).2 ⟨l,rfl⟩)) at hSource
  have hWord (v : Fin r) :
      subword e own v = ((item5AllocationSlots owner v).map (y v).2).map (physicalT2ShiftEdge (x.val v)) := by
    have hSlots := item5AllocationSlots_cast (n := e.length) List.length_ofFn owner v
    change item5AllocationSlots own v = _ at hSlots
    rw [item5_subword_eq_allocationSlots, hSlots, List.map_map, List.map_map]
    apply List.map_congr_left
    intro l _
    obtain ⟨l,hl⟩ := l
    subst v
    simp only [Function.comp_apply, e, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
    rw [hSource, rootedChild_translate_source]
  rw [jetKernelOneStepInputProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  simp only [hField v]
  by_cases hm : mask v (a v)
  · simpa only [sourceRGRawMaskedInput, hm, ite_true, hWord v] using
      hU (x.val v) ((item5AllocationSlots owner v).map (y v).2) _ (a v) (z v)
  · simp only [sourceRGRawMaskedInput, hm, ite_false, zero_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
