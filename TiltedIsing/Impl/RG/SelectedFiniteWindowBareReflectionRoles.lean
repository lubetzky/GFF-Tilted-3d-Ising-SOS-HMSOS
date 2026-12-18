-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareChiralitySwap
public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedBalancedRoleTransport

/-! # Retained occurrence transport under the bare chirality swap -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Packet3

/-- The original-slot chirality swap as a permutation of the indices
used to enumerate balanced retained selections. -/
@[expose] noncomputable def finiteWindow_bareReflectionEnum (r : ℕ) :
    Equiv.Perm (ReferenceUVBareSlot r 0) :=
  let E := jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)
  E.symm.trans ((finiteWindow_bareChiralitySwapSlots r).trans E)

/-- Transport the retained subset without merging occurrences that have
the same site or field label. -/
@[expose] noncomputable def finiteWindow_bareReflectionSelection (r f : ℕ) :
    Equiv.Perm {s // s ∈ referenceUV_bareSelections r 0 f} :=
  (finiteWindow_bareReflectionEnum r).finsetCongr.subtypeEquiv
    (fun s => (finiteWindow_bareSelections_exchange_iff r f s).symm)

/-- The reflected selection's retained enumeration is related to the
old enumeration by a permutation of the retained occurrence indices.
Its effect on the actual field labels is chirality exchange. -/
theorem finiteWindow_bareReflection_retainedTransport {r f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r 0 f}) :
    let s' := finiteWindow_bareReflectionSelection r f s
    ∃ p : Equiv.Perm (Fin f), ∀ i,
      referenceUV_bareRetainedSlot s' (p i) =
        finiteWindow_bareChiralitySwapSlots r (referenceUV_bareRetainedSlot s i) ∧
      referenceUV_bareRetainedWord Fin.elim0 s' (p i) =
        (!(referenceUV_bareRetainedWord Fin.elim0 s i).1,
          (referenceUV_bareRetainedWord Fin.elim0 s i).2) := by
  classical
  intro s'
  let E := jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)
  let e := finiteWindow_bareReflectionEnum r
  let a := referenceUV_bareRole s.val
  let b := referenceUV_bareRole s'.val
  have hab (i) : b (e i) = a i := finiteWindow_bareRole_exchange r s.val i
  have hs := (Finset.mem_filter.mp s.property).2
  have hs' := (Finset.mem_filter.mp s'.property).2
  let p := uvRoleFibreTransport a b e hab .external hs.2 hs'.2
  have hRead (u : {s // s ∈ referenceUV_bareSelections r 0 f}) (i : Fin f) :
      referenceUV_bareRetainedSlot u i =
        E.symm (firstTreeRoleFibreEnum (referenceUV_bareRole u.val) .external
          (Finset.mem_filter.mp u.property).2.2 i).val := by
    have hu := (Finset.mem_filter.mp u.property).2
    change E.symm (firstTreeBalancedRoleEnum (referenceUV_bareRole u.val) hu.1
      (Fin.natAdd _ (Fin.cast hu.2.symm i))) = _
    apply congrArg E.symm
    have hSlot {N n : ℕ} (role : Fin N → FirstTreeFieldRole)
        (hB : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
        (hE : firstTreeRoleCount role .external = n) (k : Fin n) :
        firstTreeBalancedRoleEnum role hB (Fin.natAdd _ (Fin.cast hE.symm k)) =
          (firstTreeRoleFibreEnum role .external hE k).val := by
      subst n
      simp only [Fin.cast_eq_self, firstTreeBalancedRoleEnum, Equiv.trans_apply,
        Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.refl_apply,
        Sum.map_inr, firstTreeRoleSumEquiv, Equiv.sigmaFiberEquiv]
      rfl
    exact hSlot _ hu.1 hu.2 i
  refine ⟨p, fun i => ?_⟩
  have hi : referenceUV_bareRetainedSlot s' (p i) =
      finiteWindow_bareChiralitySwapSlots r (referenceUV_bareRetainedSlot s i) := by
    rw [hRead, hRead, uvRoleFibreTransport_slot a b e hab .external hs.2 hs'.2]
    exact E.symm_apply_apply _
  refine ⟨hi, ?_⟩
  have hLabels := finiteWindow_bareChiralitySwapSlots_labels (referenceUV_bareRetainedSlot s i)
  unfold referenceUV_bareRetainedWord
  dsimp only
  rw [hi]
  simp only [hLabels.2.1, hLabels.2.2]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
