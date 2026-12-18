-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass

/-! # The lattice mask at the fixed incoming plane word -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Once the fully ordered jet colours match, the lattice mask is exactly the
complemented Boolean word and the lattice charge condition is exactly neutrality
of the fixed plane word. The local permutation only reorders the charge sum. -/
theorem routeB_orderedWordMask_neutral_iff
    (D : AdaptedInfraredCutoffData) {r : ℕ} (a : JetKernelOneStepColorDatum r) (v : Fin r)
    (π : Equiv.Perm (Fin (a.degree v+2))) (β : Fin (a.degree v+2) → Bool × Bool)
    (lab : Fin (a.family.words v).length → Fin 4)
    (hColour : ∀ l, planeColourOfLabel D (lab (Fin.cast (a.length v).symm l)) = β (π l)) :
    (a.mask v (fun l => (lab l, JetMultiIndex.zero)) ∧
      (∑ l, referenceFlavorCharge (lab l)) = 0) ↔
    (∀ l, a.color v l = !(β (π l)).2) ∧ PlaneFlavourNeutral D β := by
  let e := finCongr (a.length v)
  have hColor (l : Fin (a.family.words v).length) :
      decide ((lab l).val % 2 = 0) = !(β (π (e l))).2 := by
    have h := congrArg Prod.snd (hColour (e l))
    change (!(decide ((lab (e.symm (e l))).val % 2 = 0))) = (β (π (e l))).2 at h
    rw [Equiv.symm_apply_apply] at h
    rw [← h, Bool.not_not]
  have hMask : a.mask v (fun l => (lab l, JetMultiIndex.zero)) ↔
      ∀ l, a.color v l = !(β (π l)).2 := by
    change (∀ l, (lab l).val % 2 = 0 ↔ a.color v (e l) = true) ↔ _
    constructor
    · intro h l
      have h' : decide ((lab (e.symm l)).val % 2 = 0) = a.color v (e (e.symm l)) :=
        Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h (e.symm l))
      simpa only [Equiv.apply_symm_apply] using h'.symm.trans (hColor (e.symm l))
    · intro h l
      have h' : decide ((lab l).val % 2 = 0) = a.color v (e l) :=
        (hColor l).trans (h (e l)).symm
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp h'
  have hCharge : (∑ l, referenceFlavorCharge (lab l)) =
      ∑ l, referenceFlavorCharge (labelOfColour D (β l)) := by
    refine Fintype.sum_equiv (e.trans π) _ _ fun l => ?_
    have h := hColour (e l)
    change planeColourOfLabel D (lab (e.symm (e l))) = _ at h
    rw [Equiv.symm_apply_apply] at h
    rw [← labelOfColour_planeColourOfLabel D (lab l), h]
    rfl
  rw [hMask, hCharge, PlaneFlavourNeutral]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
