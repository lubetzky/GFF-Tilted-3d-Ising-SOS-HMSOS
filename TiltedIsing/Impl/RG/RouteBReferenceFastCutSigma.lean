-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOccurrenceRelabelling
public import TiltedIsing.Impl.Reference.PlaneOrientation
import all TiltedIsing.Impl.RG.RouteBReferenceAllocationReadout

/-! # Transport of the fast-cut dimensions and occurrence family -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- Relabeling by the two count equalities preserves the dependent cut datum. -/
theorem fastCutSigma_of_counts {r q t n : ℕ} (hq : q = n) (ht : t = 0)
    (A : GaussianOccurrenceFamily (Fin r) (q+q+t)) :
    let c := finCongr hq.symm
    let C := (slotEnum n 0).symm.trans
      ((c.sumCongr (c.sumCongr (finCongr ht.symm))).trans (slotEnum q t))
    (⟨n, 0, firstTreeOccurrenceRelabel A C⟩ :
      Σ a b : ℕ, GaussianOccurrenceFamily (Fin r) (a+a+b)) = ⟨q,t,A⟩ := by
  subst n t
  intro c C
  have hC : C = Equiv.refl _ := by
    apply Equiv.ext
    intro i
    obtain ⟨x,rfl⟩ := (slotEnum q 0).surjective i
    simp only [C, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
    rcases x with x | x | x <;> rfl
  rw [hC]
  have h : firstTreeOccurrenceRelabel A (Equiv.refl _) = A := by
    apply occurrenceFamily_eq_of_words_owner
    · funext i
      exact List.map_id _
    · rfl
  rw [h]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
