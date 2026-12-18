-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
import TiltedIsing.Impl.RG.FirstTreesWickRelabel
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLiftPermutation

/-! # Relabelling the complete family of minimizing window images -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.GMT20Parameters

private theorem finiteWindowCost_relabel {f q : ℕ} (e : Equiv.Perm (Slots f q))
    (S : Finset (ForestPair (Fin (f+q)))) (x : Pos f q) :
    let σ := finSumFinEquiv.symm.trans (e.trans finSumFinEquiv)
    cost (firstTreeEdgeSetRelabel σ S) x = cost S (x ∘ e) := by
  classical
  intro σ
  let y := x ∘ finSumFinEquiv.symm
  change (∑ a ∈ S.image (firstTreePairRelabel σ), Real.sqrt (planeNorm (y a.1.1 - y a.1.2))) =
    ∑ a ∈ S, Real.sqrt (planeNorm (x (e (finSumFinEquiv.symm a.1.1)) -
      x (e (finSumFinEquiv.symm a.1.2))))
  have hinj : Function.Injective (firstTreePairRelabel σ) := (firstTreePairRelabelEquiv σ).injective
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := firstTreePairRelabel_endpoints σ a
  rw [Sym2.map_mk] at h
  have hy (j : Fin (f+q)) : y (σ j) = x (e (finSumFinEquiv.symm j)) := by
    simp only [σ,y,Equiv.trans_apply,Function.comp_apply,Equiv.symm_apply_apply]
  rcases Sym2.eq_iff.mp h with h | h
  · rw [h.1,h.2,hy,hy]
  · rw [h.1,h.2,hy,hy]
    congr 1
    unfold planeNorm
    congr 1
    simp only [Prod.fst_sub,Prod.snd_sub]
    ring

private theorem finiteWindowBest_of_comp {f q : ℕ} (L : ℝ) (e : Equiv.Perm (Slots f q))
    (o : Slots f q) (x : Pos f q) (a : Slots f q → ℤ × ℤ)
    (h : a ∘ e ∈ best L (e.symm o) (x ∘ e)) : a ∈ best L o x := by
  classical
  haveI : Nonempty (Fin (f+q)) := ⟨finSumFinEquiv o⟩
  let σ : Equiv.Perm (Fin (f+q)) := finSumFinEquiv.symm.trans (e.trans finSumFinEquiv)
  obtain ⟨ha,t,ht,hmin⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨(images_comp_iff e o a).mp ha,
    firstTreeEdgeSetRelabel σ t,(firstTreeEdgeSetRelabel_mem_iff σ t).mpr ht,?_⟩
  intro b hb u hu
  let v := firstTreeEdgeSetRelabel σ.symm u
  have hv : v ∈ wickSpanningTrees := (firstTreeEdgeSetRelabel_mem_iff σ.symm u).mpr hu
  have hmove (d : Slots f q → ℤ × ℤ) :
      moved L (d ∘ e) (x ∘ e) = moved L d x ∘ e := rfl
  have hu' : firstTreeEdgeSetRelabel σ v = u := firstTreeEdgeSetRelabel_inverse σ.symm u
  have hleft := finiteWindowCost_relabel e t (moved L a x)
  have hright := finiteWindowCost_relabel e v (moved L b x)
  dsimp only at hleft hright
  rw [hleft, ← hu', hright, ← hmove, ← hmove]
  exact hmin (b ∘ e) ((images_comp_iff e o b).mpr hb) v hv

/-- Relabelling all retained slots bijects the complete finite sets of
minimizing image assignments, with the pin and the spanning trees
transported together. -/
theorem finiteWindowBest_comp_iff {f q : ℕ} (L : ℝ) (e : Equiv.Perm (Slots f q))
    (o : Slots f q) (x : Pos f q) (a : Slots f q → ℤ × ℤ) :
    a ∘ e ∈ best L (e.symm o) (x ∘ e) ↔ a ∈ best L o x := by
  refine ⟨finiteWindowBest_of_comp L e o x a,?_⟩
  intro h
  apply finiteWindowBest_of_comp L e.symm (e.symm o) (x ∘ e) (a ∘ e)
  simpa only [Equiv.symm_symm,Equiv.apply_symm_apply,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
