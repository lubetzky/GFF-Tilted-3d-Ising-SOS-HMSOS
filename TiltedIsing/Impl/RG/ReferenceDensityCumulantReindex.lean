-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Tactic

/-! # Polarized cumulants under a change of complete vertex labels -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- When complete insertions commute, changing their finite enumeration
preserves the normalized polarized cumulant, even with coinciding sites. -/
theorem referenceDensityCumulant_reindex_of_commute
    {V W A B : Type*}
    [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) (X : V → A) (e : V ≃ W)
    (hX : ∀ i j, Commute (X i) (X j)) :
    firstSourceCumulantMultilinear E (X ∘ e.symm) =
      firstSourceCumulantMultilinear E X := by
  have hm {k : ℕ} (f : V → Fin k) (j : Fin k) :
      (((firstSourceLabelFibers (f ∘ e.symm) j).sort (· ≤ ·)).map (X ∘ e.symm)).prod =
        (((firstSourceLabelFibers f j).sort (· ≤ ·)).map X).prod := by
    let t := ((firstSourceLabelFibers (f ∘ e.symm) j).sort (· ≤ ·)).map e.symm
    let s := (firstSourceLabelFibers f j).sort (· ≤ ·)
    have hperm : t.Perm s := by
      apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map e.symm.injective)
        (Finset.sort_nodup _ _)).mpr
      intro i
      simp [t, s, firstSourceLabelFibers, Function.comp_def,
        show (∃ w, f (e.symm w) = j ∧ e.symm w = i) ↔ f i = j from
          ⟨fun ⟨_, h, h'⟩ => h' ▸ h, fun h => ⟨e i, by simp [h]⟩⟩]
    rw [← List.map_map]
    exact (hperm.map X).prod_eq' (List.pairwise_map.mpr
      (List.pairwise_of_forall_mem_list fun i _ j _ => hX i j))
  unfold firstSourceCumulantMultilinear
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply]
  rw [← Fintype.card_congr e]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  let E' : (V → Fin k) ≃ (W → Fin k) := Equiv.arrowCongr e (Equiv.refl _)
  symm
  apply Fintype.sum_equiv E'
  intro f
  have he : E' f = f ∘ e.symm := rfl
  by_cases hf : Function.Surjective f
  · have hg : Function.Surjective (f ∘ e.symm) := hf.comp e.symm.surjective
    simp only [he, hf, hg, ite_true, firstSourceBlockMomentMultilinear_apply]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    exact congrArg E (hm f j).symm
  · have hg : ¬ Function.Surjective (E' f) := by
      intro hs
      apply hf
      intro j
      obtain ⟨w, hw⟩ := hs j
      exact ⟨e.symm w, by simpa [he, Function.comp_def] using hw⟩
    simp [hf, hg]

end TiltedIsing.Impl.RG
