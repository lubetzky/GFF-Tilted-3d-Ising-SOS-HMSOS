-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaSimplex
public import TiltedIsing.Impl.RG.ForestFormulaSectorBoundary
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Labeled forest sectors as nested integrals

Reindexing the parameters by an ordering of a forest identifies its ordered
sector integral with the nested simplex integral. This is the analytic part of
collecting the ordered Taylor histories into cube integrals in source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`].
-/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

variable {E : Type*} [Fintype E] [LinearOrder E]

/-- A labeled weak sector becomes the standard simplex when coordinates are
listed in their specified order. -/
theorem mem_forestWeakCubeSector_ofFn_iff {n : ℕ} (e : Fin n ≃ E) (t : ℝ)
    (h : E → ℝ) :
    h ∈ forestWeakCubeSector t (List.ofFn e) ↔
      (fun i => h (e i)) ∈ forestOrderedSimplex n t := by
  rw [mem_forestOrderedSimplex_iff]
  change (((∀ a, 0 ≤ h a) ∧ (∀ a, h a ≤ t)) ∧
    (List.ofFn e).Pairwise (fun a b => h b ≤ h a)) ↔ _
  rw [List.pairwise_ofFn]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    refine ⟨fun i => hl (e i), fun i => hu (e i), ?_⟩
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hp hlt
  · rintro ⟨hl, hu, hp⟩
    exact ⟨⟨fun a => by simpa using hl (e.symm a),
      fun a => by simpa using hu (e.symm a)⟩, fun _ _ hij => hp hij.le⟩

/-- The integral over an ordered sector of a labeled cube is exactly the
corresponding nested integral. Lebesgue measure is preserved by reindexing. -/
theorem integral_forestWeakCubeSector_eq_nested {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {n : ℕ} (e : Fin n ≃ E) {t : ℝ}
    (ht : 0 ≤ t) (f : (E → ℝ) → B) (hf : Continuous f) :
    (∫ h in forestWeakCubeSector t (List.ofFn e), f h) =
      forestNestedIntegral n t (fun h => f (fun a => h (e.symm a))) := by
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : E => ℝ) e
  have hmp : MeasurePreserving reindex :=
    volume_measurePreserving_piCongrLeft (fun _ : E => ℝ) e
  have happly (h : Fin n → ℝ) : reindex h = fun a => h (e.symm a) := by
    funext a
    simp [reindex, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hpre : reindex ⁻¹' forestWeakCubeSector t (List.ofFn e) =
      forestOrderedSimplex n t := by
    ext h
    rw [Set.mem_preimage, mem_forestWeakCubeSector_ofFn_iff]
    simp only [happly, Equiv.symm_apply_apply]
  rw [← hmp.setIntegral_preimage_emb reindex.measurableEmbedding f
    (forestWeakCubeSector t (List.ofFn e)), hpre]
  simp_rw [happly]
  apply integral_forestOrderedSimplex_eq_nested n ht
  exact hf.comp (continuous_pi fun a => continuous_apply (e.symm a))

end TiltedIsing.Impl.RG
