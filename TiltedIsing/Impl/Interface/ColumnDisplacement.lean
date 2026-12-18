-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprintNonempty

/-! # Vertical intervals in one inverse sorting step

See the proof of Lemma 3.18 [`lem:sos-column-component`]: consecutive changed sorting squares belong to one
separated defect, even when their images repeat on the transverse torus.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- The horizontal reference face over a physical column (Lemma 3.18 [`lem:sos-column-component`]).
The occupied cube lies one integer level below the graph height. -/
noncomputable def columnReferenceFace (σ : Cube → Bool) (z : Square) : OrientedReferenceFace :=
  (((z.1, z.2, TiltedIsing.columnHeight σ z - 1), 2), true)

/-- Vertical antitonicity and the source ends give the actual graph height. -/
theorem graphConfiguration_of_verticalAntitone (σ : Cube → Bool)
    (he : HasFiberEnds 2 σ) (hm : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro z k
  let ω := fiber 2 σ (z.1, z.2, 0)
  have ha : Antitone ω := antitone_int_of_succ_le (by
    intro j
    simpa [ω, fiber, stepCube, setCubeCoord, cubeCoord] using hm (z.1, z.2, j))
  have hh := sorted_unique ω (he _) ω (he _) ha rfl
  have hc : charge ω = TiltedIsing.columnHeight σ z := by
    simpa [ω] using charge_column_eq_columnHeight σ z
  simpa [ω, fiber, setCubeCoord, sorted, hc] using congrFun hh k

/-- A graph's horizontal reference face has its source occupied-side label. -/
theorem columnReferenceFace_mem (σ : Cube → Bool) (hs : IsGraphConfiguration σ)
    (z : Square) : columnReferenceFace σ z ∈ orientedReferenceFaces σ := by
  have ht := hs z (TiltedIsing.columnHeight σ z - 1)
  have hf := hs z (TiltedIsing.columnHeight σ z)
  simp only [show TiltedIsing.columnHeight σ z - 1 < TiltedIsing.columnHeight σ z by omega,
    decide_true, lt_self_iff_false, decide_false] at ht hf
  refine ⟨?_, ht⟩
  change σ (z.1, z.2, TiltedIsing.columnHeight σ z - 1) ≠
    σ ((z.1, z.2, TiltedIsing.columnHeight σ z - 1) + TiltedIsing.unitVec 2)
  have he : (z.1, z.2, TiltedIsing.columnHeight σ z - 1) + TiltedIsing.unitVec 2 =
      (z.1, z.2, TiltedIsing.columnHeight σ z) := by
    simp [TiltedIsing.unitVec]
  rw [he, ht, hf]
  decide

/-- The changed cubes of two graphs form precisely the interval between their heights. -/
theorem graph_spin_ne_iff_interval (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ) (z : Square) (k : ℤ) :
    σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) ↔
      min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z) ≤ k ∧
        k < max (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z) := by
  rw [hσ z k, hτ z k]
  by_cases ha : k < TiltedIsing.columnHeight σ z <;>
    by_cases hb : k < TiltedIsing.columnHeight τ z <;> simp [ha, hb] <;> omega

/-- A spin changed by a patched family lies on a support in that actual family. -/
theorem patch_changed_spin_support {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (c : Cube) (hc : combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c ≠ τ c) :
    ∃ d ∈ F, axisPlanePoint i c ∈ axisSupportLift i d.support := by
  by_contra hn
  push Not at hn
  exact hc (combineAxisDefectFamily_eq_off_support F hF c hn)

/-- A line of consecutive lifted squares covered by separated supports belongs to
one family member. No injectivity of the projection to the torus is needed. -/
theorem separated_family_interval_one_member {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {τ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : AxisDefectFamilySeparated F) (v : ℤ → Square) (a b : ℤ) (hab : a < b)
    (hadj : ∀ k, SqStarAdj (v k) (v (k + 1)))
    (hcover : ∀ k, a ≤ k → k < b → ∃ d ∈ F, v k ∈ axisSupportLift i d.support) :
    ∃ d ∈ F, ∀ k, a ≤ k → k < b → v k ∈ axisSupportLift i d.support := by
  obtain ⟨d, hd, had⟩ := hcover a le_rfl hab
  refine ⟨d, hd, ?_⟩
  intro k hk
  induction k, hk using Int.leInduction with
  | base => exact fun _ => had
  | succ k hk ih =>
    intro hkb
    have hkd := ih (by omega)
    obtain ⟨e, he, hke⟩ := hcover (k + 1) (by omega) hkb
    have hed : e = d := by
      by_contra hne
      exact hF d hd e he (Ne.symm hne) _ hkd _ hke
        (Or.inr ⟨v k, v (k + 1), rfl, rfl, hadj k⟩)
    simpa [hed] using hke

/-- One inverse horizontal sorting step of graph surfaces: all changed cubes over
one physical column lie in a single actual defect. Its reference footprint contains
the horizontal face at the reference height (the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
theorem graph_patch_column_displacement {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (hi : i = 0 ∨ i = 1) (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (hpatch : σ = combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF) (z : Square)
    (hne : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight τ z) :
    ∃ d ∈ F,
      (∀ k, σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) →
        axisPlanePoint i (z.1, z.2, k) ∈ axisSupportLift i d.support) ∧
      columnReferenceFace τ z ∈ axisReferenceFootprint i τ (nbhd2 (axisSupportLift i d.support)) := by
  let a := min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)
  let b := max (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)
  have hab : a < b := by dsimp [a, b]; omega
  obtain ⟨d, hd, hdk⟩ := separated_family_interval_one_member F hF
    (fun k => axisPlanePoint i (z.1, z.2, k)) a b hab (by
      intro k
      rcases hi with rfl | rfl <;>
        simp [axisPlanePoint, SqStarAdj, Prod.ext_iff]) (by
      intro k hak hkb
      apply patch_changed_spin_support F hF
      rw [← hpatch]
      exact (graph_spin_ne_iff_interval σ τ hσ hτ z k).mpr ⟨hak, hkb⟩)
  refine ⟨d, hd, ?_, columnReferenceFace_mem τ hτ z, ?_, ?_⟩
  · intro k hk
    have hk' := (graph_spin_ne_iff_interval σ τ hσ hτ z k).mp hk
    exact hdk k hk'.1 hk'.2
  all_goals
    let k := if TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight τ z
      then TiltedIsing.columnHeight τ z - 1 else TiltedIsing.columnHeight τ z
    have hk : a ≤ k ∧ k < b := by dsimp [a, b, k]; split <;> omega
    apply mem_nbhd2_of_sqStarDist_le (hdk k hk.1 hk.2)
    rcases hi with rfl | rfl <;>
      simp [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec, sqStarDist_eq_supDist, k] <;>
      split <;> simp <;> omega

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- `lem:sos-column-component#outer-displacement`, the proof of Lemma 3.18 [`lem:sos-column-component`]. -/
theorem sosColumnComponent_outerDisplacement (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (z : Square) (hne : TiltedIsing.columnHeight h.intermediate z ≠
      TiltedIsing.columnHeight φ.1 z) :
    (∀ k, h.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) ↔
      min (TiltedIsing.columnHeight h.intermediate z) (TiltedIsing.columnHeight φ.1 z) ≤ k ∧
      k < max (TiltedIsing.columnHeight h.intermediate z) (TiltedIsing.columnHeight φ.1 z)) ∧
    ∃ a : HistoryOuterDefect h,
      (∀ k, h.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) →
        axisPlanePoint 0 (z.1, z.2, k) ∈ axisSupportLift 0 a.val.support) ∧
      columnReferenceFace φ.1 z ∈ historyOuterFootprint h a := by
  obtain ⟨M, hM⟩ := φ.property
  have hg := graphConfiguration_of_verticalAntitone φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 2) hφ.2.2
  refine ⟨graph_spin_ne_iff_interval _ _ h.intermediateHmsos.1 hg z, ?_⟩
  obtain ⟨a, ha, hchange, hface⟩ := graph_patch_column_displacement 0 (Or.inl rfl)
    h.intermediate φ.1 h.intermediateHmsos.1 hg h.outerDefects h.outerSeparated
    h.intermediateIsPatch z hne
  exact ⟨⟨a, ha⟩, hchange, hface⟩

end TiltedIsing.Impl.Interface

/-!
## `lem:sos-column-component#outer-displacement`

```lean
theorem sosColumnComponent_outerDisplacement (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (z : Square) (hne : TiltedIsing.columnHeight h.intermediate z ≠
      TiltedIsing.columnHeight φ.1 z) :
    (∀ k, h.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) ↔
      min (TiltedIsing.columnHeight h.intermediate z) (TiltedIsing.columnHeight φ.1 z) ≤ k ∧
      k < max (TiltedIsing.columnHeight h.intermediate z) (TiltedIsing.columnHeight φ.1 z)) ∧
    ∃ a : HistoryOuterDefect h,
      (∀ k, h.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) →
        axisPlanePoint 0 (z.1, z.2, k) ∈ axisSupportLift 0 a.val.support) ∧
      columnReferenceFace φ.1 z ∈ historyOuterFootprint h a
```

* Two-step history and monotone periodic reference: `h`, with `n Θ₁ Θ₂ φ hφ`.
* Physical vertical column with nonzero outer displacement: `z hne`.
* Exactly one vertical interval between the graph heights: the first conjunct, for every `k`.
* Consecutive transverse sorting squares: `axisPlanePoint 0 (z.1, z.2, k)` as `k` ranges over that interval; consecutive values are star adjacent by the defining square metric.
* A single actual outer defect: `∃ a : HistoryOuterDefect h` and the following universal support inclusion.
* Complete reference wall contains `q_z`: the final `columnReferenceFace ... ∈ historyOuterFootprint ...` clause; `axisReferenceFootprint` retains the whole reference wall with both transverse endpoints in the neighborhood.
* Periodic quotient, including repeated squares: `a.val.support` is in the `AxisSquareTorus`; the argument uses adjacency and separation, with no injectivity or interval-length assumption.
* No constants, proof ingredients, or additional source premises are introduced.

-/
