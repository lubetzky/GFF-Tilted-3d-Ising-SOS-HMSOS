-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalFatProjection
public import TiltedIsing.Impl.Sos.PlanarHistoryTubeBounds
public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceEnlargement

/-! # Fatness lifts through an embedded common window
§4.2 [`sec:sos-canonical`]. All cores of a sufficiently small projected
pattern lift to genuine planar balls; exceptional area is preserved. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG Set MeasureTheory Metric
noncomputable section

/-- A fat torus region lying in an embedded pattern window has exactly
the same planar fatness constants. This is a geometric proof ingredient. -/
theorem sosPlanarFatness_of_projection {n Θ₁ Θ₂ : ℕ+}
    (W : Set DiagonalPoint) (hW : MeasurableSet W)
    (ε R : {x : ℝ // 0 < x}) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ x ∈ W, periodDistance true x 0 ≤ r)
    (hn : 6*(r+R.1) < (n : ℝ))
    (hf : IsFatTorus n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ '' W) ε R) :
    IsFat W ε R := by
  let π := flatTorusProjection n Θ₁ Θ₂
  have hinj := flatTorus_injectiveOn_ball n Θ₁ Θ₂ 0 (r+R.1) hn
  have hinjW : Set.InjOn π W := hinj.mono (fun x hx => (hb x hx).trans (by linarith [R.2]))
  obtain ⟨Wf, B, hdecomp, ⟨C, hC⟩, harea⟩ := hf
  let D : Set DiagonalPoint := {x | x ∈ W ∧ π x ∈ C}
  have hD : π '' D = C := by
    apply Set.Subset.antisymm
    · rintro z ⟨x, hx, rfl⟩
      exact hx.2
    · intro z hz
      obtain ⟨p, hp⟩ := Quotient.exists_rep z
      have hzball : z ∈ flatTorusBall n Θ₁ Θ₂ z R.1 := by
        refine ⟨p, p, hp, hp, ?_⟩
        simpa [planarHistory_periodDistance_eq_dist] using R.2
      have hzcore : z ∈ Wf := by
        rw [hC]
        exact Set.mem_iUnion₂.mpr ⟨z, hz, hzball⟩
      have hzW : z ∈ π '' W := by rw [hdecomp]; exact Or.inl hzcore
      obtain ⟨x, hx, hπx⟩ := hzW
      exact ⟨x, ⟨hx, hπx ▸ hz⟩, hπx⟩
  let A := triangularBallUnion D R.1
  have hAproj : π '' A = Wf := by
    change flatTorusProjection n Θ₁ Θ₂ '' triangularBallUnion D R.1 = _
    rw [canonicalFlatProjection_ballUnion, hD, ← hC]
  have hAW : A ⊆ W := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hx
    have hdist : periodDistance true x c < R.1 := by
      rw [← diagonalEuclidean_preimage_ball] at hxc
      change dist (diagonalEuclidean x) (diagonalEuclidean c) < R.1 at hxc
      rw [planarHistory_periodDistance_eq_dist]
      exact hxc
    have hxbound : periodDistance true x 0 ≤ r+R.1 := by
      rw [planarHistory_periodDistance_eq_dist] at hdist ⊢
      have hc0 := hb c hc.1
      rw [planarHistory_periodDistance_eq_dist] at hc0
      linarith [dist_triangle (diagonalEuclidean x) (diagonalEuclidean c) (diagonalEuclidean 0)]
    have hπx : π x ∈ π '' W := by
      rw [hdecomp]
      exact Or.inl (hAproj ▸ Set.mem_image_of_mem π ⟨c, hc, hxc⟩)
    obtain ⟨y, hy, heq⟩ := hπx
    have hybound : periodDistance true y 0 ≤ r+R.1 := (hb y hy).trans (by linarith [R.2])
    have hxy := hinj hxbound hybound heq.symm
    exact hxy ▸ hy
  have hrem : π '' (W \ A) ⊆ B := by
    rintro z ⟨x, hx, rfl⟩
    have hxproj : π x ∈ Wf ∪ B := by rw [← hdecomp]; exact Set.mem_image_of_mem π hx.1
    rcases hxproj with hc | hc
    · have hcore : π x ∈ π '' A := hAproj.symm ▸ hc
      obtain ⟨y, hy, hxy⟩ := hcore
      exact False.elim (hx.2 ((hinjW (hAW hy) hx.1 hxy) ▸ hy))
    · exact hc
  have hmeas : MeasurableSet (W \ A) := hW.diff (planarHistory_ballUnion_isOpen D R.1).measurableSet
  refine ⟨A, W \ A, ?_, ⟨D, rfl⟩, ?_⟩
  · exact (Set.union_diff_cancel hAW).symm
  · rw [← flatTorusArea_projection_eq n Θ₁ Θ₂ (W \ A) hmeas (hinjW.mono Set.diff_subset),
      ← flatTorusArea_projection_eq n Θ₁ Θ₂ W hW hinjW]
    apply le_trans _ harea
    unfold flatTorusArea
    exact mul_le_mul' le_rfl (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono hrem)))

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosPlanarFatness_of_projection`

```lean
theorem sosPlanarFatness_of_projection {n Θ₁ Θ₂ : ℕ+}
 (W: Set DiagonalPoint) (hW: MeasurableSet W)
 (ε R: {x: ℝ // 0 < x}) (r: ℝ) (hr: 0 ≤ r)
 (hb: ∀ x ∈ W, periodDistance true x 0 ≤ r)
 (hn: 6*(r+R.1) < (n: ℝ))
 (hf: IsFatTorus n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ '' W) ε R):
 IsFat W ε R
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
