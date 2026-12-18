-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerTuples
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
public import TiltedIsing.Impl.RG.ReferenceUVSteinerTreeRank
import Mathlib.Tactic

/-! # Position weights on the chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem steinerWeight_translate {I G : Type*} [Fintype I] [SeminormedAddCommGroup G]
    [DecidableEq G] (κ : ℝ) (x : I → G) (a : G) :
    referenceUV_steinerTupleWeight κ (fun i => x i + a) =
      referenceUV_steinerTupleWeight κ x := by
  classical
  let e : G ≃ G := ⟨(· + a), (· - a), fun x => add_sub_cancel_right x a,
    fun x => sub_add_cancel x a⟩
  have he : Isometry e := Isometry.of_dist_eq fun x y => dist_add_right x y a
  have hs : Finset.univ.image (fun i => x i + a) =
      (Finset.univ.image x).map e.toEmbedding := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨x i, ⟨i,rfl⟩,hi⟩
    · rintro ⟨z, ⟨i,rfl⟩,hy⟩
      exact ⟨i,hy⟩
  simp only [referenceUV_steinerTupleWeight, hs]
  exact referenceUV_steinerWeight_map e he κ _

/-- Spatial weight of a set of lifted slots, including the
fermion/source labels only through their positions. -/
@[expose] noncomputable def referenceUV_torusSteinerWeight {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (x : I → ℝ × ℝ) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => referenceUV_toSquareTorus L (x i)))

/-- The test is measurable on the full pinned chart, including
all collision diagonals. -/
theorem referenceUV_torusSteinerWeight_measurable {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) :
    Measurable (referenceUV_torusSteinerWeight (I := I) L κ) := by
  classical
  exact (referenceUV_steinerTupleWeight_continuous κ).measurable.ennreal_ofReal.comp
    (Measurable.of_eval fun i => (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply i))

theorem referenceUV_torusSteinerWeight_restore {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (x : ReferenceUVSquareTorus L × (I → ℝ × ℝ)) :
    referenceUV_torusSteinerWeight L κ (referenceUV_restoreLift L x) =
      referenceUV_torusSteinerWeight L κ x.2 := by
  classical
  unfold referenceUV_torusSteinerWeight
  apply congrArg ENNReal.ofReal
  have he (i : I) :
      referenceUV_toSquareTorus L (referenceUV_restoreLift L x i) =
        referenceUV_toSquareTorus L (x.2 i) + x.1 :=
    referenceUV_squareCellLift_quotient L _
  simp_rw [he]
  exact steinerWeight_translate κ _ _

theorem referenceUV_torusSteinerWeight_wrap {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (a : I) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ (referenceUV_wrapReanchor L a x) =
      referenceUV_torusSteinerWeight L κ x := by
  classical
  unfold referenceUV_torusSteinerWeight
  apply congrArg ENNReal.ofReal
  have he (i : I) :
      referenceUV_toSquareTorus L (referenceUV_wrapReanchor L a x i) =
        referenceUV_toSquareTorus L (x i) + -referenceUV_toSquareTorus L (x a) := by
    change referenceUV_toSquareTorus L
        (referenceUV_squareCellLift L (referenceUV_relativeTorusPositions L a x i)) = _
    rw [referenceUV_squareCellLift_quotient]
    exact sub_eq_add_neg (referenceUV_toSquareTorus L (x i))
      (referenceUV_toSquareTorus L (x a))
  simp_rw [he]
  exact steinerWeight_translate κ _ _

end TiltedIsing.Impl.RG
