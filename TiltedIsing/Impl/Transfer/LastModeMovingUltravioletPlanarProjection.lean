-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumProjection
public import TiltedIsing.Impl.RG.TorusFirstStepImageSmallPatterns

/-! # Projection of the regular planar ultraviolet tuples -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- A rooted planar vacuum tuple with all inputs below the common cutoff
projects to a rooted regular torus tuple, even when its whole footprint
collides. The projection preserves each input size (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarVacuum_regularProjection
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ A.cstar ∧ a ≤ (18 * A.shapeConstant)⁻¹ ∧
    ∀ (T : RGTorusShape) (hT : T ∈ A.tori) (β : ℝ) (hβ : β ∈ A.betaRange)
      (ξ : Ξ) (hξ : ξ ∈ A.parameterRange),
    ∀ (x : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput),
      (∀ j, (rgPlanarPatternSize (i.2 j).1 : ℝ) < a * (T.scale : ℝ)) →
      x ∈ witnessFirstStepPlanarVacuumCells i →
      ∃ (p : FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)),
        (∀ j, (rgTorusPatternSize (p.2 j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) ∧
        QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
          witnessFirstStepVacuumCells ⟨p.1, fun j => .inl (p.2 j).val⟩ ∧
        ∃ hi, torusFirstStepCanonicalTupleProject T i hi = ⟨p.1, fun j => .inl (p.2 j).val⟩ := by
  obtain ⟨a₀, ha₀, ha₀c, hchart⟩ := torusFirstStep_exceptionalInitial_commonSizeThreshold A
  let a := min a₀ (18 * A.shapeConstant)⁻¹
  have hac : a ≤ A.cstar := (min_le_left _ _).trans ha₀c
  have har : a ≤ (18 * A.shapeConstant)⁻¹ := min_le_right _ _
  refine ⟨a, lt_min ha₀ (inv_pos.mpr (mul_pos (by norm_num) A.shapeConstant_pos)), hac, har, ?_⟩
  intro T hT β hβ ξ hξ x i hi hx
  have hj (j : Fin (i.1 + 1)) :=
    hchart T hT β hβ ξ hξ (i.2 j).1
      ((hi j).trans_le (mul_le_mul_of_nonneg_right (min_le_left a₀ (18 * A.shapeConstant)⁻¹)
        (Nat.cast_nonneg T.scale.val)))
  let inj (j : Fin (i.1 + 1)) := (hj j).choose
  let proj (j : Fin (i.1 + 1)) := torusFirstTrees_projectPlanarPattern T (i.2 j).1 (inj j)
  have hsize (j : Fin (i.1 + 1)) : rgTorusPatternSize (proj j) = rgPlanarPatternSize (i.2 j).1 :=
    torusFirstStep_projectPlanarPattern_size T (i.2 j).1 (inj j)
  let p : FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T) :=
    ⟨i.1, fun j => ⟨proj j, by
      rw [hsize]
      exact (hi j).trans_le (mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg T.scale.val))⟩⟩
  refine ⟨p, fun j => ?_, ?_, inj, rfl⟩
  · change (rgTorusPatternSize (proj j) : ℝ) < _
    rw [hsize]
    exact (hi j).trans_le (mul_le_mul_of_nonneg_right har (Nat.cast_nonneg T.scale.val))
  · change QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
      witnessFirstStepVacuumCells (torusFirstStepCanonicalTupleProject T i inj)
    rw [witnessFirstStepVacuumCells_project]
    exact Finset.mem_image_of_mem _ hx

/-- The planar mass of the small colliding tuples is bounded by the
sum of the colliding masses of the regular torus fibres. The map
retains the actual planar tuple and both labels of each input. -/
theorem lastMode_movingPlanarVacuum_collidingMass_le_fibres
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) :
    ∃ a : ℝ, 0 < a ∧
    ∀ (T : RGTorusShape) (hT : T ∈ A.tori) (β : ℝ) (hβ : β ∈ A.betaRange)
      (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (x : HexCoord)
      (mass : FirstTreeInputTupleIndex FirstTreeCanonicalInput → ℝ≥0∞),
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let I := FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)
    let tp (i : I) : FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅) :=
      ⟨i.1, fun v => .inl (i.2 v).val⟩
    let regular (i : I) := ∀ v, (rgTorusPatternSize (i.2 v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)
    let E (i : I) := torusFirstStep_canonicalTupleFibreEquiv T i.1 (tp i).2
    let bad (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧
        ¬ Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    (∑' i : {i // (∀ j, (rgPlanarPatternSize (i.2 j).1 : ℝ) < a * (T.scale : ℝ)) ∧ bad i},
      mass i.val) ≤ ∑' i : I, if regular i then
        ∑' g : {g // bad (E i g).val}, mass (E i g.val).val else 0 := by
  obtain ⟨a, ha, _, _, hproj⟩ := lastMode_movingPlanarVacuum_regularProjection A
  refine ⟨a, ha, ?_⟩
  intro T hT β hβ ξ hξ x mass q I tp regular E bad
  let S := {i // (∀ j, (rgPlanarPatternSize (i.2 j).1 : ℝ) < a * (T.scale : ℝ)) ∧ bad i}
  let R := {i : I // regular i}
  let G (p : I) := {g // bad (E p g).val}
  let value (z : Σ p : R, G p.val) := (E z.1.val z.2.val).val
  have hmap (i : S) : ∃ z : Σ p : R, G p.val, value z = i.val := by
    obtain ⟨p, hp, _, hi, hEq⟩ := hproj T hT β hβ ξ hξ x i.val i.property.1 i.property.2.1
    let p' : R := ⟨p, hp⟩
    let v : {j // ∃ hj, torusFirstStepCanonicalTupleProject T j hj = tp p} := ⟨i.val, hi, hEq⟩
    let g := (E p).symm v
    have hg : (E p g).val = i.val := congrArg Subtype.val ((E p).apply_symm_apply v)
    refine ⟨⟨p', ⟨g, ?_⟩⟩, hg⟩
    rw [hg]
    exact i.property.2
  choose f hf using hmap
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rw [← hf i, ← hf j, h]
  calc
    _ = ∑' i : S, mass (value (f i)) := tsum_congr fun i => congrArg mass (hf i).symm
    _ ≤ ∑' z : Σ p : R, G p.val, mass (value z) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj (fun z => mass (value z))
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      exact (tsum_subtype {p : I | regular p} (fun p => ∑' g : G p, mass (E p g.val).val)).trans
        (tsum_congr fun p => by
          change Set.indicator {p : I | regular p} _ p = _
          rw [Set.indicator_apply]
          rfl)

end TiltedIsing.Impl.Transfer
