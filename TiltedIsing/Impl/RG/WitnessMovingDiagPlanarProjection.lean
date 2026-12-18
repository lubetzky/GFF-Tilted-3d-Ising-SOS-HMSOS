-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarProjection
public import TiltedIsing.Impl.RG.TorusFirstStepImageSmallPatterns
import Mathlib.Tactic

/-! # Pointwise planar projection with explicit constants (port of
`...PlanarProjection` and `torusFirstStep_exceptionalInitial_commonSizeThreshold` for the diagonal slices) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal
open RG Lozenge

/-- `torusFirstStep_exceptionalInitial_commonSizeThreshold` with the threshold constants as
parameters: any `cs ≤ F.cstar` and any `K ≥ F.shapeConstant`, threshold `min cs (18 K)⁻¹`. -/
theorem torusFirstStep_exceptionalInitial_commonSizeThreshold_at
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (cs K : ℝ) (hcs : 0 < cs) (hK : 0 < K)
    (hcsF : cs ≤ F.cstar) (hKF : F.shapeConstant ≤ K) :
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori) (β : ℝ) (hβ : β ∈ F.betaRange)
        (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (P : RGPlanarPattern),
      (rgPlanarPatternSize P : ℝ) < min cs (18 * K)⁻¹ * (T.scale : ℝ) →
      ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset P : Set HexVertex),
        F.torusCoefficient β ξ T hT (torusFirstTrees_projectPlanarPattern T P hi) =
          F.planarCoefficient β ξ P := by
  intro T hT β hβ ξ hξ P hsmall
  let N := (T.scale : ℝ) / (6 * K)
  have hperiod p (hp : p ∈ rgPeriodLattice T.basis) (hn : p ≠ 0) : N ≤ ‖jetShellSite p‖ := by
    have hlo := rgPeriodDistance_lower_of_shape T K hK ((F.bounded_shape T hT).trans hKF) p hp hn
    have hup := (periodDistance_comparison true (realHex p) 0).2
    let z := realHex p
    have hnrm : ‖jetShellSite p‖ = momentumNorm z := by
      simp [z, realHex, jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
    have hx : |z.1| ≤ momentumNorm z :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg z.2])
    have hy : |z.2| ≤ momentumNorm z :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg z.1])
    rw [hnrm]
    have hupper : periodDistance true (realHex p) 0 ≤ 2 * momentumNorm z := by
      apply hup.trans
      simpa only [coordinateLength, sub_zero, two_mul] using add_le_add hx hy
    have hdiv : (T.scale : ℝ) / (3 * K) = 2 * N := by dsimp [N]; ring
    rw [hdiv] at hlo
    linarith [hlo.trans hupper]
  have hpositive : 1 ≤ (rgPlanarPatternSize P : ℝ) := by
    rw [← rgPlanarPatternEdges_card P]
    obtain ⟨e, he⟩ := P.nonempty
    exact_mod_cast (Finset.card_pos.mpr ⟨e, P.2.1.mem_toFinset.mpr he⟩)
  have hbound : (rgPlanarPatternSize P : ℝ) < (T.scale : ℝ) / (18 * K) := by
    rw [div_eq_inv_mul]
    exact hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hdiv : (T.scale : ℝ) / (18 * K) = N / 3 := by dsimp [N]; ring
  rw [hdiv] at hbound
  exact (torusFirstStep_planarPattern_commonCoefficient_of_shortestPeriod F T hT β hβ ξ hξ
    P N hperiod (by linarith) (hsmall.trans_le
      (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hcsF) (by positivity)))).2

/-- `lastMode_movingPlanarVacuum_regularProjection` with explicit threshold constants:
`a = min cs (18 K)⁻¹`, `cs ≤ A.cstar`, `A.shapeConstant ≤ K`. -/
theorem lastMode_movingPlanarVacuum_regularProjection_at
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (cs K : ℝ) (hcs : 0 < cs) (hK : 0 < K)
    (hcsA : cs ≤ A.cstar) (hKA : A.shapeConstant ≤ K) :
    ∀ (T : RGTorusShape) (hT : T ∈ A.tori) (β : ℝ) (hβ : β ∈ A.betaRange)
      (ξ : Ξ) (hξ : ξ ∈ A.parameterRange),
    ∀ (x : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput),
      (∀ j, (rgPlanarPatternSize (i.2 j).1 : ℝ) < min cs (18 * K)⁻¹ * (T.scale : ℝ)) →
      x ∈ witnessFirstStepPlanarVacuumCells i →
      ∃ (p : FirstTreeInputTupleIndex (TorusFirstTreesSmallPattern A T)),
        (∀ j, (rgTorusPatternSize (p.2 j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) ∧
        QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
          witnessFirstStepVacuumCells ⟨p.1, fun j => .inl (p.2 j).val⟩ ∧
        ∃ hi, torusFirstStepCanonicalTupleProject T i hi = ⟨p.1, fun j => .inl (p.2 j).val⟩ := by
  have hchart := torusFirstStep_exceptionalInitial_commonSizeThreshold_at A cs K hcs hK hcsA hKA
  have hac : min cs (18 * K)⁻¹ ≤ A.cstar := (min_le_left _ _).trans hcsA
  have har : min cs (18 * K)⁻¹ ≤ (18 * A.shapeConstant)⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (mul_pos (by norm_num) A.shapeConstant_pos)
      (mul_le_mul_of_nonneg_left hKA (by norm_num)))
  intro T hT β hβ ξ hξ x i hi hx
  have hj (j : Fin (i.1 + 1)) := hchart T hT β hβ ξ hξ (i.2 j).1 (hi j)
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

/-- `lastMode_movingPlanarVacuum_collidingMass_le_fibres` with explicit threshold constants. -/
theorem lastMode_movingPlanarVacuum_collidingMass_le_fibres_at
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (cs K : ℝ) (hcs : 0 < cs) (hK : 0 < K)
    (hcsA : cs ≤ A.cstar) (hKA : A.shapeConstant ≤ K) :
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
    (∑' i : {i // (∀ j, (rgPlanarPatternSize (i.2 j).1 : ℝ) < min cs (18 * K)⁻¹ * (T.scale : ℝ)) ∧ bad i},
      mass i.val) ≤ ∑' i : I, if regular i then
        ∑' g : {g // bad (E i g).val}, mass (E i g.val).val else 0 := by
  have hproj := lastMode_movingPlanarVacuum_regularProjection_at A cs K hcs hK hcsA hKA
  intro T hT β hβ ξ hξ x mass q I tp regular E bad
  let S := {i // (∀ j, (rgPlanarPatternSize (i.2 j).1 : ℝ) < min cs (18 * K)⁻¹ * (T.scale : ℝ)) ∧ bad i}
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

end TiltedIsing.Impl.RG.Weak51
