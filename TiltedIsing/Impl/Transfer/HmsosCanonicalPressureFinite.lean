-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalAffinity
import TiltedIsing.Impl.Lozenge.GeometryTorusCutCoordinates
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

/-! # Finite-volume convexity of the gauged canonical pressure -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open scoped Classical

/-- The black-site count is the absolute determinant of the period matrix,
the volume used in `eq:canonical-normalization-bound` (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem coefficientRgCanonicalVolume_eq_periodDet (T : RGTorusShape) :
    coefficientRgCanonicalVolume T = (T.basis.a * T.basis.d - T.basis.b * T.basis.c).natAbs := by
  let B := T.basis
  let f : HexCoord →+ HexCoord :=
    { toFun := fun x => (x.1 * B.a + x.2 * B.b, x.1 * B.c + x.2 * B.d)
      map_zero' := by simp
      map_add' := fun x y => by apply Prod.ext <;> simp [add_mul] <;> ring }
  have hcoord (x : HexCoord) : torusCutCoordinates B (realHex (f x)) = realHex x := by
    apply Prod.ext
    · dsimp [f, torusCutCoordinates, realHex]
      push_cast
      linear_combination (x.1 : ℝ) * B.right₁₁ + (x.2 : ℝ) * B.right₁₂
    · dsimp [f, torusCutCoordinates, realHex]
      push_cast
      linear_combination (x.1 : ℝ) * B.right₂₁ + (x.2 : ℝ) * B.right₂₂
  have hinj : Function.Injective f := by
    intro x y hxy
    have eq := (hcoord x).symm.trans
      ((congrArg (fun z => torusCutCoordinates B (realHex z)) hxy).trans (hcoord y))
    have h₁ : (x.1 : ℝ) = (y.1 : ℝ) := congrArg Prod.fst eq
    have h₂ : (x.2 : ℝ) = (y.2 : ℝ) := congrArg Prod.snd eq
    exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have hr : rgPeriodLattice B = f.range := by
    apply le_antisymm
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨(1, 0), by simp [f]⟩
      · exact ⟨(0, 1), by simp [f]⟩
    · intro x hx
      obtain ⟨⟨m, n⟩, rfl⟩ := hx
      have ha : (B.a, B.c) ∈ rgPeriodLattice B := AddSubgroup.subset_closure ⟨0, by simp⟩
      have hb : (B.b, B.d) ∈ rgPeriodLattice B := AddSubgroup.subset_closure ⟨1, by simp⟩
      exact add_mem (AddSubgroup.zsmul_mem _ ha m) (AddSubgroup.zsmul_mem _ hb n)
  let basis : Module.Basis (Fin 2) ℤ f.range :=
    (Module.Basis.finTwoProd ℤ).map (AddMonoidHom.ofInjective hinj).toIntLinearEquiv
  have hdet : (Module.Basis.finTwoProd ℤ).det (fun j => (basis j : HexCoord)) =
      B.a * B.d - B.b * B.c := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    change (basis 0 : HexCoord).1 * (basis 1 : HexCoord).2 -
      (basis 1 : HexCoord).1 * (basis 0 : HexCoord).2 = _
    simp only [basis, Module.Basis.map_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
    change (f (1, 0)).1 * (f (0, 1)).2 - (f (0, 1)).1 * (f (1, 0)).2 = _
    simp [f]
  have hcard := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ) f.range basis
  rw [hdet, AddSubgroup.index_eq_card, ← hr] at hcard
  change (Nat.card (HexCoord ⧸ rgPeriodLattice B) : ℝ) = _
  exact_mod_cast hcard

/-- The energy of a matching as a linear function of the gauged log weights.
The two coordinates correspond to orientations 1 and 0 (Lemma 5.43 [`lem:pressure-equal-density`]). -/
noncomputable def hmsosCanonicalMatchingEnergy {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ∑ e ∈ M.1, if e.2 = 1 then ContinuousLinearMap.fst ℝ ℝ ℝ
    else if e.2 = 0 then ContinuousLinearMap.snd ℝ ℝ ℝ else 0

/-- Evaluating the matching energy gives the exponent in its gauged weight. -/
theorem hmsosCanonicalMatchingEnergy_apply {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (u : ℝ × ℝ) :
    hmsosCanonicalMatchingEnergy M u =
      ∑ e ∈ M.1, if e.2 = 1 then u.1 else if e.2 = 0 then u.2 else 0 := by
  simp only [hmsosCanonicalMatchingEnergy, sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> rfl

noncomputable local instance pressureMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The finite pressure extends to all log weights by the same
positive completed matching sum (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
noncomputable def hmsosFiniteCanonicalPressure {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ) (u : ℝ × ℝ) : ℝ :=
  Real.log (∑ M, coefficientRgGaugedMatchingWeight c u M) / coefficientRgCanonicalVolume T

/-- Its values at liquid log weights are the actual normalized canonical
log partition (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem hmsosFiniteCanonicalPressure_eq_actual
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (hne : Nonempty (RGTorusPerfectEdgeMatching T)) :
    hmsosFiniteCanonicalPressure (F.torusCoefficient β ξ T hT)
        (coefficientRgLogLiquidCoordinates w) =
      coefficientRgCanonicalLogPartitionAGauge F hβ hξ T hT w /
        coefficientRgCanonicalVolume T := by
  rw [hmsosFiniteCanonicalPressure,
    coefficientRgGaugedMatchingWeight_sum_eq_exp_logPartition F hβ hξ T hT w hne,
    Real.log_exp]

/-- Finite-volume convexity with the completion coefficients held fixed.
Apply convexity of the exponential to the log probabilities at the two
weights, and sum their common normalized bound (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem hmsosFiniteCanonicalPressure_convex {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ) (hc : ∀ M : RGTorusPerfectEdgeMatching T,
      0 < rgTorusPatternCompletion c M.1)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hV : 0 < coefficientRgCanonicalVolume T) :
    ConvexOn ℝ Set.univ (hmsosFiniteCanonicalPressure c) := by
  let W := coefficientRgGaugedMatchingWeight c
  let Z (x : ℝ × ℝ) := ∑ M, W x M
  have hZ (x) : 0 < Z x :=
    Finset.sum_pos (fun M _ => mul_pos (hc M) (Real.exp_pos _))
      ⟨hne.some, Finset.mem_univ _⟩
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  let q (x : ℝ × ℝ) := Real.log (Z x)
  let L := a * q u + b * q v
  have hW (x : ℝ × ℝ) (M : RGTorusPerfectEdgeMatching T) :
      W x M = Real.exp (Real.log (rgTorusPatternCompletion c M.1) +
        hmsosCanonicalMatchingEnergy M x) := by
    rw [Real.exp_add, Real.exp_log (hc M), hmsosCanonicalMatchingEnergy_apply]
    rfl
  have he (M : RGTorusPerfectEdgeMatching T) :
      W (a • u + b • v) M / Real.exp L ≤
        a * (W u M / Z u) + b * (W v M / Z v) := by
    calc
      _ = Real.exp (a * (Real.log (rgTorusPatternCompletion c M.1) +
          hmsosCanonicalMatchingEnergy M u - q u) +
        b * (Real.log (rgTorusPatternCompletion c M.1) +
          hmsosCanonicalMatchingEnergy M v - q v)) := by
        rw [hW, ← Real.exp_sub]
        congr 1
        simp only [map_add, map_smul, smul_eq_mul, L]
        linear_combination -Real.log (rgTorusPatternCompletion c M.1) * hab
      _ ≤ _ := by
        rw [hW, hW, ← Real.exp_log (hZ u), ← Real.exp_log (hZ v),
          ← Real.exp_sub, ← Real.exp_sub]
        exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun M _ => he M)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hs
  change Z (a • u + b • v) / Real.exp L ≤ a * (Z u / Z u) + b * (Z v / Z v) at hs
  rw [div_self (hZ u).ne', div_self (hZ v).ne', mul_one, mul_one, hab] at hs
  have hlog : q (a • u + b • v) ≤ L := by
    have hz := (div_le_iff₀ (Real.exp_pos L)).mp hs
    rw [one_mul, ← Real.exp_log (hZ (a • u + b • v)), Real.exp_le_exp] at hz
    exact hz
  change q (a • u + b • v) / coefficientRgCanonicalVolume T ≤
    a * (q u / coefficientRgCanonicalVolume T) + b * (q v / coefficientRgCanonicalVolume T)
  simpa only [L, add_div, mul_div_assoc] using div_le_div_of_nonneg_right hlog hV.le

end TiltedIsing.Impl.Transfer

end
