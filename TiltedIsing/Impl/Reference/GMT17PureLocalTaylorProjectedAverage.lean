-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTranslationNorm
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import Mathlib.Tactic

/-! # Averaging the retained Taylor decomposition

The mode projection and the signed translation are diagonal on the
exterior generators. Their commutation allows the exact signed split
to be averaged before identifying the local terms.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann

variable (c0 L : ℝ) {N : ℕ}

private theorem taylorModeTranslate_gen (a : Fin N × Fin N) (i : Fin (4 * irDim c0 L)) :
    ∃ s : ℂ, taylorModeTranslate c0 L N a (gen i) = s • gen i := by
  unfold taylorModeTranslate gen
  rw [ExteriorAlgebra.map_apply_ι, ← Pi.basisFun_apply, Module.Basis.constr_basis]
  split
  · exact ⟨_, by rw [map_smul]⟩
  · exact ⟨1, by rw [one_smul]⟩

private theorem project_gen_eq_zero_or_self {m : ℕ} (S : Finset (Fin m))
    (i : Fin (4*m)) :
    projectPureLocalModes S (gen i) = 0 ∨ projectPureLocalModes S (gen i) = gen i := by
  by_cases hi : i.val < 2 * m
  · let a : Fin m := ⟨i.val / 2, by omega⟩
    have ha : i = phiIdx a (decide (i.val % 2 = 1)) := by
      apply Fin.ext
      by_cases h : i.val % 2 = 1 <;> simp [phiIdx, a, h] <;> omega
    rw [ha, ← show phi (decide (i.val % 2 = 1)) a = gen (phiIdx a _) from rfl,
      projectPureLocalModes_phi]
    split <;> simp
  · left
    have hs : splitModeGen m (Pi.single i 1) = 0 := by
      rw [← Pi.basisFun_apply, splitModeGen, Module.Basis.constr_basis, dite_eq_right hi]
    simp only [projectPureLocalModes, AlgHom.comp_apply, gen, ExteriorAlgebra.map_apply_ι,
      hs, map_zero]

/-- Retaining momentum modes commutes with the grid translation. -/
theorem projectPureLocalModes_taylorModeTranslate (S : Finset (Fin (irDim c0 L)))
    (a : Fin N × Fin N) (X : Alg (irDim c0 L)) :
    projectPureLocalModes S (taylorModeTranslate c0 L N a X) =
      taylorModeTranslate c0 L N a (projectPureLocalModes S X) := by
  have h : (projectPureLocalModes S).comp (taylorModeTranslate c0 L N a) =
      (taylorModeTranslate c0 L N a).comp (projectPureLocalModes S) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ (Fin (4 * irDim c0 L))).ext fun i => ?_
    change projectPureLocalModes S (taylorModeTranslate c0 L N a
        (ExteriorAlgebra.ι ℂ _)) = taylorModeTranslate c0 L N a
          (projectPureLocalModes S (ExteriorAlgebra.ι ℂ _))
    rw [Pi.basisFun_apply]
    change projectPureLocalModes S (taylorModeTranslate c0 L N a (gen i)) =
      taylorModeTranslate c0 L N a (projectPureLocalModes S (gen i))
    obtain ⟨s, hs⟩ := taylorModeTranslate_gen c0 L a i
    rw [hs, map_smul]
    rcases project_gen_eq_zero_or_self S i with h | h
    · rw [h, map_zero, smul_zero]
    · rw [h, hs]
  exact AlgHom.congr_fun h X

/-- Retaining modes commutes with uniform translation averaging. -/
theorem projectPureLocalModes_taylorGridAverage (S : Finset (Fin (irDim c0 L)))
    (X : Alg (irDim c0 L)) :
    projectPureLocalModes S (taylorGridAverage c0 L N X) =
      taylorGridAverage c0 L N (projectPureLocalModes S X) := by
  simp only [taylorGridAverage, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, map_smul, map_sum, projectPureLocalModes_taylorModeTranslate]

/-- The retained readout takes the signed site average to the mode
average. -/
theorem retainedTaylorJetReadout_gridAverage (hN : 0 < N) (k : ℕ)
    (Y : TiltedIsing.Impl.Grassmann.Algebra (taylorJetDim N)) :
    retainedTaylorJetReadout c0 L N k (taylorJetGridAverage N Y) =
      taylorGridAverage c0 L N (retainedTaylorJetReadout c0 L N k Y) := by
  simp only [retainedTaylorJetReadout, AlgHom.comp_apply, taylorJetReadout_gridAverage c0 L hN,
    projectPureLocalModes_taylorGridAverage]

/-- The exact retained decomposition can be taken on the averaged
branches whenever the input is fixed by the signed grid average. -/
theorem retainedTaylorJetReadout_averagedTrim_of_invariant
    (hc : 0 < c0) (hL : 0 < L) (hN : 0 < N) (k : ℕ)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (Y : TiltedIsing.Impl.Grassmann.Algebra (taylorJetDim N))
    (hY : taylorJetGridAverage N Y = Y) :
    retainedTaylorJetReadout c0 L N k Y =
      retainedTaylorJetReadout c0 L N k (taylorJetGridAverage N (taylorTrimLinear c0 L k true Y)) +
      retainedTaylorJetReadout c0 L N k (taylorJetGridAverage N (taylorTrimLinear c0 L k false Y)) := by
  rw [← map_add, ← map_add, retainedTaylorJetReadout_gridAverage c0 L hN,
    retainedTaylorJetReadout_taylorTrimLinear c0 L k hc hL hN hgrid,
    ← retainedTaylorJetReadout_gridAverage c0 L hN, hY]

private theorem rootedJetActivity_smul_sum_le {d : ℕ} {A : Type*} [Fintype A]
    (s : ℝ) (hs : 0 ≤ s) (order : Fin (2*d) → ℕ)
    (w : Finset (Fin (2*d)) → ℝ≥0∞) (c : ℂ) (X : A → Algebra d) (g : Fin (2*d)) :
    rootedJetActivity s order w (c • ∑ a, X a) g ≤
      ENNReal.ofReal ‖c‖ * ∑ a, rootedJetActivity s order w (X a) g := by
  classical
  unfold rootedJetActivity
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  let q : ℝ := s ^ ((S.card : ℝ) / 2 - 2) * s ^ (∑ x ∈ S, order x)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  simp only [map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    smul_eq_mul, norm_mul]
  change ENNReal.ofReal (‖c‖ * ‖∑ a, (monomialBasis d).repr (X a) S‖ * q) * w S ≤
    ENNReal.ofReal ‖c‖ * ∑ a, ENNReal.ofReal (‖(monomialBasis d).repr (X a) S‖ * q) * w S
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (norm_nonneg _) hq),
    ← mul_assoc (ENNReal.ofReal ‖c‖), ← ENNReal.ofReal_mul (norm_nonneg c),
    ← Finset.sum_mul, ← mul_assoc ‖c‖]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) hq))
    le_rfl

/-- Averaging the remainder bounds it by the same uniform activity.
The translated root is reindexed before taking the common bound. -/
theorem taylorJetDiameterPhysicalActivity_gridAverage_le (hN : 0 < N) (k : ℕ)
    (κ ρ : ℝ) (Y : Algebra (taylorJetDim N)) (B : ℝ≥0∞)
    (hY : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ B)
    (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetGridAverage N Y) g ≤ B := by
  simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
  refine (rootedJetActivity_smul_sum_le _ (by positivity) _ _ _ _ _).trans ?_
  change ENNReal.ofReal ‖((N : ℂ)^2)⁻¹‖ *
    (∑ a : Fin N × Fin N, taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetTranslate a Y) g) ≤ B
  have hbound (a : Fin N × Fin N) :
      taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetTranslate a Y) g ≤ B := by
    obtain ⟨i, rfl⟩ := (taylorJetGeneratorShift a).surjective g
    rw [taylorJetDiameterPhysicalActivity_translate L hN]
    exact hY i
  calc
    _ ≤ ENNReal.ofReal ‖((N : ℂ)^2)⁻¹‖ * ∑ _a : Fin N × Fin N, B :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ => hbound a)
    _ = B := by
      have hpos : 0 < (N : ℝ)^2 := by positivity
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        ← pow_two, Nat.cast_pow, norm_inv, norm_pow, Complex.norm_natCast, ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg N),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
        ENNReal.ofReal_one, one_mul]

end TiltedIsing.Impl.Reference.GMT20Parameters
