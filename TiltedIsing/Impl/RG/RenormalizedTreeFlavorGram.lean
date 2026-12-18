-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeContinuousGram
public import TiltedIsing.Impl.RG.RenormalizedTreeAmplitude
import Mathlib.Tactic

/-!
# Real-position Gram bounds for the actual two-flavor vertex covariance

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The field-selection covariance vanishes between different
flavors. Orthogonal copies of the SAME annular L² space implement this
Kronecker delta, without estimating determinants by an entrywise factorial.
Thus the actual covariance used by renormalizedTreeFunctional has a Gram
representation at all real coupled-test positions. Minimum-path forest
interpolation retains the residual degree, even at coincident positions.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Orthogonal flavor copies of annular L². This is an auxiliary Hilbert
space for the existing covariance, not another kernel carrier. -/
noncomputable abbrev RenormalizedFlavorL2 (D : InfraredShellData) (j : ℕ) :=
  PiLp 2 (fun _ : Fin 2 => InfraredMomentumL2 D j)

/-- The actual two-flavor continuous covariance has Gram vectors with a
constant independent of positions, field degree and flavor assignment.
No Gram or determinant identity is supplied by the caller. -/
theorem renormalizedFlavorGram_shell (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j,
      ∃ U W : Fin 2 → (ℝ × ℝ) → RenormalizedFlavorL2 D j,
        (∀ ω ω' x y,
          (if ω = ω' then shellCovarianceInterpolation D j ω (x - y) else 0) =
            inner ℂ (U ω x) (W ω' y)) ∧
        (∀ ω x, ‖U ω x‖ ≤ C * Real.sqrt (infraredScale D j)) ∧
        (∀ ω y, ‖W ω y‖ ≤ C * Real.sqrt (infraredScale D j)) := by
  obtain ⟨C, hC, hgram⟩ := renormalizedContinuousGram_shell D
  refine ⟨C, hC, ?_⟩
  intro j
  choose U W hi hU hW using hgram j
  refine ⟨fun ω x => PiLp.single 2 ω (U ω x),
    fun ω y => PiLp.single 2 ω (W ω y), ?_, ?_, ?_⟩
  · intro ω ω' x y
    fin_cases ω <;> fin_cases ω' <;>
      simp [PiLp.inner_apply, PiLp.single_apply, hi]
  · intro ω x
    simpa only [PiLp.norm_single] using hU ω x
  · intro ω y
    simpa only [PiLp.norm_single] using hW ω y

/-- The covariance in the ACTUAL recursive functional has a continuous
Gram representation, for every complete occurrence tuple, with one
constant before all field degrees (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedVertexCovariance_gram
    (history : RenormalizedPrescribedHistory) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q n : ℕ} (black white : Fin q → Fin 2)
      (x : RenormalizedPositions (q + q + n)),
      ∃ U W : Fin q → RenormalizedFlavorL2 (history.shellData h) h,
        renormalizedVertexCovariance history h black white x =
          Matrix.of (fun i j => inner ℂ (U i) (W j)) ∧
        (∀ i, ‖U i‖ ≤ C * Real.sqrt (infraredScale (history.shellData h) h)) ∧
        (∀ i, ‖W i‖ ≤ C * Real.sqrt (infraredScale (history.shellData h) h)) := by
  obtain ⟨C, hC, hg⟩ := renormalizedFlavorGram_shell (history.shellData h)
  obtain ⟨U, W, hi, hU, hW⟩ := hg h
  refine ⟨C, hC, ?_⟩
  intro q n black white x
  refine ⟨fun i => U (black i) (x (Fin.castAdd n (Fin.castAdd q i))),
    fun j => W (white j) (x (Fin.castAdd n (Fin.natAdd q j))), ?_,
    fun i => hU _ _, fun i => hW _ _⟩
  ext i j
  exact hi _ _ _ _

/-- The actual field-selected residual covariance minor retains the
correct Gram cost at every continuous Taylor position. All original
forest parameters and occurrence deletions remain in the statement. -/
theorem renormalizedVertexCovariance_residual_bound
    (history : RenormalizedPrescribedHistory) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [LinearOrder V]
      {q n : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
      (black white : Fin q → Fin 2) (x : RenormalizedPositions (q + q + n))
      (s : S → ℝ) (c : ContractionHistory q S.toList.length),
      ‖(wickResidualMatrix S b w (renormalizedVertexCovariance history h black white x) s c).det‖ ≤
        (C * Real.sqrt (infraredScale (history.shellData h) h)) ^
          (2 * (q - S.toList.length)) := by
  obtain ⟨C, hC, hg⟩ := renormalizedVertexCovariance_gram history h
  refine ⟨C, hC, ?_⟩
  intro V _ _ q n S b w black white x s c
  obtain ⟨U, W, hi, hU, hW⟩ := hg black white x
  rw [hi]
  refine (firstTreeResidualDeterminant_le S b w U W s c).trans ?_
  have hn : 0 ≤ C * Real.sqrt (infraredScale (history.shellData h) h) := by positivity
  have hp (A : Fin q → RenormalizedFlavorL2 (history.shellData h) h)
      (hA : ∀ i, ‖A i‖ ≤ C * Real.sqrt (infraredScale (history.shellData h) h))
      (idx : Fin (q - S.toList.length) → Fin q) :
      (∏ i, ‖A (idx i)‖) ≤
        (C * Real.sqrt (infraredScale (history.shellData h) h)) ^ (q - S.toList.length) := by
    calc
      _ ≤ ∏ _i : Fin (q - S.toList.length),
          C * Real.sqrt (infraredScale (history.shellData h) h) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA _)
      _ = _ := by simp
  exact (mul_le_mul (hp U hU _) (hp W hW _)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg hn _)).trans_eq
      (by rw [← pow_add]; congr 1; omega)

end TiltedIsing.Impl.RG
