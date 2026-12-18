-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRowPin
import Mathlib.Tactic

/-! # Relative vertex phases of a balanced ultraviolet word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The physical vertex phases of a balanced output word are invariant
under a common displacement in the planar cover. The two colours
carry opposite characters (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletVertexPhases_add
    (y : Fin 3 → ℂ) {k : ℕ} (b : Fin k → Bool) (u : Fin k → HexCoord)
    (a : HexCoord)
    (hbal : (Finset.univ.filter fun i => b i = true).card =
      (Finset.univ.filter fun i => b i = false).card) :
    (∏ i, torusFirstStepImageVertexPhase y (u i + a, b i)) =
      ∏ i, torusFirstStepImageVertexPhase y (u i, b i) := by
  let τ := torusFirstStepOrientationCharacter y
  let c := τ (torusFirstStepModeCoordinates a)
  let factor (i : Fin k) := if b i then c else c⁻¹
  have hleg (i : Fin k) : torusFirstStepImageVertexPhase y (u i + a, b i) =
      torusFirstStepImageVertexPhase y (u i, b i) * factor i := by
    unfold torusFirstStepImageVertexPhase torusFirstStepLocalGauge factor
    simp only [map_add, AddChar.map_add_eq_mul]
    cases hi : b i
    · simp only [Bool.false_eq_true, ite_false, mul_inv, c, τ, mul_assoc]
    · simp only [ite_true, c, τ, mul_assoc]
  have hfilter : Finset.univ.filter (fun i => ¬ b i = true) =
      Finset.univ.filter (fun i => b i = false) := by
    ext i
    cases b i <;> simp
  have hprod : (∏ i, factor i) = 1 := by
    have hc : c ≠ 0 := (τ.val_isUnit _).ne_zero
    simp only [factor, Finset.prod_ite, hfilter, Finset.prod_const]
    rw [hbal, ← mul_pow, mul_inv_cancel₀ hc, one_pow]
  simp only [hleg, Finset.prod_mul_distrib, hprod, mul_one]

/-- The offset from absolute to first-leg-relative output representatives
is exactly the character that converts the corresponding vertex phases.
The first relative lift is zero. Both sides use the same ordered word,
including when a physical generator is repeated (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletRelativeVertexPhases
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (p : HexCoord ⧸ rgPeriodLattice T.basis)
    (q : Fin (n + 1) → HexCoord ⧸ rgPeriodLattice T.basis)
    (b : Fin (n + 2) → Bool)
    (hbal : (Finset.univ.filter fun i => b i = true).card =
      (Finset.univ.filter fun i => b i = false).card) :
    let Γ := rgPeriodLattice T.basis
    let x i := infraredTorusImageEquiv Γ (Fin.cons (α := fun _ => HexCoord ⧸ Γ) p q i, 0)
    let row : TorusFirstStepImageRow Γ n := (b, fun i => q i - p)
    let E := lastModeUltravioletRelativeOutputLifts Γ p q
    let γ := E ⟨0, rfl⟩
    (∏ i, torusFirstStepImageVertexPhase y (x i, b i)) *
      (∏ i, torusFirstStepImageTwist T y n b i (γ i)) =
      ∏ i, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n row i, b i) := by
  intro Γ x row E γ
  have hx := lastMode_ultraviolet_pinnedOutputLift_eq_relativeImage Γ p q ⟨0, rfl⟩
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero, add_zero] at hx
  have hshift : (∏ i, torusFirstStepImageVertexPhase y (x i, b i)) =
      ∏ i, torusFirstStepImageVertexPhase y
        (Fin.cons (α := fun _ => HexCoord) 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (row.2, γ)) i, b i) := by
    rw [← hx]
    exact (lastMode_ultravioletVertexPhases_add y b x (-x 0) hbal).symm
  rw [hshift, Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_succ (n := n + 1)]
  simp only [Fin.cons_zero, Fin.cons_succ, torusFirstStepImageLift]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (fun z => torusFirstStepImageVertexPhase y (0, b 0) * z)
  apply Finset.prod_congr rfl
  intro i _
  change torusFirstStepImageVertexPhase y
      (infraredTorusImageEquiv Γ (row.2 i, γ i), b i.succ) *
      torusFirstStepImageBoundaryCharacter T y (b i.succ) (γ i) =
    torusFirstStepImageVertexPhase y (infraredTorusImageEquiv Γ (row.2 i, 0), b i.succ)
  rw [infraredTorusImageEquiv_add Γ (row.2 i) (γ i)]
  unfold torusFirstStepImageVertexPhase
  rw [mul_assoc, torusFirstStepLocalGauge_add_period]

end TiltedIsing.Impl.Transfer
