-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSupplySelectedTerminalBound
public import TiltedIsing.Impl.Reference.C3WardTerminalVacuumFactor
public import TiltedIsing.Impl.RG.WardTwoLabelMergerEstimate
import Mathlib.Tactic

@[expose] public section

open Filter
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- For fixed Fourier tests, the pruned two-label source-tree estimates give
the uniform shell and joint-final-row input used by the lifted-prefix adapter. -/
theorem packet8Ward_testedBounds_of_fixedTestPrunedSourceTree
    (D : AdaptedInfraredCutoffData) (g : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : Set.Ici (1 : ℝ) → (ℤ × ℤ) → ℂ)
    (B₀ J₀ : ℝ) (hB₀ : 0 ≤ B₀) (hJ₀ : 0 ≤ J₀)
    (X : Set.Ici (1 : ℝ) → ℕ → ℝ)
    (F : Set.Ici (1 : ℝ) → Finset (Fin 2) → ℕ → ℝ)
    (hEmpty : ∀ L j, F L ∅ j = 0)
    (hFull : ∀ L j, F L Finset.univ j = 0)
    (hStart : ∀ L, X L 0 ≤ B₀)
    (hStep : ∀ L j, X L (j + 1) ≤
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) * X L j +
        B₀ * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j))
    (hBlock : ∀ L (t : Equiv.Perm (Fin 2)) j,
      F L {t.symm 0} j ≤ J₀ * X L j +
        B₀ * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j))
    (hShell : ∀ L j,
      ‖packet7C3WardTestedShellScalar D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) j‖ ≤
        ∑ S : Finset (Fin 2), F L S j)
    (hJoint : ∀ L H,
      ‖packet7C3WardTestedTerminalScalar D (g : ℂ) L.val ω₁ ω₂
          (a₁ L) (a₂ L) H‖ ≤ ∑ S : Finset (Fin 2), F L S H) :
    ∀ (N : Set.Ici (1 : ℝ) → ℕ), Tendsto N atTop atTop →
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ᶠ L : Set.Ici (1 : ℝ) in atTop, ∀ j < N L,
          ‖packet7C3WardTestedShellScalar D (g : ℂ) L.val ω₁ ω₂
              (a₁ L) (a₂ L) j‖ ≤
            B * ∑ k ∈ Finset.range (j + 1),
              ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j - k) *
                ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * k)) ∧
        (∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
          ‖packet7C3WardTestedTerminalScalar D (g : ℂ) L.val ω₁ ω₂
              (a₁ L) (a₂ L) (N L)‖ ≤
            B * ∑ k ∈ Finset.range (N L + 1),
              ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (N L - k) *
                ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * k)) := by
  intro N hN
  let q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let B := 2 * J₀ * (2 * B₀ + (2 * B₀) / q) + 2 * B₀
  have hq : 0 < q := by dsimp [q]; positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hRows (L : Set.Ici (1 : ℝ)) (j : ℕ) :
      (∑ S : Finset (Fin 2), F L S j) ≤
        B * ∑ k ∈ Finset.range (j + 1), q ^ (j - k) * q ^ (2 * k) := by
    let Y : ℕ → ℝ := fun n => ∑ S : Finset (Fin 2), F L S n
    have hY : ∀ n, Y n ≤ (2 * J₀) * X L n + (2 * B₀) * q ^ (2 * n) := by
      intro n
      calc
        Y n ≤ 2 * (J₀ * X L n + B₀ * q ^ (2 * n)) := by
          simpa [Y, q] using packet8Ward_twoLabelBlockSum_le
            (F L) (fun n => J₀ * X L n + B₀ * q ^ (2 * n))
            (hEmpty L) (hFull L) (hBlock L) n
        _ = (2 * J₀) * X L n + (2 * B₀) * q ^ (2 * n) := by ring
    have hStart' : X L 0 ≤ (2 * B₀) * (1 : ℝ) := by
      calc
        X L 0 ≤ B₀ := hStart L
        _ ≤ 2 * B₀ := by linarith
        _ = (2 * B₀) * 1 := by ring
    have hStep' : ∀ n, X L (n + 1) ≤ q * X L n +
        (2 * B₀) * q ^ (2 * n) * (1 : ℝ) := by
      intro n
      have hExtra : B₀ * q ^ (2 * n) ≤ (2 * B₀) * q ^ (2 * n) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      simpa [q, mul_one] using (hStep L n).trans (add_le_add le_rfl hExtra)
    have hY' : ∀ n, Y n ≤ (2 * J₀) * X L n +
        (2 * B₀) * q ^ (2 * n) * (1 : ℝ) := by
      intro n
      simpa only [mul_one] using hY n
    have hMerged := TiltedIsing.Impl.RG.sourceRGTwoSourceMerger_readout_le_of_step
      (q := q) (B := 2 * B₀) (J := 2 * J₀) hq
      (by positivity) (by positivity) (X L) (fun _ => 1) Y
      (fun _ => by norm_num) hStart' hStep' hY'
    simpa [B, Y, q, mul_one] using hMerged j
  have hShellBound (L : Set.Ici (1 : ℝ)) (j : ℕ) :
      ‖packet7C3WardTestedShellScalar D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) j‖ ≤
        B * ∑ k ∈ Finset.range (j + 1), q ^ (j - k) * q ^ (2 * k) := by
    exact (hShell L j).trans (hRows L j)
  have hJointBound (L : Set.Ici (1 : ℝ)) (H : ℕ) :
      ‖packet7C3WardTestedTerminalScalar D (g : ℂ) L.val ω₁ ω₂
          (a₁ L) (a₂ L) H‖ ≤
        B * ∑ k ∈ Finset.range (H + 1), q ^ (H - k) * q ^ (2 * k) := by
    exact (hJoint L H).trans (hRows L H)
  refine ⟨B, hB, ?_, ?_⟩
  · apply Eventually.of_forall
    intro L
    intro j hj
    simpa [q] using hShellBound L j
  · apply Eventually.of_forall
    intro L
    simpa [q] using hJointBound L (N L)

end TiltedIsing.Impl.RG.Weak51

end
