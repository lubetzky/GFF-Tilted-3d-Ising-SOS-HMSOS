-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightShellMoments
public import TiltedIsing.Impl.RG.WardChainAux

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => HeightTestPlane

/-- Rowwise connecting-weight masses give the exact two-density-shell field.
The row identity is the coordinate and coupling comparison of the selected marked rows with the
native shell and the supplied plane readout. -/
theorem packet8TwoDensityShell_of_rowwiseConnectingMass
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (r : ℝ)
    (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    {a B b : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hbdecay : 0 < b)
    (L : ℕ → Fin 3 → Fin 3 → (ℤ × ℤ) → ℂ)
    (μ : ℕ → Fin 3 → Fin 3 → Measure Plane)
    (C : ℕ → Fin 3 → Fin 3 → Plane → ℂ)
    (hC : ∀ j i t, AEStronglyMeasurable (C j i t) (μ j i t))
    (hWL : ∀ j i t, Integrable
      (fun z => packet8ConnectingWeight a (infraredScale T.native.shell j)
        (packet8LatticePosition z) * ‖L j i t z‖) Measure.count)
    (hWC : ∀ j i t, Integrable
      (fun z => packet8ConnectingWeight a (infraredScale T.native.shell j) z *
        ‖C j i t z‖) (μ j i t))
    (hMass : ∀ j i t,
      (∫ z, packet8ConnectingWeight a (infraredScale T.native.shell j)
          (packet8LatticePosition z) * ‖L j i t z‖ ∂Measure.count) +
        ∫ z, packet8ConnectingWeight a (infraredScale T.native.shell j) z *
          ‖C j i t z‖ ∂(μ j i t) ≤ B * ((2 : ℝ) ^ (-b)) ^ j)
    (hrow : ∀ j i t p,
      packet8SignedShellMultiplier (L j i t) (μ j i t) (C j i t) p =
        latticeMultiplier (fun z : ℤ × ℤ => T.shellPair j ![(z, i), (0, t)]) p -
          Dpl j i t (packet8Refl p)) :
    Packet8TwoDensityShell T r Dpl := by
  classical
  let decay : ℝ := (2 : ℝ) ^ (-b)
  let K : ℝ := 2 * max 1 (2 / a ^ 2) * B
  have hmax : 0 ≤ max 1 (2 / a ^ 2) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hmax) hB
  refine ⟨K, b, hK, hbdecay, ?_⟩
  intro i t j
  let s : ℝ := infraredScale T.native.shell j
  let Bj : ℝ := B * decay ^ j
  have hs : 0 < s := by
    dsimp [s]
    exact div_pos T.native.shell.dStar.property (by positivity)
  have hBj : 0 ≤ Bj := mul_nonneg hB (pow_nonneg (by positivity) _)
  have hBound := packet8SignedShellMultiplier_bounds_of_connectingWeight
    (L j i t) (μ j i t) (C j i t) ha hs (hC j i t) (hWL j i t) (hWC j i t)
    (by simpa [Bj, decay, s] using hMass j i t)
  rcases hBound with ⟨hzero, hdiff⟩
  constructor
  · calc
      ‖latticeMultiplier (fun z : ℤ × ℤ => T.shellPair j ![(z, i), (0, t)]) 0 -
          Dpl j i t (packet8Refl 0)‖ =
          ‖packet8SignedShellMultiplier (L j i t) (μ j i t) (C j i t) 0‖ := by
            rw [← hrow j i t 0]
      _ ≤ max 1 (2 / a ^ 2) * Bj := hzero
      _ ≤ K * decay ^ j := by
        have hfactor : 0 ≤ max 1 (2 / a ^ 2) * (B * decay ^ j) :=
          mul_nonneg hmax (mul_nonneg hB (pow_nonneg (by positivity) _))
        dsimp [K, Bj]
        nlinarith [hfactor]
  · intro p hp
    calc
      ‖(latticeMultiplier (fun z : ℤ × ℤ => T.shellPair j ![(z, i), (0, t)]) p -
          Dpl j i t (packet8Refl p)) -
        (latticeMultiplier (fun z : ℤ × ℤ => T.shellPair j ![(z, i), (0, t)]) 0 -
          Dpl j i t (packet8Refl 0))‖ =
          ‖packet8SignedShellMultiplier (L j i t) (μ j i t) (C j i t) p -
            packet8SignedShellMultiplier (L j i t) (μ j i t) (C j i t) 0‖ := by
              rw [← hrow j i t p, ← hrow j i t 0]
      _ ≤ (2 * (max 1 (2 / a ^ 2) * Bj)) * min 1 (‖p‖ / s) := hdiff p
      _ = K * decay ^ j * min 1
          (‖p‖ / infraredScale T.native.shell j) := by
            simp only [s]
            have hcoeff : 2 * (max 1 (2 / a ^ 2) * Bj) = K * decay ^ j := by
              dsimp [K, Bj]
              ring
            rw [hcoeff]

end TiltedIsing.Impl.RG.Weak51

end
