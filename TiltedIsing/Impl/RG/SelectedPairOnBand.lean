-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedMarkedExpansions
public import TiltedIsing.Impl.RG.SelectedPairFourierUniqueness
public import TiltedIsing.Impl.RG.HeightCovarianceTraced
import Mathlib.Tactic

/-! # The punctured-band uniqueness step for selected pair rows

The scalar-statement sampling step must identify the continuous lattice and plane residual multipliers
against every smooth test supported in the punctured band. This module isolates the last Fourier
uniqueness step: once those tested residuals agree, continuity fills the origin and the two finite
row sums share one local term. -/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped ContDiff SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "P" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The lattice shell with the selected finite marked rows removed. -/
def selectedLatticeResidual (T : Packet8NativeTrajectoryAt hb hx w d)
    (L : Packet9ScalarGroups 1 Z) (j : ℕ) (i t : Fin 3) : P → ℂ :=
  fun p => TiltedIsing.Impl.Height.latticeMultiplier
      (fun z : Z => T.shellPair j ![(z, i), (0, t)]) p -
    ∑ u : Fin L.count, pairRowFourier L ![i, t] u p

/-- The plane shell with its selected finite marked rows removed. -/
def selectedPlaneResidual (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (V : Packet9ScalarGroups 1 P) (j : ℕ) (i t : Fin 3) : P → ℂ :=
  fun p =>
    let k := packet8Refl p
    let pk : P := WithLp.toLp 2 ![k.1, k.2]
    Dpl j i t k - ∑ u : Fin V.count, pairRowFourier V ![i, t] u pk

/-- Tested equality of the two residual multipliers on the punctured ball. This is the local
sampling consequence required from the scalar statement; the theorem below supplies the remaining
Fourier uniqueness and common-row assembly. -/
theorem selectedPairOnBand_of_stoppedCoupling_and_testedResidualEquality
    {F : Family} {SP : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {A : Packet10SectorLawTraceAt SP hb hx} {m C ρ σ : ℝ}
    (M : Packet8TracedCovarianceMember A m C ρ σ) (r : ℝ)
    (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (L : ℕ → Packet9ScalarGroups 1 Z) (V : ℕ → Packet9ScalarGroups 1 P)
    (hr : 0 < r)
    (hP5 : Packet8PlaneShellMultiplier A.trajectory.native M.coupling
      (packet8NativeBall r) (packet9ChiralityTransport A.trajectory.native M.density.c) Dpl)
    (hcontL : ∀ j i t, Continuous (selectedLatticeResidual A.trajectory (L j) j i t))
    (hcontV : ∀ j i t, Continuous (selectedPlaneResidual Dpl (V j) j i t))
    (htest : ∀ j i t (ψ : P → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : P) r \ ({0} : Set P) →
      ∫ p, ψ p • selectedLatticeResidual A.trajectory (L j) j i t p =
        ∫ p, ψ p • selectedPlaneResidual Dpl (V j) j i t p) :
    ∃ pure : ℕ → Fin 3 → Fin 3 → P → ℂ,
      heightPairRowSums A.trajectory r M.coupling
        (packet9ChiralityTransport A.trajectory.native M.density.c) Dpl L V pure := by
  let pure : ℕ → Fin 3 → Fin 3 → P → ℂ :=
    fun j i t => selectedLatticeResidual A.trajectory (L j) j i t
  refine ⟨pure, hP5, ?_⟩
  intro j i t p hp
  have hEq := TiltedIsing.Impl.RG.Weak51.continuous_eq_on_ball_of_tested_eq_off_zero
    hr (hcontL j i t) (hcontV j i t) (by
      intro ψ hψ hc hs
      exact htest j i t ψ hψ hc hs)
  have hres := hEq hp
  have hLsum : HasSum (fun u : Fin (L j).count => pairRowFourier (L j) ![i, t] u p)
      (∑ u : Fin (L j).count, pairRowFourier (L j) ![i, t] u p) :=
    hasSum_fintype _
  let k := packet8Refl p
  let pk : P := WithLp.toLp 2 ![k.1, k.2]
  have hVsum : HasSum (fun u : Fin (V j).count => pairRowFourier (V j) ![i, t] u pk)
      (∑ u : Fin (V j).count, pairRowFourier (V j) ![i, t] u pk) :=
    hasSum_fintype _
  refine ⟨?_, ?_⟩
  · change HasSum (fun u : Fin (L j).count => pairRowFourier (L j) ![i, t] u p)
      (TiltedIsing.Impl.Height.latticeMultiplier
        (fun z : Z => A.trajectory.shellPair j ![(z, i), (0, t)]) p - pure j i t p)
    simpa [pure, selectedLatticeResidual] using hLsum
  · change HasSum (fun u : Fin (V j).count => pairRowFourier (V j) ![i, t] u pk)
      (Dpl j i t k - pure j i t p)
    have hres' :
        TiltedIsing.Impl.Height.latticeMultiplier
          (fun z : Z => A.trajectory.shellPair j ![(z, i), (0, t)]) p -
            (∑ u : Fin (L j).count, pairRowFourier (L j) ![i, t] u p) =
          Dpl j i t k - (∑ u : Fin (V j).count, pairRowFourier (V j) ![i, t] u pk) := by
      simpa [selectedLatticeResidual, selectedPlaneResidual, k, pk] using hres
    have hsum : (∑ u : Fin (V j).count, pairRowFourier (V j) ![i, t] u pk) =
        Dpl j i t k - pure j i t p := by
      dsimp [pure, selectedLatticeResidual]
      linear_combination hres'
    rw [← hsum]
    simpa [pairGroupHasSum] using hVsum

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
