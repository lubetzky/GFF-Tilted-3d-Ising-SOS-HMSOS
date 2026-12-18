-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedSlowLimit
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedTreeMoment
import Mathlib.Tactic

/-! # The slow kinetic phase on the pinned occupied C.3 chart -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The kinetic test of a retained pair tends to the signed first
moment in the raw Fourier convention. This uses the actual four
antiperiodic mode labels. -/
theorem packet7C3OccupiedSlow_gradPhase_tendsto
    (c : Bool) {d : ℝ → ℝ × ℝ} {d₀ : ℝ × ℝ} (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun T : ℝ => ((T : ℂ) / (4 * Real.pi)) *
      gradCombo c (fun k => Complex.exp (referenceDensityTorusRawFourierPhase T k (d T))))
      atTop (𝓝 (Complex.I * (crd c (-d₀) : ℂ))) := by
  have he (T : ℝ) (k : ℤ × ℤ) :
      Complex.exp (referenceDensityTorusRawFourierPhase T k (d T)) =
        phaseExp (adaptedMode T k) (-d T) := by
    have hk : referenceDensityShellMomentum T k = adaptedMode T k := rfl
    unfold referenceDensityTorusRawFourierPhase phaseExp momentumPairing
    rw [hk]
    simp only [Prod.fst_neg, Prod.snd_neg]
    congr 1
    push_cast
    ring
  simp_rw [he]
  exact tendsto_gradPhaseC c hd.neg

/-- The slow kinetic factor in a fixed pinned row fits the displacement
weight used for integration on the central chart. -/
theorem packet7C3OccupiedSlow_gradPhase_norm_le_tree
    {n : ℕ} (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool)
    (y : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (a b : Fin (n+1)) (u v : ℝ × ℝ) (c : Bool) (T : ℝ) (hT : 0 < T) :
    let I := {i : Fin (n+1) // i ≠ root}
    let extend (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j,hj⟩ else 0
    let D (i : I) := if fwd i then y i + (d i - extend (p i)) else extend (p i) + (d i - y i)
    let w := (u + extend a) - (v + extend b)
    ‖((T : ℂ) / (4 * Real.pi)) *
        gradCombo c (fun k => Complex.exp (referenceDensityTorusRawFourierPhase T k w))‖ ≤
      (‖u‖ + ‖v‖ + ((rank a : ℝ) + (rank b : ℝ)) * (1 + ∑ i : I, ‖d i‖)) *
      ∏ i : I, (1 + ‖D i‖) := by
  intro I extend D w
  exact (packet7C3OccupiedSlow_gradPhase_norm_le c T hT w).trans
    ((norm_crd_le c w).trans
      (packet7C3CentralTree_relativePosition_norm_le root rank p hp d fwd y a b u v))

end TiltedIsing.Impl.Reference
