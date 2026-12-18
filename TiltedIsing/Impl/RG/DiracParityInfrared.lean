-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityGraphSums
public import TiltedIsing.Impl.RG.InfraredCovarianceNode
import Mathlib.Tactic

/-! # Connected sums for the actual finite sums of linear infrared shells

This instantiates the graph carrier with the source propagators of
the paper and discharges the summability needed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The linear source propagator is absolutely summable, by the full and comparison-shell weighted bounds. -/
theorem diracParity_linearShell_absolute_summability
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) :
    Summable (fun x : ℤ × ℤ => ‖linearShellCovariance D j flavor x‖) := by
  obtain ⟨C, c, hC, hc, hb⟩ := (infraredCovarianceNode D).1 0
  have hw := (hb 0 0 rfl j flavor).2
  dsimp only at hw
  have habs {f : ℤ × ℤ → ℂ}
      (hf : Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (x.1, x.2))) * ‖f x‖)) :
      Summable (fun x => ‖f x‖) := by
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    have he : 1 ≤ Real.exp ((c / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (x.1, x.2))) := Real.one_le_exp (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg (f x))
  have hfull : Summable (fun x : ℤ × ℤ => ‖shellCovariance D j flavor x‖) := by
    apply habs
    simpa only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      shellCovarianceInterpolation_at_lattice] using hw.1
  have hrem : Summable (fun x : ℤ × ℤ =>
      ‖shellCovariance D j flavor x - linearShellCovariance D j flavor x‖) := by
    apply habs
    simpa only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      shellCovarianceRemainderInterpolation, shellCovarianceInterpolation_at_lattice,
      linearShellCovarianceInterpolation_at_lattice] using hw.2.2.1
  apply (hfull.add hrem).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have hh := norm_sub_le (shellCovariance D j flavor x)
    (shellCovariance D j flavor x - linearShellCovariance D j flavor x)
  simpa only [sub_sub_cancel] using hh

/-- Absolute summability is preserved under the finite shell sums used
in the source reference interaction. -/
theorem diracParity_finiteShell_absolute_summability
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ) (flavor : Fin 2) :
    Summable (fun x : ℤ × ℤ => ‖∑ j ∈ J flavor, linearShellCovariance D j flavor x‖) := by
  induction J flavor using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have hh := (diracParity_linearShell_absolute_summability D j flavor).add ih
    apply hh.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    rw [Finset.sum_insert hj]
    exact norm_add_le _ _

/-- The finite sum of linear shell covariances.
`J flavor` selects shells independently for each flavor. -/
@[expose] noncomputable def diracReferencePropagator (D : InfraredShellData)
    (J : Fin 2 → Finset ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  ∑ j ∈ J flavor, linearShellCovariance D j flavor x

/-- The anchored graph limit for the actual finite reference-shell sum. -/
theorem diracParity_finiteShell_graph_limit {V : Type*} [Fintype V] {edges : ℕ}
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ) (G : DiracConnectedIncidence V edges)
    (flavor : Fin edges → Fin 2) :
    let g := fun i => diracReferencePropagator D J (flavor i)
    Summable (fun x : DiracAnchoredPositions G => ‖∏ i, g i (G.increments x i)‖) ∧
    Filter.Tendsto (fun N : ℕ => ∑' x : DiracAnchoredPositions G,
      diracGraphBoxCutoff G N x * ∏ i, g i (G.increments x i)) Filter.atTop
      (nhds (∑' x : DiracAnchoredPositions G, ∏ i, g i (G.increments x i))) := by
  let g := fun i => diracReferencePropagator D J (flavor i)
  have hg (i : Fin edges) : Summable (fun z => ‖g i z‖) :=
    diracParity_finiteShell_absolute_summability D J (flavor i)
  have hsum := diracConnectedGraph_absolute_summability G g hg
  have hlimit := diracConnectedGraph_box_limit G g hg
  exact ⟨hsum, hlimit⟩

end TiltedIsing.Impl.RG
