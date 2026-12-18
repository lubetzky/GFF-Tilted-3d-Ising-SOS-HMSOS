-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffWeightError
public import TiltedIsing.External.RootedPolymerConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Rooted contour partition domination

This is the conditional proof ingredient for
`sec:ising#finite-rooted-partition-function` (§6.6 [`sec:ising`]).
The physical-interface law still has to supply summability of its unperturbed rooted weights;
once supplied, the one-sheet contour result gives the required domination.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RGExternalDraft

/-- The unperturbed excess-energy weight on the physically rooted carrier
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def isingRootedUnperturbedWeight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ :=
  Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) -
    TiltedIsing.Impl.Lozenge.torusArea n Θ₁ Θ₂))

/-- **Conditional helper for `sec:ising#finite-rooted-partition-function`**
(§6.6 [`sec:ising`]).

Verbatim Lean statement:

```lean
theorem ising_finite_rooted_partition_of_unperturbed_summable
    (hP : RootedPolymerConvergenceInput) (n Θ₁ Θ₂ : ℕ+)
    (β₀ : ℝ) (hβ₀ : 0 < β₀)
    (hbase : ∀ β : ℝ, β₀ ≤ β →
      Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        isingRootedUnperturbedWeight β I)) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β : ℝ, β₁ ≤ β →
      Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        isingRootedInfiniteHeightWeight β I) ∧
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        isingRootedInfiniteHeightWeight β I) ≤
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        isingRootedUnperturbedWeight β I
```

Source correspondence:
* The sufficiently large inverse temperature is `β₁ ≤ β`.
* The contour-weighted rooted law is the summand
  `isingRootedInfiniteHeightWeight β I`.
* The comparison law is the unperturbed excess-energy summand
  `isingRootedUnperturbedWeight β I`.
* `hP` supplies the frozen rooted-polymer convergence input used to prove that the
  infinite-height contour correction is nonpositive.
* `hbase` is the unperturbed (`U = 0`) rooted-finiteness conclusion needed from
  `prop:physical-interface-law`.

This helper does not close the source node: `hbase` remains an explicit conditional input under a
distinct name, as required while the physical-interface law is open. -/
theorem ising_finite_rooted_partition_of_unperturbed_summable
    (hP : RootedPolymerConvergenceInput) (n Θ₁ Θ₂ : ℕ+)
    (β₀ : ℝ) (hβ₀ : 0 < β₀)
    (hbase : ∀ β : ℝ, β₀ ≤ β →
      Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        isingRootedUnperturbedWeight β I)) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β : ℝ, β₁ ≤ β →
      Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        isingRootedInfiniteHeightWeight β I) ∧
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        isingRootedInfiniteHeightWeight β I) ≤
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        isingRootedUnperturbedWeight β I := by
  obtain ⟨βU, hβU, hpotential⟩ := physicalRootClusterPotential_nonpos hP
  let β₁ := max β₀ βU
  refine ⟨β₁, lt_of_lt_of_le hβ₀ (le_max_left _ _), ?_⟩
  intro β hβ
  have hβbase : β₀ ≤ β := le_trans (le_max_left _ _) hβ
  have hβpotential : βU ≤ β := le_trans (le_max_right _ _) hβ
  have hbaseβ := hbase β hβbase
  have hpotentialβ (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :=
    hpotential β hβpotential I
  let f : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ :=
    fun I => isingRootedInfiniteHeightWeight β I
  let g : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ :=
    fun I => isingRootedUnperturbedWeight β I
  have hnonneg : ∀ I, 0 ≤ f I := by
    intro I
    dsimp [f, isingRootedInfiniteHeightWeight]
    exact (Real.exp_pos _).le
  have hle : ∀ I, f I ≤ g I := by
    intro I
    dsimp [f, g, isingRootedInfiniteHeightWeight,
      isingRootedUnperturbedWeight]
    apply Real.exp_le_exp.mpr
    linarith [hpotentialβ I]
  have hsum : Summable f := Summable.of_nonneg_of_le hnonneg hle hbaseβ
  refine ⟨?_, ?_⟩
  · simpa [f] using hsum
  · calc
      (∑' I, isingRootedInfiniteHeightWeight β I) = ∑' I, f I := by
        rfl
      _ ≤ ∑' I, g I := hsum.tsum_le_tsum hle hbaseβ
      _ = ∑' I, isingRootedUnperturbedWeight β I := by rfl

end TiltedIsing.Impl.Ising

end
