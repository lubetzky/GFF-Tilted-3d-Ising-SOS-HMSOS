-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Erasure.StepsCount
public import TiltedIsing.Impl.Erasure.StepsSymmetry
public import TiltedIsing.Impl.Models.Basic
import Mathlib.Tactic

/-!
# The Ising erasure fiber weight

This is the finite Boltzmann sum grouped by the value of erasure in
§6.6.1 [`sec:ising-bubbles`]. The source's `W_β` is the unnormalized
weight appearing in Proposition 6.23 [`prop:ising-one-sheet-contours`] (§6.6.1 [`sec:ising-bubbles`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

/-- Finite-volume Ising configurations in a tilted cylinder. -/
abbrev ErasureCylinderConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {σ : Cube → Bool // σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}

/-- Bubble-free interfaces fitting in the same finite tilted cylinder. -/
abbrev ErasureInterface (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {I : ErasureCylinderConfig n Θ₁ Θ₂ M //
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M I.1}

/-- The erasure of a finite-cylinder configuration, regarded as a bubble-free interface
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def erasureInterfaceOfConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M) : ErasureInterface n Θ₁ Θ₂ M := by
  let hcut := TiltedIsing.Impl.Erasure.tree_cut_cochain n Θ₁ Θ₂ M σ
  have hconfig : TiltedIsing.isingErasure n Θ₁ Θ₂ M σ ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    change (∀ c : Cube,
        TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
            (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
          TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c ∧
        TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
            (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
          TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c) ∧
      (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
        TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c = true) ∧
      (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
        TiltedIsing.isingErasure n Θ₁ Θ₂ M σ c = false)
    exact ⟨hcut.2.2.2.2.2.2.1, hcut.2.2.2.2.1, hcut.2.2.2.2.2.1⟩
  exact ⟨⟨TiltedIsing.isingErasure n Θ₁ Θ₂ M σ, hconfig⟩,
    (TiltedIsing.Impl.Erasure.bubble_free_cut n Θ₁ Θ₂ M σ).1⟩

/-- The finite-volume Ising partition function on the tilted cylinder
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def erasurePartitionFunction (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : ℝ := by
  classical
  letI : Fintype (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ σ : ErasureCylinderConfig n Θ₁ Θ₂ M,
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))

/-- The unnormalized marginal weight of an erased interface, grouped over its full erasure
fiber (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def erasureFiberWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) : ℝ := by
  classical
  letI : Fintype (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ σ ∈ Finset.univ.filter
      (fun s : ErasureCylinderConfig n Θ₁ Θ₂ M =>
        erasureInterfaceOfConfig n Θ₁ Θ₂ M s = I),
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))

/-- The correction factor `Ξ_β(I)` from the erasure fiber, with the erased interface area
subtracted from each energy (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def erasureFiberCorrection (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) : ℝ := by
  classical
  letI : Fintype (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ σ ∈ Finset.univ.filter
      (fun s : ErasureCylinderConfig n Θ₁ Θ₂ M =>
        erasureInterfaceOfConfig n Θ₁ Θ₂ M s = I),
    Real.exp (-β * ((TiltedIsing.isingEnergy n σ.1 : ℝ) -
      (TiltedIsing.isingEnergy n I.1.1 : ℝ)))

/-- The sum of all unnormalized erasure-fiber weights over bubble-free interfaces
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def erasureFiberWeightSum (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : ℝ := by
  classical
  letI : Fintype (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ I : ErasureInterface n Θ₁ Θ₂ M, erasureFiberWeight β n Θ₁ Θ₂ M I

/-- Exact marginal weight of erasure: grouping each finite-volume configuration once in its
erasure fiber gives the partition sum over bubble-free interfaces, and factoring out the erased
interface energy gives `W_β(I) = exp(-β A(I)) Ξ_β(I)` (§6.6.1 [`sec:ising-bubbles`]). -/
theorem erasure_fiber_marginal (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    : (erasurePartitionFunction β n Θ₁ Θ₂ M =
        erasureFiberWeightSum β n Θ₁ Θ₂ M) ∧
      ∀ I : ErasureInterface n Θ₁ Θ₂ M,
        erasureFiberWeight β n Θ₁ Θ₂ M I =
          Real.exp (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) *
            erasureFiberCorrection β n Θ₁ Θ₂ M I := by
  classical
  letI : Fintype (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  constructor
  · unfold erasurePartitionFunction erasureFiberWeightSum erasureFiberWeight
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ)
      (g := erasureInterfaceOfConfig n Θ₁ Θ₂ M)
      (fun _ _ => Finset.mem_univ _)
      (fun σ : ErasureCylinderConfig n Θ₁ Θ₂ M =>
        Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ)))]
  · intro I
    unfold erasureFiberWeight erasureFiberCorrection
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    have hexp : -β * (TiltedIsing.isingEnergy n σ.1 : ℝ) =
        (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) +
          (-β * ((TiltedIsing.isingEnergy n σ.1 : ℝ) -
            (TiltedIsing.isingEnergy n I.1.1 : ℝ))) := by
      ring
    rw [hexp, Real.exp_add]

/-- The exact marginal weight of a bubble-free interface is its area Boltzmann factor
times the sum of the relative weights in its erasure fiber. This is the displayed
identity `W_β(I) = exp(-β A(I)) Ξ_β(I)` in §6.6.1 [`sec:ising-bubbles`];
`erasureFiberWeight` is `W_β` and `erasureFiberCorrection` is `Ξ_β`. -/
theorem ising_erasure_weight (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) :
    erasureFiberWeight β n Θ₁ Θ₂ M I =
      Real.exp (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) *
        erasureFiberCorrection β n Θ₁ Θ₂ M I :=
  (erasure_fiber_marginal β n Θ₁ Θ₂ M).2 I

/-!
## Proposition 6.23 [`prop:ising-one-sheet-contours`]

```lean
theorem ising_erasure_weight (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) :
    erasureFiberWeight β n Θ₁ Θ₂ M I =
      Real.exp (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) *
        erasureFiberCorrection β n Θ₁ Θ₂ M I
```

* For each bubble-free interface `I`: the universal parameter `I` is an element of
  `ErasureInterface n Θ₁ Θ₂ M`.
* Unnormalized erased marginal `W_β(I)`: `erasureFiberWeight β n Θ₁ Θ₂ M I` sums the
  Boltzmann weights over the entire fiber of the frozen erasure map.
* Interface area `A(I)`: represented by the disagreeing-bond count
  `TiltedIsing.isingEnergy n I.1.1` on this finite torus carrier.
* Fiber correction `Ξ_β(I)`: `erasureFiberCorrection β n Θ₁ Θ₂ M I` sums the relative
  Boltzmann weights after subtracting the interface energy.

```text
'TiltedIsing.Impl.Ising.ising_erasure_weight' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
-/

end TiltedIsing.Impl.Ising

end
