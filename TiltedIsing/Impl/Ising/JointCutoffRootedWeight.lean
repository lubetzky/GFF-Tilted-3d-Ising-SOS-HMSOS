-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.OneSheetProposition
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBand
public import TiltedIsing.Impl.Interface.FiberPartition
import Mathlib

/-!
# Rooted one-sheet weights in a finite cylinder

The K=1 part of the rooted weight in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. The finite one-sheet fiber partition function is summed over
the actual allowed vertical translates of a physically rooted interface.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris

/-- The allowed shifts are a finite subtype, by the finite interval bound. -/
noncomputable instance physicalInterfaceBandShiftsFintype {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (N : ℕ) :
    Fintype (PhysicalInterfaceBandShifts I N) :=
  (physicalInterfaceBandShifts_finite I N).fintype

/-- Fitting shifts form an integer interval, possibly the empty interval. This is the
convexity clause used in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]; it follows directly from the two slab inequalities. -/
theorem interfaceFitsBand_between {n Θ₁ Θ₂ : ℕ+}
    (σ : Cube → Bool) (N : ℕ) {a b c : ℤ}
    (ha : InterfaceFitsBand n Θ₁ Θ₂ σ N a)
    (hc : InterfaceFitsBand n Θ₁ Θ₂ σ N c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    InterfaceFitsBand n Θ₁ Θ₂ σ N b := by
  constructor
  · intro x hx
    have h := hc.1 x hx
    have hbc' : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
    change interfaceTiltedHeight n Θ₁ Θ₂ x + (b : ℝ) ≤ (N : ℝ)
    linarith
  · intro x hx
    have h := ha.2 x hx
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    change -(N : ℝ) ≤ interfaceTiltedHeight n Θ₁ Θ₂ x + (b : ℝ)
    linarith

/-- The actual set of fitting integer shifts has the source's interval form. -/
theorem physicalInterfaceBandShifts_isInterval {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (N : ℕ) :
    ∃ lo hi : ℤ,
      ∀ k : ℤ, InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N k ↔ lo ≤ k ∧ k ≤ hi := by
  classical
  let S : Finset ℤ := (physicalInterfaceBandShifts_finite I N).toFinset
  have hmem (k : ℤ) : k ∈ S ↔ InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N k := by
    simp [S]
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := Finset.min'_mem S hne
    have hhi : hi ∈ S := Finset.max'_mem S hne
    refine ⟨lo, hi, ?_⟩
    intro k
    constructor
    · intro hk
      have hk' : k ∈ S := (hmem k).mpr hk
      exact ⟨Finset.min'_le S k hk', Finset.le_max' S k hk'⟩
    · intro hk
      have hleft : lo ≤ k := hk.1
      have hright : k ≤ hi := hk.2
      have hLoFit : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N lo := (hmem lo).mp hlo
      have hHiFit : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N hi := (hmem hi).mp hhi
      exact interfaceFitsBand_between I.1.1 N hLoFit hHiFit hleft hright
  · refine ⟨0, -1, ?_⟩
    intro k
    constructor
    · intro hfit
      have hkS : k ∈ S := (hmem k).mpr hfit
      exact False.elim (hne ⟨k, hkS⟩)
    · intro hk
      exfalso
      omega

/-- Regard a physical finite-band interface as the identical erasure interface carrier. -/
@[expose] def physicalBandErasureInterface {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ N) : ErasureInterface n Θ₁ Θ₂ N := J

/-- The finite rooted K=1 mass after cancelling the common factors
`2N Z⁰_Λ e^{-βN₀}`. The translate sum is over actual finite-cylinder
representatives; the one-sheet factor is the partition function on the fiber
with exactly one end-separating component. See the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
@[expose] noncomputable def isingRootedOneSheetCutoffWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (N : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ := by
  classical
  exact (∑ k : PhysicalInterfaceBandShifts I N,
      Real.exp (-β * ((TiltedIsing.isingEnergy n
          (physicalInterfaceBandOfShift I k).1.1 : ℝ) - torusArea n Θ₁ Θ₂)) *
        (oneSheetErasurePartitionFunction β n Θ₁ Θ₂ (N : ℕ)
          (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) /
         closedContourPartitionFunction n Θ₁ Θ₂ (N : ℕ) β)) /
    (2 * ((N : ℕ) : ℝ))

/-- **Statement — `prop:ising-joint-cutoff#rooted-weight`**
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Verbatim Lean statement:

```lean
theorem prop_ising_joint_cutoff_rooted_weight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (N : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N I =
      (Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂)) /
        (2 * ((N : ℕ) : ℝ))) *
        ∑ k : PhysicalInterfaceBandShifts I N,
          Real.exp (oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ (N : ℕ)
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)))
```

Source correspondence:
* `Condition first on K=1`: `oneSheetErasurePartitionFunction` sums only the
  configurations whose end-separating count is one.
* `For every rooted bubble-free interface`: `I : PhysicalInterfaceRoot n Θ₁ Θ₂`.
* `The allowed vertical translates fitting the band`: `k : PhysicalInterfaceBandShifts I N`.
* `e^{-βE(I)}`: the exponential of the frozen disagreement-bond energy minus
  `torusArea` in the outer factor.
* `Ξ⁽¹⁾_{β,Λ}(I+k)/Z⁰_Λ`: the ratio of `oneSheetErasurePartitionFunction` to
  `closedContourPartitionFunction` in the definition of the finite rooted mass.
* `e^{U_{β,Λ}(I+k)}`: the right-hand finite potential factor, by the definition
  of `oneSheetNormalizedLogCorrection`.
* `2N`: the normalization in the common factor canceled in the source.

`N : ℕ+` supplies positivity of the source height cutoff; the source uses
`N=M_n=ceil(exp(n^2))`. -/
theorem prop_ising_joint_cutoff_rooted_weight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (N : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N I =
      (Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂)) /
        (2 * ((N : ℕ) : ℝ))) *
        ∑ k : PhysicalInterfaceBandShifts I N,
          Real.exp (oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ (N : ℕ)
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k))) := by
  classical
  unfold isingRootedOneSheetCutoffWeight
  rw [Finset.sum_div]
  calc
    (∑ k : PhysicalInterfaceBandShifts I N,
        (Real.exp (-β * ((TiltedIsing.isingEnergy n
            (physicalInterfaceBandOfShift I k).1.1 : ℝ) - torusArea n Θ₁ Θ₂)) *
          (oneSheetErasurePartitionFunction β n Θ₁ Θ₂ (N : ℕ)
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) /
           closedContourPartitionFunction n Θ₁ Θ₂ (N : ℕ) β)) /
          (2 * ((N : ℕ) : ℝ))) =
      ∑ k : PhysicalInterfaceBandShifts I N,
        ((Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂)) /
            (2 * ((N : ℕ) : ℝ))) *
          Real.exp (oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ (N : ℕ)
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)))) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hArea : TiltedIsing.isingEnergy n
          (physicalInterfaceBandOfShift I k).1.1 =
          TiltedIsing.isingEnergy n I.1.1 := by
        rw [physicalInterfaceBandOfShift_val]
        exact physicalInterface_area_vertical n I.1.1 k.1
      have hZ : 0 < closedContourPartitionFunction n Θ₁ Θ₂ (N : ℕ) β :=
        closedContourPartitionFunction_pos β n Θ₁ Θ₂ (N : ℕ)
      have hXi : 0 < oneSheetErasurePartitionFunction β n Θ₁ Θ₂ (N : ℕ)
          (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) :=
        oneSheetErasurePartitionFunction_pos β n Θ₁ Θ₂ (N : ℕ) _
      have hlog : oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ (N : ℕ)
          (physicalBandErasureInterface (physicalInterfaceBandOfShift I k)) =
          Real.log (oneSheetErasurePartitionFunction β n Θ₁ Θ₂ (N : ℕ)
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k))) -
            Real.log (closedContourPartitionFunction n Θ₁ Θ₂ (N : ℕ) β) := rfl
      rw [hArea, hlog, Real.exp_sub, Real.exp_log hXi, Real.exp_log hZ]
      ring
    _ = (Real.exp (-β * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂)) /
          (2 * ((N : ℕ) : ℝ))) *
        ∑ k : PhysicalInterfaceBandShifts I N,
          Real.exp (oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ (N : ℕ)
            (physicalBandErasureInterface (physicalInterfaceBandOfShift I k))) := by
      rw [Finset.mul_sum]

end TiltedIsing.Impl.Ising

end
