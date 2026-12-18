-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PhysicalSosExcess
public import TiltedIsing.Impl.Models.Summability

/-! # The physical SOS carrier and its finite Gibbs weights.
The carrier has both winding
identities and no monotonicity restriction.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
noncomputable section

/-- Physical SOS heights rooted at the origin. -/
abbrev PhysicalSosRoot (n Θ₁ Θ₂ : ℕ+) := ↥(TiltedIsing.sosHeights n Θ₁ Θ₂)

/-- The excess-energy weight of a rooted physical SOS height. -/
def physicalSosAtomWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (S : PhysicalSosRoot n Θ₁ Θ₂) : ℝ :=
  Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ S.1 : ℝ))

/-- The physical SOS partition function with excess energy. -/
def physicalSosAtomPartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : ℝ :=
  ∑' S, physicalSosAtomWeight β n Θ₁ Θ₂ S

/-- Rooted SOS summability holds for every positive inverse temperature,
without any large-temperature threshold. -/
theorem physicalSos_partition_summable (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalSosAtomWeight β n Θ₁ Θ₂) := by
  have hs := (TiltedIsing.sosBoltzmann_summable β hβ n Θ₁ Θ₂).mul_left
    (Real.exp (β * (((n : ℕ) : ℝ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ)))))
  apply hs.congr
  intro S
  have he := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ S.1
  have heR : (physicalHmsosExcessEnergy n Θ₁ Θ₂ S.1 : ℝ) +
      ((n : ℕ) : ℝ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) = (TiltedIsing.sosEnergy n S.1 : ℝ) := by
    exact_mod_cast he
  rw [← Real.exp_add]
  unfold physicalSosAtomWeight
  congr 1
  rw [← heR]
  ring

/-- The partition is strictly positive as well as finite. -/
theorem physicalSos_partition_pos (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    0 < physicalSosAtomPartition β n Θ₁ Θ₂ := by
  obtain ⟨S, hS⟩ := TiltedIsing.sosHeights_nonempty n Θ₁ Θ₂
  exact lt_of_lt_of_le (Real.exp_pos _)
    ((physicalSos_partition_summable β hβ n Θ₁ Θ₂).le_tsum ⟨S,hS⟩
      (fun T _ => (Real.exp_pos _).le))

/-- The excess-energy physical law. -/
def physicalSosLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Measure (ℤ × ℤ → ℤ) :=
  TiltedIsing.gibbsLaw (TiltedIsing.sosHeights n Θ₁ Θ₂)
    (fun S => (physicalHmsosExcessEnergy n Θ₁ Θ₂ S : ℝ)) id β

/-- The physical SOS law is a probability measure for every β > 0. -/
theorem physicalSosLaw_isProbabilityMeasure (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    IsProbabilityMeasure (physicalSosLaw β n Θ₁ Θ₂) := by
  exact TiltedIsing.gibbsLaw_isProbabilityMeasure_of_summable _ _ id β
    (physicalSos_partition_summable β hβ n Θ₁ Θ₂)
    (TiltedIsing.sosHeights_nonempty n Θ₁ Θ₂)

private theorem sum_range_shift_neg (f : ℤ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) - 1)) =
      (∑ i ∈ Finset.range n, f (i : ℤ)) + f (-1) - f ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [Nat.cast_succ]
      ring_nf

private theorem sum_range_periodic_neg (f : ℤ → ℤ) (n : ℕ)
    (hperiod : ∀ x, f (x + (n : ℤ)) = f x) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) - 1)) =
      ∑ i ∈ Finset.range n, f (i : ℤ) := by
  have hshift := sum_range_shift_neg f n
  have hend : f (-1) = f ((n : ℤ) - 1) := by
    calc
      f (-1) = f (-1 + (n : ℤ)) := (hperiod (-1)).symm
      _ = f ((n : ℤ) - 1) := by congr 1 <;> omega
  rw [hend] at hshift
  linarith

private theorem sum_range_periodic_pos (f : ℤ → ℤ) (n : ℕ)
    (hperiod : ∀ x, f (x + (n : ℤ)) = f x) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) + 1)) =
      ∑ i ∈ Finset.range n, f (i : ℤ) := by
  have hshift := sum_range_periodic_neg (fun x => f (x + 1)) n (by
    intro x
    have h := hperiod (x + 1)
    convert h using 1 <;> congr 1 <;> omega)
  have hshift' :
      (∑ i ∈ Finset.range n, f (i : ℤ)) =
        ∑ i ∈ Finset.range n, f ((i : ℤ) + 1) := by
    simpa using hshift
  exact hshift'.symm

private theorem sum_range_periodic_shift (f : ℤ → ℤ) (n : ℕ)
    (hperiod : ∀ x, f (x + (n : ℤ)) = f x) (k : ℤ) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) - k)) =
      ∑ i ∈ Finset.range n, f (i : ℤ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hperiod' (x : ℤ) : f (x + (n : ℤ) - (k : ℤ)) = f (x - (k : ℤ)) := by
        convert hperiod (x - (k : ℤ)) using 1 <;> congr 1 <;> omega
      have hstep := sum_range_periodic_neg (fun x => f (x - (k : ℤ))) n hperiod'
      calc
        (∑ i ∈ Finset.range n, f ((i : ℤ) - ((k : ℤ) + 1))) =
            ∑ i ∈ Finset.range n, f (((i : ℤ) - 1) - (k : ℤ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              congr 1 <;> omega
        _ = ∑ i ∈ Finset.range n, f ((i : ℤ) - (k : ℤ)) := hstep
        _ = ∑ i ∈ Finset.range n, f (i : ℤ) := ih
  | pred k ih =>
      have hperiod' (x : ℤ) : f (x + (n : ℤ) + (k : ℤ)) = f (x + (k : ℤ)) := by
        convert hperiod (x + (k : ℤ)) using 1 <;> congr 1 <;> omega
      have hstep := sum_range_periodic_pos (fun x => f (x + (k : ℤ))) n hperiod'
      calc
        (∑ i ∈ Finset.range n, f ((i : ℤ) - (-(k : ℤ) - 1))) =
            ∑ i ∈ Finset.range n, f (((i : ℤ) + 1) + (k : ℤ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              congr 1 <;> omega
        _ = ∑ i ∈ Finset.range n, f ((i : ℤ) + (k : ℤ)) := hstep
        _ = ∑ i ∈ Finset.range n, f (i : ℤ) := by
              simpa using ih

private theorem sum_double_periodic_shift (f : ℤ × ℤ → ℤ) (n : ℕ)
    (hperiod₁ : ∀ x, f (x.1 + (n : ℤ), x.2) = f x)
    (hperiod₂ : ∀ x, f (x.1, x.2 + (n : ℤ)) = f x) (k l : ℤ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      f ((i : ℤ) - k, (j : ℤ) - l)) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) := by
  let g : ℤ → ℤ := fun x =>
    ∑ j ∈ Finset.range n, f (x, (j : ℤ) - l)
  have hg (x : ℤ) : g (x + (n : ℤ)) = g x := by
    dsimp [g]
    apply Finset.sum_congr rfl
    intro j hj
    exact hperiod₁ (x, (j : ℤ) - l)
  have hx := sum_range_periodic_shift g n hg k
  have hy :
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        f ((i : ℤ), (j : ℤ) - l)) =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact sum_range_periodic_shift (fun y => f ((i : ℤ), y)) n
      (fun y => hperiod₂ ((i : ℤ), y)) l
  calc
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      f ((i : ℤ) - k, (j : ℤ) - l)) =
        ∑ i ∈ Finset.range n, g ((i : ℤ) - k) := rfl
    _ = ∑ i ∈ Finset.range n, g (i : ℤ) := hx
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        f ((i : ℤ), (j : ℤ) - l) := rfl
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) := hy

private def physicalSosEnergyDensity (H : ℤ × ℤ → ℤ) (x : ℤ × ℤ) : ℤ :=
  |H (x.1 + 1, x.2) - H x| + |H (x.1, x.2 + 1) - H x|

private theorem physicalSosEnergyDensity_period₁ (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂)
    (x : ℤ × ℤ) :
    physicalSosEnergyDensity H (x.1 + (n : ℕ), x.2) =
      physicalSosEnergyDensity H x := by
  have hperiod := hH
  let N : ℤ := (n : ℕ)
  let A : ℤ := (Θ₁ : ℕ)
  have h0 := (hperiod x).1
  have h1 := (hperiod (x.1 + 1, x.2)).1
  have h2 := (hperiod (x.1, x.2 + 1)).1
  have h1' : H (x.1 + N + 1, x.2) = H (x.1 + 1, x.2) - A := by
    convert h1 using 1 <;> congr 2 <;> ring
  have h0' : H (x.1 + N, x.2) = H x - A := by simpa [N, A] using h0
  have h2' : H (x.1 + N, x.2 + 1) = H (x.1, x.2 + 1) - A := by
    simpa [N, A] using h2
  unfold physicalSosEnergyDensity
  rw [h1', h0', h2']
  congr 1 <;> ring

private theorem physicalSosEnergyDensity_period₂ (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂)
    (x : ℤ × ℤ) :
    physicalSosEnergyDensity H (x.1, x.2 + (n : ℕ)) =
      physicalSosEnergyDensity H x := by
  have hperiod := hH
  let N : ℤ := (n : ℕ)
  let B : ℤ := (Θ₂ : ℕ)
  have h0 := (hperiod x).2
  have h1 := (hperiod (x.1 + 1, x.2)).2
  have h2 := (hperiod (x.1, x.2 + 1)).2
  have h0' : H (x.1, x.2 + N) = H x - B := by simpa [N, B] using h0
  have h1' : H (x.1 + 1, x.2 + N) = H (x.1 + 1, x.2) - B := by
    simpa [N, B] using h1
  have h2' : H (x.1, x.2 + N + 1) = H (x.1, x.2 + 1) - B := by
    convert h2 using 1 <;> congr 2 <;> ring
  unfold physicalSosEnergyDensity
  rw [h1', h0', h2']
  congr 1 <;> ring

private theorem physicalSosEnergyDensity_translate (v : ℤ × ℤ × ℤ)
    (H : ℤ × ℤ → ℤ) (x : ℤ × ℤ) :
    physicalSosEnergyDensity (physicalHmsosTranslate v H) x =
      physicalSosEnergyDensity H (x.1 - v.1, x.2 - v.2.1) := by
  rcases x with ⟨x, y⟩
  have hx : (x + 1 - v.1, y - v.2.1) = (x - v.1 + 1, y - v.2.1) := by
    congr 2 <;> ring
  have hy : (x - v.1, y + 1 - v.2.1) = (x - v.1, y - v.2.1 + 1) := by
    congr 2 <;> ring
  unfold physicalSosEnergyDensity physicalHmsosTranslate
  rw [hx, hy]
  congr 1 <;> congr 1 <;> ring

/-- The physical excess energy is invariant under the source lattice translations. -/
theorem physicalSosExcessEnergy_translate (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂)
    (v : ℤ × ℤ × ℤ) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ (physicalHmsosTranslate v H) =
      physicalHmsosExcessEnergy n Θ₁ Θ₂ H := by
  let density := physicalSosEnergyDensity H
  have hperiod₁ (x : ℤ × ℤ) : density (x.1 + (n : ℕ), x.2) = density x :=
    physicalSosEnergyDensity_period₁ n Θ₁ Θ₂ H hH x
  have hperiod₂ (x : ℤ × ℤ) : density (x.1, x.2 + (n : ℕ)) = density x :=
    physicalSosEnergyDensity_period₂ n Θ₁ Θ₂ H hH x
  have hsum := sum_double_periodic_shift density (n : ℕ) hperiod₁ hperiod₂ v.1 v.2.1
  have htranslate :
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        physicalSosEnergyDensity (physicalHmsosTranslate v H) (i, j)) =
        ∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          density ((i : ℤ) - v.1, (j : ℤ) - v.2.1) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact physicalSosEnergyDensity_translate v H (i, j)
  unfold physicalHmsosExcessEnergy
  change
    (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      physicalSosEnergyDensity (physicalHmsosTranslate v H) (i, j)) -
        ((n : ℕ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ) =
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        density (i, j)) - ((n : ℕ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ)
  rw [htranslate, hsum]

end
end TiltedIsing.Impl.Transfer
