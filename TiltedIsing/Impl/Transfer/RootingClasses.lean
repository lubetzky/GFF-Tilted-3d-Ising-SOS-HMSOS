-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.PNat.Basic
public import TiltedIsing.Impl.Transfer.HmsosPeriods

import TiltedIsing.Impl.Models.Summability

/-!
# Periodic SOS height classes

The source class `F_Γ` is defined.
-/

@[expose] public section

open MeasureTheory

namespace TiltedIsing.Impl.Transfer

/-- The source class `F_Γ`: integer SOS heights satisfying the two physical period identities,
without a monotonicity condition. -/
def fGamma (n Θ₁ Θ₂ : ℕ+) : Set (ℤ × ℤ → ℤ) :=
  {S | ∀ x : ℤ × ℤ,
    S (x.1 + ((n : ℕ) : ℤ), x.2) = S x - ((Θ₁ : ℕ) : ℤ) ∧
    S (x.1, x.2 + ((n : ℕ) : ℤ)) = S x - ((Θ₂ : ℕ) : ℤ)}

/-- Descriptive alias for `F_Γ`. -/
abbrev sosHeightsWithPeriods := fGamma

/-- The physical periodic HMSOS class: the unrooted period class `F_Γ` restricted by the
nonincreasing second-coordinate condition (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosRootingClass (n Θ₁ Θ₂ : ℕ+) : Set (ℤ × ℤ → ℤ) :=
  {H | H ∈ fGamma n Θ₁ Θ₂ ∧ ∀ x : ℤ × ℤ, H (x.1, x.2 + 1) ≤ H x}

/-- The cell `Q_n = {0, …, n - 1}²` used for physical energy and volume sums
(§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosCell (n : ℕ+) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ) ×ˢ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ)

/-- The two forward gradients of a physical HMSOS height (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosGradient (H : ℤ × ℤ → ℤ) (i : Fin 2) (z : ℤ × ℤ) : ℤ :=
  if i = 0 then H (z.1 + 1, z.2) - H z else H (z.1, z.2 + 1) - H z

/-- The excess energy above the minimal vertical-plaquette count
(§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosExcessEnergy (n Θ₁ Θ₂ : ℕ+) (H : ℤ × ℤ → ℤ) : ℤ :=
  (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      (|physicalHmsosGradient H 0 (i, j)| +
        |physicalHmsosGradient H 1 (i, j)|)) -
    (((n : ℕ) : ℤ) * (((Θ₁ : ℕ) : ℤ) + ((Θ₂ : ℕ) : ℤ)))

/-- Positive part of an integer gradient, used in the second excess-energy formula
(§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosPositivePart (z : ℤ) : ℤ := max z 0

/-- The root convention for physical HMSOS configurations (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosRootedHeights (n Θ₁ Θ₂ : ℕ+) : Set (ℤ × ℤ → ℤ) :=
  {H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ | H (0, 0) = 0}

/-- The physical Gibbs law on rooted heights, with the excess energy in the weight
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def physicalHmsosLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure (ℤ × ℤ → ℤ) :=
  TiltedIsing.gibbsLaw (physicalHmsosRootedHeights n Θ₁ Θ₂)
    (fun H => (physicalHmsosExcessEnergy n Θ₁ Θ₂ H : ℝ)) id β

/-- The source translation action on physical HMSOS heights
(§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosTranslate (v : ℤ × ℤ × ℤ) (H : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  fun x => H (x.1 - v.1, x.2 - v.2.1) + v.2.2

/-- The diagonal translation vector `d = (1,1,1)` (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosDiagonal : ℤ × ℤ × ℤ := (1, 1, 1)

/-- The height volume `V(H) = ∑_{z ∈ Q_n} H(z)` (§6.2.3 [`sec:hmsos-rooting`]).
The natural-range presentation enumerates the same integer cell `Q_n`. -/
def physicalHmsosVolume (n : ℕ+) (H : ℤ × ℤ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ), H (i, j)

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

private theorem sum_range_gradient (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring_nf

private theorem physicalHmsosGradientEnergy_eq_sosEnergy (n : ℕ+)
    (H : ℤ × ℤ → ℤ) :
    (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      (|physicalHmsosGradient H 0 (i, j)| +
        |physicalHmsosGradient H 1 (i, j)|)) = TiltedIsing.sosEnergy n H := by
  classical
  have hi : Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ) =
      (Finset.range (n : ℕ)).map Nat.castEmbedding := by
    rw [Int.Ico_eq_finset_map]
    ext x
    simp [Function.Embedding.trans_apply]
  unfold TiltedIsing.sosEnergy
  rw [Finset.sum_product, hi]
  simp only [Finset.sum_map]
  simp [physicalHmsosGradient]

/-- The excess energy has the displayed absolute-gradient expression and the
`2∑(∇₁H)₊` form of the source (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosExcessEnergy_eq_twice_positive (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ H =
      2 * (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        physicalHmsosPositivePart (physicalHmsosGradient H 0 (i, j))) := by
  rcases hH with ⟨hperiod, hmono⟩
  have hdx :
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        physicalHmsosGradient H 0 (i, j)) =
        -((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
    change (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      (H ((i : ℤ) + 1, (j : ℤ)) - H (i, j))) = _
    let f : ℕ → ℤ := fun i => ∑ j ∈ Finset.range (n : ℕ), H (i, j)
    have hsum :
        (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          (H ((i : ℤ) + 1, (j : ℤ)) - H (i, j))) =
          ∑ i ∈ Finset.range (n : ℕ), (f (i + 1) - f i) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [f]
      rw [Finset.sum_sub_distrib]
    rw [hsum, sum_range_gradient]
    have htop : f (n : ℕ) = f 0 - ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
      dsimp [f]
      calc
        (∑ j ∈ Finset.range (n : ℕ), H (((n : ℕ) : ℤ), (j : ℤ))) =
            ∑ j ∈ Finset.range (n : ℕ),
              (H (0, (j : ℤ)) - ((Θ₁ : ℕ) : ℤ)) := by
                apply Finset.sum_congr rfl
                intro j hj
                have hp := hperiod (0, (j : ℤ))
                simpa using hp.1
        _ = (∑ j ∈ Finset.range (n : ℕ), H (0, (j : ℤ))) -
            ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
              rw [Finset.sum_sub_distrib]
              simp [Finset.sum_const, Finset.card_range]
    linarith
  have hdy :
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        physicalHmsosGradient H 1 (i, j)) =
        -((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
    change (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      (H ((i : ℤ), ((j : ℤ) + 1)) - H ((i : ℤ), (j : ℤ)))) = _
    have hrow (i : ℕ) :
        (Finset.range (n : ℕ)).sum (fun j : ℕ =>
          H (Prod.mk (i : ℤ) ((j : ℤ) + 1)) - H (Prod.mk (i : ℤ) (j : ℤ))) =
            -((Θ₂ : ℕ) : ℤ) := by
      let f : ℕ → ℤ := fun j => H ((i : ℤ), (j : ℤ))
      change (Finset.range (n : ℕ)).sum (fun j : ℕ => f (j + 1) - f j) = _
      rw [sum_range_gradient]
      have hp := hperiod ((i : ℤ), 0)
      simp only [zero_add] at hp
      dsimp [f]
      rw [hp.2]
      ring
    calc
      (Finset.range (n : ℕ)).sum (fun i : ℕ =>
          (Finset.range (n : ℕ)).sum (fun j : ℕ =>
            H (Prod.mk (i : ℤ) ((j : ℤ) + 1)) - H (Prod.mk (i : ℤ) (j : ℤ)))) =
          ∑ i ∈ Finset.range (n : ℕ), -((Θ₂ : ℕ) : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hrow i
      _ = -((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
            simp [Finset.sum_const, Finset.card_range]
  have hterm (i j : ℕ) :
      (|physicalHmsosGradient H 0 (i, j)| +
        |physicalHmsosGradient H 1 (i, j)|) =
        (2 * physicalHmsosPositivePart (physicalHmsosGradient H 0 (i, j)) -
          physicalHmsosGradient H 0 (i, j)) -
          physicalHmsosGradient H 1 (i, j) := by
    have hmono' : physicalHmsosGradient H 1 (i, j) ≤ 0 := by
      have hm := hmono ((i : ℤ), (j : ℤ))
      simpa [physicalHmsosGradient] using sub_nonpos.mpr hm
    have habs (z : ℤ) : |z| = 2 * max z 0 - z := by
      by_cases hz : 0 ≤ z
      · rw [abs_of_nonneg hz, max_eq_left hz]
        ring
      · have hz' : z < 0 := by omega
        rw [abs_of_neg hz', max_eq_right (le_of_lt hz')]
        ring
    rw [habs, abs_of_nonpos hmono']
    simp only [physicalHmsosPositivePart]
    ring
  have hterms :
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        (|physicalHmsosGradient H 0 (i, j)| +
          |physicalHmsosGradient H 1 (i, j)|)) =
        (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          ((2 * physicalHmsosPositivePart (physicalHmsosGradient H 0 (i, j)) -
              physicalHmsosGradient H 0 (i, j)) -
            physicalHmsosGradient H 1 (i, j))) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact hterm i j
  rw [physicalHmsosExcessEnergy, hterms]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hdx, hdy]
  simp [physicalHmsosPositivePart]
  ring

/-- Adding the minimal vertical-plaquette count recovers the frozen SOS energy. -/
theorem physicalHmsosExcessEnergy_add_base (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ H +
        ((n : ℕ) : ℤ) * (((Θ₁ : ℕ) : ℤ) + ((Θ₂ : ℕ) : ℤ)) =
      TiltedIsing.sosEnergy n H := by
  simp [physicalHmsosExcessEnergy, physicalHmsosGradientEnergy_eq_sosEnergy]

private def physicalHmsosEnergyDensity (H : ℤ × ℤ → ℤ) (x : ℤ × ℤ) : ℤ :=
  |H (x.1 + 1, x.2) - H x| + |H (x.1, x.2 + 1) - H x|

private theorem physicalHmsosEnergyDensity_period₁ (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (x : ℤ × ℤ) :
    physicalHmsosEnergyDensity H (x.1 + (n : ℕ), x.2) =
      physicalHmsosEnergyDensity H x := by
  rcases hH with ⟨hperiod, _⟩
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
  unfold physicalHmsosEnergyDensity
  rw [h1', h0', h2']
  congr 1 <;> ring

private theorem physicalHmsosEnergyDensity_period₂ (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (x : ℤ × ℤ) :
    physicalHmsosEnergyDensity H (x.1, x.2 + (n : ℕ)) =
      physicalHmsosEnergyDensity H x := by
  rcases hH with ⟨hperiod, _⟩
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
  unfold physicalHmsosEnergyDensity
  rw [h1', h0', h2']
  congr 1 <;> ring

private theorem physicalHmsosEnergyDensity_translate (v : ℤ × ℤ × ℤ)
    (H : ℤ × ℤ → ℤ) (x : ℤ × ℤ) :
    physicalHmsosEnergyDensity (physicalHmsosTranslate v H) x =
      physicalHmsosEnergyDensity H (x.1 - v.1, x.2 - v.2.1) := by
  rcases x with ⟨x, y⟩
  have hx : (x + 1 - v.1, y - v.2.1) = (x - v.1 + 1, y - v.2.1) := by
    congr 2 <;> ring
  have hy : (x - v.1, y + 1 - v.2.1) = (x - v.1, y - v.2.1 + 1) := by
    congr 2 <;> ring
  unfold physicalHmsosEnergyDensity physicalHmsosTranslate
  rw [hx, hy]
  congr 1 <;> congr 1 <;> ring

/-- The physical excess energy is invariant under the source lattice translations
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosExcessEnergy_translate (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (v : ℤ × ℤ × ℤ) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ (physicalHmsosTranslate v H) =
      physicalHmsosExcessEnergy n Θ₁ Θ₂ H := by
  let density := physicalHmsosEnergyDensity H
  have hperiod₁ (x : ℤ × ℤ) : density (x.1 + (n : ℕ), x.2) = density x :=
    physicalHmsosEnergyDensity_period₁ n Θ₁ Θ₂ H hH x
  have hperiod₂ (x : ℤ × ℤ) : density (x.1, x.2 + (n : ℕ)) = density x :=
    physicalHmsosEnergyDensity_period₂ n Θ₁ Θ₂ H hH x
  have hsum := sum_double_periodic_shift density (n : ℕ) hperiod₁ hperiod₂ v.1 v.2.1
  have htranslate :
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        physicalHmsosEnergyDensity (physicalHmsosTranslate v H) (i, j)) =
        ∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          density ((i : ℤ) - v.1, (j : ℤ) - v.2.1) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact physicalHmsosEnergyDensity_translate v H (i, j)
  unfold physicalHmsosExcessEnergy
  change
    (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      physicalHmsosEnergyDensity (physicalHmsosTranslate v H) (i, j)) -
        ((n : ℕ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ) =
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        density (i, j)) - ((n : ℕ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ)
  rw [htranslate, hsum]

private theorem physicalHmsosRootingClass_eq_periods_aux (n Θ₁ Θ₂ : ℕ+) :
    physicalHmsosRootingClass n Θ₁ Θ₂ = physicalHmsosHeights n Θ₁ Θ₂ := by
  ext H
  constructor
  · rintro ⟨hperiod, hmono⟩ x
    exact ⟨(hperiod x).1, (hperiod x).2, hmono x⟩
  · intro hH
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨(hH x).1, (hH x).2.1⟩
    · intro x
      exact (hH x).2.2

private theorem physicalHmsosRootedHeights_eq_frozen_aux (n Θ₁ Θ₂ : ℕ+) :
    physicalHmsosRootedHeights n Θ₁ Θ₂ =
      {h | h ∈ TiltedIsing.sosHeights n Θ₁ Θ₂ ∧
        ∀ x : ℤ × ℤ, h (x.1, x.2 + 1) ≤ h x} := by
  ext H
  change (H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ ∧ H (0, 0) = 0) ↔ _
  rw [physicalHmsosRootingClass_eq_periods_aux]
  constructor
  · rintro ⟨hH, hroot⟩
    have hnorm := (physical_hmsos_periods n Θ₁ Θ₂ H).mp hH
    simpa [hroot] using hnorm
  · rintro ⟨hH, hmono⟩
    have hroot : H (0, 0) = 0 := hH.1
    refine ⟨?_, hroot⟩
    have hnorm : (fun x : ℤ × ℤ => H x - H (0, 0)) ∈
        {h | h ∈ TiltedIsing.sosHeights n Θ₁ Θ₂ ∧
          ∀ x : ℤ × ℤ, h (x.1, x.2 + 1) ≤ h x} := by
      simpa [hroot] using (show H ∈ TiltedIsing.sosHeights n Θ₁ Θ₂ ∧
        ∀ x : ℤ × ℤ, H (x.1, x.2 + 1) ≤ H x from ⟨hH, hmono⟩)
    have hphys := (physical_hmsos_periods n Θ₁ Θ₂ H).mpr hnorm
    simpa [hroot] using hphys

/-- The physical rooted partition sum is finite at positive inverse temperature
(§6.2.3 [`sec:hmsos-rooting`]). -/
private theorem physicalHmsos_partition_summable (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) :
    Summable (fun H : {H : ℤ × ℤ → ℤ // H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂} =>
      Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ))) := by
  let frozenSet : Set (ℤ × ℤ → ℤ) :=
    {h | h ∈ TiltedIsing.sosHeights n Θ₁ Θ₂ ∧
      ∀ x : ℤ × ℤ, h (x.1, x.2 + 1) ≤ h x}
  let toFrozen :
      {H : ℤ × ℤ → ℤ // H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂} →
        {h : ℤ × ℤ → ℤ // h ∈ frozenSet} := fun H =>
    ⟨H.1, by
      change H.1 ∈ {h | h ∈ TiltedIsing.sosHeights n Θ₁ Θ₂ ∧
        ∀ x : ℤ × ℤ, h (x.1, x.2 + 1) ≤ h x}
      rw [← physicalHmsosRootedHeights_eq_frozen_aux n Θ₁ Θ₂]
      exact H.2⟩
  have htoFrozen : Function.Injective toFrozen := by
    intro H K h
    have hv : H.1 = K.1 := congrArg
      (fun h : {h : ℤ × ℤ → ℤ // h ∈ frozenSet} => h.1) h
    exact Subtype.ext hv
  have hsos := TiltedIsing.hmsosBoltzmann_summable β hβ n Θ₁ Θ₂
  have hcomp := hsos.comp_injective (i := toFrozen) htoFrozen
  have hbase :
      Summable (fun H : {H : ℤ × ℤ → ℤ // H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂} =>
        Real.exp (-β * (TiltedIsing.sosEnergy n H.1 : ℝ))) := by
    refine hcomp.congr ?_
    intro H
    rfl
  let base : ℤ := ((n : ℕ) : ℤ) *
    (((Θ₁ : ℕ) : ℤ) + ((Θ₂ : ℕ) : ℤ))
  have hscaled := Summable.mul_left (Real.exp (β * (base : ℝ))) hbase
  refine hscaled.congr ?_
  intro H
  have henergy := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ H.1
  have henergyR :
      (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ) + (base : ℝ) =
        (TiltedIsing.sosEnergy n H.1 : ℝ) := by
    exact_mod_cast henergy
  rw [← Real.exp_add]
  congr 1
  rw [← henergyR]
  ring

/-- The physical HMSOS law is a probability measure for `β > 0`; its weights use the source
excess energy (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosLaw_isProbabilityMeasure (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) : IsProbabilityMeasure (physicalHmsosLaw β n Θ₁ Θ₂) := by
  have hnonempty : (physicalHmsosRootedHeights n Θ₁ Θ₂).Nonempty := by
    obtain ⟨h, hh⟩ := TiltedIsing.hmsosHeights_nonempty n Θ₁ Θ₂
    refine ⟨h, ?_⟩
    rw [physicalHmsosRootedHeights_eq_frozen_aux n Θ₁ Θ₂]
    exact hh
  exact TiltedIsing.gibbsLaw_isProbabilityMeasure_of_summable
    (physicalHmsosRootedHeights n Θ₁ Θ₂)
    (fun H => (physicalHmsosExcessEnergy n Θ₁ Θ₂ H : ℝ)) id β
    (physicalHmsos_partition_summable β hβ n Θ₁ Θ₂) hnonempty

/-- Rooted physical heights at a prescribed excess-energy level
(§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosEnergyLevel (n Θ₁ Θ₂ : ℕ+) (k : ℕ) :=
  {H : {H : ℤ × ℤ → ℤ // H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂} //
    physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 = (k : ℤ)}

private theorem physicalHmsos_period₁_int (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (x y q : ℤ) :
    H (x + q * ((n : ℕ) : ℤ), y) = H (x, y) - q * ((Θ₁ : ℕ) : ℤ) := by
  rcases hH with ⟨hperiod, _⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x + (k : ℤ) * ((n : ℕ) : ℤ), y)).1
      have hx : x + (k + 1) * ((n : ℕ) : ℤ) =
          x + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ) := by ring
      rw [hx, hs, ih]
      ring
  | pred k ih =>
      let x' := x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ)
      have hs := (hperiod (x', y)).1
      have hx : x' + ((n : ℕ) : ℤ) = x + (- (k : ℤ)) * ((n : ℕ) : ℤ) := by
        dsimp [x']
        ring
      rw [hx] at hs
      have htarget : H (x', y) =
          H (x + (- (k : ℤ)) * ((n : ℕ) : ℤ), y) + ((Θ₁ : ℕ) : ℤ) := by
        linarith
      rw [htarget, ih]
      ring

private theorem physicalHmsos_period₂_int (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (x y q : ℤ) :
    H (x, y + q * ((n : ℕ) : ℤ)) = H (x, y) - q * ((Θ₂ : ℕ) : ℤ) := by
  rcases hH with ⟨hperiod, _⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x, y + (k : ℤ) * ((n : ℕ) : ℤ))).2
      have hy : y + (k + 1) * ((n : ℕ) : ℤ) =
          y + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ) := by ring
      rw [hy, hs, ih]
      ring
  | pred k ih =>
      let y' := y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ)
      have hs := (hperiod (x, y')).2
      have hy : y' + ((n : ℕ) : ℤ) = y + (- (k : ℤ)) * ((n : ℕ) : ℤ) := by
        dsimp [y']
        ring
      rw [hy] at hs
      have htarget : H (x, y') =
          H (x, y + (- (k : ℤ)) * ((n : ℕ) : ℤ)) + ((Θ₂ : ℕ) : ℤ) := by
        linarith
      rw [htarget, ih]
      ring

private theorem physicalHmsos_normalize (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (x y : ℤ) :
    H (x, y) = H (x % ((n : ℕ) : ℤ), y % ((n : ℕ) : ℤ)) -
      (x / ((n : ℕ) : ℤ)) * ((Θ₁ : ℕ) : ℤ) -
      (y / ((n : ℕ) : ℤ)) * ((Θ₂ : ℕ) : ℤ) := by
  let N : ℤ := ((n : ℕ) : ℤ)
  let A : ℤ := ((Θ₁ : ℕ) : ℤ)
  let B : ℤ := ((Θ₂ : ℕ) : ℤ)
  have hx : x % N + (x / N) * N = x := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv x N
  have hy : y % N + (y / N) * N = y := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv y N
  have hpx := physicalHmsos_period₁_int n Θ₁ Θ₂ H hH (x % N) y (x / N)
  have hpy := physicalHmsos_period₂_int n Θ₁ Θ₂ H hH (x % N) (y % N) (y / N)
  have h₁ : H (x, y) = H (x % N, y) - (x / N) * A := by
    simpa only [N, A, hx] using hpx
  have h₂ : H (x % N, y) = H (x % N, y % N) - (y / N) * B := by
    simpa only [N, B, hy] using hpy
  rw [h₁, h₂]
  dsimp [N, A, B]
  ring

private theorem physicalHmsos_gradient_abs_le_energy (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (i j : ℕ) (hi : i < n) (hj : j < n)
    (a : Fin 2) :
    |physicalHmsosGradient H a (i, j)| ≤ TiltedIsing.sosEnergy n H := by
  have hrow := Finset.single_le_sum
    (s := Finset.range (n : ℕ))
    (f := fun b : ℕ =>
      |physicalHmsosGradient H 0 (i, b)| +
        |physicalHmsosGradient H 1 (i, b)|)
    (fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.mem_range.mpr hj)
  have houter := Finset.single_le_sum
    (s := Finset.range (n : ℕ))
    (f := fun b : ℕ => ∑ c ∈ Finset.range (n : ℕ),
      (|physicalHmsosGradient H 0 (b, c)| +
        |physicalHmsosGradient H 1 (b, c)|))
    (fun b _ => Finset.sum_nonneg fun c _ =>
      add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.mem_range.mpr hi)
  have henergy := physicalHmsosGradientEnergy_eq_sosEnergy n H
  calc
    |physicalHmsosGradient H a (i, j)| ≤
        |physicalHmsosGradient H 0 (i, j)| +
          |physicalHmsosGradient H 1 (i, j)| := by
            fin_cases a <;> simp [physicalHmsosGradient] <;> positivity
    _ ≤ ∑ b ∈ Finset.range (n : ℕ),
        (|physicalHmsosGradient H 0 (i, b)| +
          |physicalHmsosGradient H 1 (i, b)|) := hrow
    _ ≤ ∑ b ∈ Finset.range (n : ℕ), ∑ c ∈ Finset.range (n : ℕ),
          (|physicalHmsosGradient H 0 (b, c)| +
            |physicalHmsosGradient H 1 (b, c)|) := houter
    _ = TiltedIsing.sosEnergy n H := henergy

private theorem physicalHmsos_cell_height_bound (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (hroot : H (0, 0) = 0) (i j : ℕ) (hi : i < n) (hj : j < n) :
    |H (i, j)| ≤ 2 * ((n : ℕ) : ℤ) * TiltedIsing.sosEnergy n H := by
  have hE_nonneg : 0 ≤ TiltedIsing.sosEnergy n H := by
    have h := physicalHmsos_gradient_abs_le_energy n Θ₁ Θ₂ H 0 0 (by omega) (by omega) 0
    exact (abs_nonneg _).trans h
  have hrow : ∀ i : ℕ, i < n → |H (i, 0)| ≤ (i : ℤ) * TiltedIsing.sosEnergy n H := by
    intro i
    induction i with
    | zero =>
        intro _
        simp [hroot]
    | succ i ih =>
        intro hi
        have hi' : i < n := by omega
        have hprev := ih hi'
        have hgrad := physicalHmsos_gradient_abs_le_energy n Θ₁ Θ₂ H i 0 hi' (by omega) 0
        have hedge : H (((i + 1 : ℕ) : ℤ), 0) =
            H (i, 0) + physicalHmsosGradient H 0 (i, 0) := by
          simp [physicalHmsosGradient, Nat.cast_succ]
        rw [hedge]
        calc
          |H (i, 0) + physicalHmsosGradient H 0 (i, 0)| ≤
              |H (i, 0)| + |physicalHmsosGradient H 0 (i, 0)| := abs_add_le _ _
          _ ≤ (i : ℤ) * TiltedIsing.sosEnergy n H + TiltedIsing.sosEnergy n H :=
              add_le_add hprev hgrad
          _ = ((i + 1 : ℕ) : ℤ) * TiltedIsing.sosEnergy n H := by
              push_cast
              ring
  have hcolumn (i : ℕ) (hi : i < n) :
      ∀ j : ℕ, j < n →
        |H (i, j)| ≤ (i : ℤ) * TiltedIsing.sosEnergy n H +
          (j : ℤ) * TiltedIsing.sosEnergy n H := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa using hrow i hi
    | succ j ih =>
        intro hj
        have hj' : j < n := by omega
        have hprev := ih hj'
        have hgrad := physicalHmsos_gradient_abs_le_energy n Θ₁ Θ₂ H i j hi hj' 1
        have hedge : H (i, ((j + 1 : ℕ) : ℤ)) =
            H (i, j) + physicalHmsosGradient H 1 (i, j) := by
          simp [physicalHmsosGradient, Nat.cast_succ]
        rw [hedge]
        calc
          |H (i, j) + physicalHmsosGradient H 1 (i, j)| ≤
              |H (i, j)| + |physicalHmsosGradient H 1 (i, j)| := abs_add_le _ _
          _ ≤ (i : ℤ) * TiltedIsing.sosEnergy n H +
                (j : ℤ) * TiltedIsing.sosEnergy n H + TiltedIsing.sosEnergy n H :=
              add_le_add hprev hgrad
          _ = (i : ℤ) * TiltedIsing.sosEnergy n H +
                ((j + 1 : ℕ) : ℤ) * TiltedIsing.sosEnergy n H := by
              push_cast
              ring
  have hval := hcolumn i hi j hj
  have hiZ : (i : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast hi
  have hjZ : (j : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast hj
  nlinarith

/-- Agreement on the fundamental cell determines a physical periodic height everywhere. -/
private theorem physicalHmsos_eq_of_cell_eq (n Θ₁ Θ₂ : ℕ+)
    (H K : ℤ × ℤ → ℤ)
    (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (hK : K ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (hcell : ∀ i j : Fin n,
      H (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) =
        K (((i : ℕ) : ℤ), ((j : ℕ) : ℤ))) : H = K := by
  funext p
  rcases p with ⟨x, y⟩
  let N : ℤ := ((n : ℕ) : ℤ)
  have hx0 : 0 ≤ x % N := Int.emod_nonneg _ (by positivity)
  have hxn : x % N < N := Int.emod_lt_of_pos _ (by positivity)
  have hy0 : 0 ≤ y % N := Int.emod_nonneg _ (by positivity)
  have hyn : y % N < N := Int.emod_lt_of_pos _ (by positivity)
  have hix : (x % N).toNat < n := by
    have hcast : (((x % N).toNat : ℕ) : ℤ) = x % N := Int.toNat_of_nonneg hx0
    have : (((x % N).toNat : ℕ) : ℤ) < ((n : ℕ) : ℤ) := by simpa [N] using hxn
    exact_mod_cast this
  have hiy : (y % N).toNat < n := by
    have hcast : (((y % N).toNat : ℕ) : ℤ) = y % N := Int.toNat_of_nonneg hy0
    have : (((y % N).toNat : ℕ) : ℤ) < ((n : ℕ) : ℤ) := by simpa [N] using hyn
    exact_mod_cast this
  have hcell' : H (x % N, y % N) = K (x % N, y % N) := by
    have hc := hcell ⟨(x % N).toNat, hix⟩ ⟨(y % N).toNat, hiy⟩
    simpa [N, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] using hc
  rw [physicalHmsos_normalize n Θ₁ Θ₂ H hH x y,
    physicalHmsos_normalize n Θ₁ Θ₂ K hK x y, hcell']

/-- A polynomial level-count bound for the rooted physical energy levels. -/
private theorem physicalHmsos_energy_level_count_bound (n Θ₁ Θ₂ : ℕ+) (k : ℕ) :
    ENat.card (physicalHmsosEnergyLevel n Θ₁ Θ₂ k) ≤
      ((4 * (n : ℕ) * ((n : ℕ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) + k) + 1) ^
        ((n : ℕ) * (n : ℕ)) : ℕ∞) := by
  classical
  let base : ℕ := (n : ℕ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ))
  let heightBound : ℕ := 2 * (n : ℕ) * (base + k)
  let width : ℕ := 2 * heightBound + 1
  let Cell := Fin (n : ℕ) × Fin (n : ℕ)
  let Assignment := Cell → Fin width
  let encode : physicalHmsosEnergyLevel n Θ₁ Θ₂ k → Assignment := fun H p =>
    ⟨(H.1.1 (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) + (heightBound : ℤ)).toNat, by
      have hrooted := H.1.2
      have hclass : H.1.1 ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := hrooted.1
      have hroot : H.1.1 (0, 0) = 0 := hrooted.2
      have hbase := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ H.1.1
      rw [H.2] at hbase
      have htotal : TiltedIsing.sosEnergy n H.1.1 = ((base + k : ℕ) : ℤ) := by
        dsimp [base]
        push_cast at hbase ⊢
        linarith
      have hbound := physicalHmsos_cell_height_bound n Θ₁ Θ₂ H.1.1 hclass hroot
        p.1 p.2 p.1.isLt p.2.isLt
      have hbound' : |H.1.1 (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))| ≤ (heightBound : ℤ) := by
        simpa [heightBound, htotal] using hbound
      have hshift0 :
          0 ≤ H.1.1 (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) + (heightBound : ℤ) := by
        have := (abs_le.mp hbound').1
        linarith
      have hshiftTop :
          H.1.1 (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) + (heightBound : ℤ) ≤
            2 * (heightBound : ℤ) := by
        have := (abs_le.mp hbound').2
        linarith
      have hnat :
          (((H.1.1 (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) + (heightBound : ℤ)).toNat : ℕ) : ℤ) <
            (width : ℤ) := by
        rw [Int.toNat_of_nonneg hshift0]
        dsimp [width]
        push_cast
        linarith
      exact_mod_cast hnat⟩
  have hencode : Function.Injective encode := by
    intro H K hcode
    apply Subtype.ext
    apply Subtype.ext
    apply physicalHmsos_eq_of_cell_eq n Θ₁ Θ₂ H.1.1 K.1.1 H.1.2.1 K.1.2.1
    intro i j
    have hval := congrArg Fin.val (congrFun hcode (i, j))
    have hboundH := physicalHmsos_cell_height_bound n Θ₁ Θ₂ H.1.1 H.1.2.1
      H.1.2.2 i j i.isLt j.isLt
    have hboundK := physicalHmsos_cell_height_bound n Θ₁ Θ₂ K.1.1 K.1.2.1
      K.1.2.2 i j i.isLt j.isLt
    have htotalH := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ H.1.1
    rw [H.2] at htotalH
    have htotalK := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ K.1.1
    rw [K.2] at htotalK
    have hcastBase :
        (((n : ℕ) : ℤ) * (((Θ₁ : ℕ) : ℤ) + ((Θ₂ : ℕ) : ℤ))) = (base : ℤ) := by
      simp [base]
    have htotalH' : TiltedIsing.sosEnergy n H.1.1 = ((base + k : ℕ) : ℤ) := by
      rw [hcastBase] at htotalH
      dsimp [base]
      push_cast at htotalH ⊢
      linarith
    have htotalK' : TiltedIsing.sosEnergy n K.1.1 = ((base + k : ℕ) : ℤ) := by
      rw [hcastBase] at htotalK
      dsimp [base]
      push_cast at htotalK ⊢
      linarith
    have hboundH' : |H.1.1 (((i : ℕ) : ℤ), ((j : ℕ) : ℤ))| ≤ (heightBound : ℤ) := by
      simpa [heightBound, htotalH'] using hboundH
    have hboundK' : |K.1.1 (((i : ℕ) : ℤ), ((j : ℕ) : ℤ))| ≤ (heightBound : ℤ) := by
      simpa [heightBound, htotalK'] using hboundK
    have hH0 : 0 ≤ H.1.1 (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) + (heightBound : ℤ) := by
      have := (abs_le.mp hboundH').1
      linarith
    have hK0 : 0 ≤ K.1.1 (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) + (heightBound : ℤ) := by
      have := (abs_le.mp hboundK').1
      linarith
    have hnat := hval
    have hnatInt :
        (((H.1.1 (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) + (heightBound : ℤ)).toNat : ℕ) : ℤ) =
          (((K.1.1 (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) + (heightBound : ℤ)).toNat : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Int.toNat_of_nonneg hH0, Int.toNat_of_nonneg hK0] at hnatInt
    linarith
  have hcard := ENat.card_le_card_of_injective hencode
  calc
    ENat.card (physicalHmsosEnergyLevel n Θ₁ Θ₂ k) ≤ ENat.card Assignment := hcard
    _ = ((width : ℕ∞) ^ (Fintype.card Cell)) := by
          simp [Assignment, Cell, Fintype.card_fun]
    _ = ((width ^ ((n : ℕ) * (n : ℕ)) : ℕ) : ℕ∞) := by
          simp [width, heightBound, base, Cell, Fintype.card_prod]
    _ = _ := by
          congr 1
          simp [width, heightBound, base]
          ring

/-- For each excess-energy level, the number of rooted physical heights has a polynomial bound;
the resulting Boltzmann partition sum is finite for `β > 0`
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsos_partition_finiteness (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) :
    (∀ k : ℕ,
      ENat.card (physicalHmsosEnergyLevel n Θ₁ Θ₂ k) ≤
        ((4 * (n : ℕ) * ((n : ℕ) * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) + k) + 1) ^
          ((n : ℕ) * (n : ℕ)) : ℕ∞)) ∧
      Summable (fun H : {H : ℤ × ℤ → ℤ // H ∈ physicalHmsosRootedHeights n Θ₁ Θ₂} =>
        Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ))) := by
  exact ⟨fun k => physicalHmsos_energy_level_count_bound n Θ₁ Θ₂ k,
    physicalHmsos_partition_summable β hβ n Θ₁ Θ₂⟩

private theorem physicalHmsosVolume_x_step (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (k l : ℤ) :
    physicalHmsosVolume n (fun x => H (x.1 - (k + 1), x.2 - l)) =
      physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - l)) +
        ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
  rcases hH with ⟨hperiod, _⟩
  unfold physicalHmsosVolume
  let row : ℤ → ℤ := fun i => ∑ j ∈ Finset.range (n : ℕ), H (i - k, (j : ℤ) - l)
  have hend : row (((n : ℕ) : ℤ) - 1) =
      row (-1) - ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
    dsimp [row]
    calc
      (∑ j ∈ Finset.range (n : ℕ), H (((n : ℕ) : ℤ) - 1 - k, (j : ℤ) - l)) =
          ∑ j ∈ Finset.range (n : ℕ),
            (H (-1 - k, (j : ℤ) - l) - ((Θ₁ : ℕ) : ℤ)) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hp := hperiod (-1 - k, (j : ℤ) - l)
              have heq : (-1 - k) + ((n : ℕ) : ℤ) = ((n : ℕ) : ℤ) - 1 - k := by ring
              rw [← heq]
              exact hp.1
      _ = (∑ j ∈ Finset.range (n : ℕ), H (-1 - k, (j : ℤ) - l)) -
          ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
            rw [Finset.sum_sub_distrib]
            simp [Finset.sum_const, Finset.card_range]
  have hshift := sum_range_shift_neg row (n : ℕ)
  rw [hend] at hshift
  have hshift' :
      (∑ i ∈ Finset.range (n : ℕ), row ((i : ℤ) - 1)) =
        (∑ i ∈ Finset.range (n : ℕ), row (i : ℤ)) +
          ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by linarith
  calc
    (∑ i ∈ Finset.range (n : ℕ),
        ∑ j ∈ Finset.range (n : ℕ), H ((i : ℤ) - (k + 1), (j : ℤ) - l)) =
      ∑ i ∈ Finset.range (n : ℕ), row ((i : ℤ) - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        congr 2 <;> ring
    _ = (∑ i ∈ Finset.range (n : ℕ), row (i : ℤ)) +
        ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := hshift'
    _ = (∑ i ∈ Finset.range (n : ℕ),
          ∑ j ∈ Finset.range (n : ℕ), H ((i : ℤ) - k, (j : ℤ) - l)) +
        ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := rfl

private theorem physicalHmsosVolume_y_step (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (k l : ℤ) :
    physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - (l + 1))) =
      physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - l)) +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
  rcases hH with ⟨hperiod, _⟩
  unfold physicalHmsosVolume
  calc
    (∑ i ∈ Finset.range (n : ℕ),
        ∑ j ∈ Finset.range (n : ℕ), H ((i : ℤ) - k, (j : ℤ) - (l + 1))) =
      ∑ i ∈ Finset.range (n : ℕ),
        (∑ j ∈ Finset.range (n : ℕ), H ((i : ℤ) - k, (j : ℤ) - l) +
          ((Θ₂ : ℕ) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hshift := sum_range_shift_neg
              (fun j : ℤ => H ((i : ℤ) - k, j - l)) (n : ℕ)
            have hp := hperiod ((i : ℤ) - k, -1 - l)
            have hend : H ((i : ℤ) - k, ((n : ℕ) : ℤ) - 1 - l) =
                H ((i : ℤ) - k, -1 - l) - ((Θ₂ : ℕ) : ℤ) := by
              have heq : (-1 - l) + ((n : ℕ) : ℤ) = ((n : ℕ) : ℤ) - 1 - l := by ring
              rw [← heq]
              exact hp.2
            have hrow :
                (∑ j ∈ Finset.range (n : ℕ),
                  H ((i : ℤ) - k, (j : ℤ) - (l + 1))) =
                  (∑ j ∈ Finset.range (n : ℕ),
                    H ((i : ℤ) - k, (j : ℤ) - l)) + ((Θ₂ : ℕ) : ℤ) := by
              have hshift' :
                  (∑ j ∈ Finset.range (n : ℕ),
                    H ((i : ℤ) - k, (j : ℤ) - (l + 1))) =
                    (∑ j ∈ Finset.range (n : ℕ),
                      H ((i : ℤ) - k, (j : ℤ) - l)) +
                      H ((i : ℤ) - k, -1 - l) -
                        H ((i : ℤ) - k, ((n : ℕ) : ℤ) - 1 - l) := by
                convert hshift using 1
                · apply Finset.sum_congr rfl
                  intro j hj
                  congr 2 <;> ring
              rw [hend] at hshift'
              linarith
            exact hrow
    _ = (∑ i ∈ Finset.range (n : ℕ),
          ∑ j ∈ Finset.range (n : ℕ), H ((i : ℤ) - k, (j : ℤ) - l)) +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
          simp_rw [Finset.sum_add_distrib]
          simp [Finset.sum_const, Finset.card_range]

private theorem physicalHmsosVolume_x_shift (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (k l : ℤ) :
    physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - l)) =
      physicalHmsosVolume n (fun x => H (x.1, x.2 - l)) +
        ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * k := by
  induction k using Int.induction_on with
  | zero => simp [physicalHmsosVolume]
  | succ k ih =>
      rw [physicalHmsosVolume_x_step n Θ₁ Θ₂ H hH k l, ih]
      ring
  | pred k ih =>
      have hstep := physicalHmsosVolume_x_step n Θ₁ Θ₂ H hH
        (-(k : ℤ) - 1) l
      have hstep' :
          physicalHmsosVolume n (fun x => H (x.1 - (-(k : ℤ)), x.2 - l)) =
            physicalHmsosVolume n (fun x => H (x.1 - (-(k : ℤ) - 1), x.2 - l)) +
              ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
        simpa only [sub_add_cancel] using hstep
      rw [ih] at hstep'
      calc
        physicalHmsosVolume n (fun x => H (x.1 - (-(k : ℤ) - 1), x.2 - l)) =
            physicalHmsosVolume n (fun x => H (x.1 - (-(k : ℤ)), x.2 - l)) -
              ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by linarith
        _ = physicalHmsosVolume n (fun x => H (x.1, x.2 - l)) +
              ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * (-(k : ℤ)) -
                ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by rw [ih]
        _ = _ := by ring

private theorem physicalHmsosVolume_y_shift (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (k l : ℤ) :
    physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - l)) =
      physicalHmsosVolume n (fun x => H (x.1 - k, x.2)) +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * l := by
  induction l using Int.induction_on with
  | zero => simp [physicalHmsosVolume]
  | succ l ih =>
      rw [physicalHmsosVolume_y_step n Θ₁ Θ₂ H hH k l, ih]
      ring
  | pred l ih =>
      have hstep := physicalHmsosVolume_y_step n Θ₁ Θ₂ H hH k
        (-(l : ℤ) - 1)
      have hstep' :
          physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - (-(l : ℤ)))) =
            physicalHmsosVolume n
              (fun x => H (x.1 - k, x.2 - (-(l : ℤ) - 1))) +
                ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
        simpa only [sub_add_cancel] using hstep
      rw [ih] at hstep'
      calc
        physicalHmsosVolume n
            (fun x => H (x.1 - k, x.2 - (-(l : ℤ) - 1))) =
            physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - (-(l : ℤ)))) -
              ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by linarith
        _ = physicalHmsosVolume n (fun x => H (x.1 - k, x.2)) +
              ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * (-(l : ℤ)) -
                ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by rw [ih]
        _ = _ := by ring

/-- Volume changes by the exact winding charge under every lattice translation
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosVolume_translate (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (v : ℤ × ℤ × ℤ) :
    physicalHmsosVolume n (physicalHmsosTranslate v H) - physicalHmsosVolume n H =
      ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * v.1 +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * v.2.1 +
        ((n : ℕ) : ℤ) ^ 2 * v.2.2 := by
  have hx := physicalHmsosVolume_x_shift n Θ₁ Θ₂ H hH v.1 v.2.1
  have hy := physicalHmsosVolume_y_shift n Θ₁ Θ₂ H hH 0 v.2.1
  have hv : physicalHmsosVolume n
      (fun x => H (x.1 - v.1, x.2 - v.2.1) + v.2.2) =
        physicalHmsosVolume n (fun x => H (x.1 - v.1, x.2 - v.2.1)) +
          ((n : ℕ) : ℤ) ^ 2 * v.2.2 := by
    unfold physicalHmsosVolume
    simp_rw [Finset.sum_add_distrib]
    simp [Finset.sum_const, Finset.card_range]
    ring
  change physicalHmsosVolume n
      (fun x => H (x.1 - v.1, x.2 - v.2.1) + v.2.2) -
        physicalHmsosVolume n H = _
  have hy' : physicalHmsosVolume n (fun x => H (x.1, x.2 - v.2.1)) =
      physicalHmsosVolume n H + ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * v.2.1 := by
    simpa using hy
  rw [hv, hx, hy']
  ring


/-- The source translation action preserves the periodic monotone height class
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosTranslate_mem (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂)
    (v : ℤ × ℤ × ℤ) :
    physicalHmsosTranslate v H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
  rcases hH with ⟨hperiod, hmono⟩
  refine ⟨?_, ?_⟩
  · intro x
    have hp := hperiod (x.1 - v.1, x.2 - v.2.1)
    constructor
    · have hcoord :
          (x.1 + ((n : ℕ) : ℤ) - v.1, x.2 - v.2.1) =
            (x.1 - v.1 + ((n : ℕ) : ℤ), x.2 - v.2.1) := by
        congr 2 <;> omega
      change H (x.1 + ((n : ℕ) : ℤ) - v.1, x.2 - v.2.1) + v.2.2 =
        H (x.1 - v.1, x.2 - v.2.1) + v.2.2 - ((Θ₁ : ℕ) : ℤ)
      rw [hcoord, hp.1]
      ring
    · have hcoord :
          (x.1 - v.1, x.2 + ((n : ℕ) : ℤ) - v.2.1) =
            (x.1 - v.1, x.2 - v.2.1 + ((n : ℕ) : ℤ)) := by
        congr 2 <;> omega
      change H (x.1 - v.1, x.2 + ((n : ℕ) : ℤ) - v.2.1) + v.2.2 =
        H (x.1 - v.1, x.2 - v.2.1) + v.2.2 - ((Θ₂ : ℕ) : ℤ)
      rw [hcoord, hp.2]
      ring
  · intro x
    have hm := hmono (x.1 - v.1, x.2 - v.2.1)
    have hcoord : x.2 + 1 - v.2.1 = x.2 - v.2.1 + 1 := by omega
    change H (x.1 - v.1, x.2 + 1 - v.2.1) + v.2.2 ≤
      H (x.1 - v.1, x.2 - v.2.1) + v.2.2
    rw [hcoord]
    simpa [add_comm] using add_le_add_right hm v.2.2

/-- The defining period-and-monotonicity class in `physicalHmsosRootingClass` is exactly the
source class `H_Γ` from `eq:physical-hmsos-periods` (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosRootingClass_eq_periods (n Θ₁ Θ₂ : ℕ+) :
    physicalHmsosRootingClass n Θ₁ Θ₂ = physicalHmsosHeights n Θ₁ Θ₂ := by
  exact physicalHmsosRootingClass_eq_periods_aux n Θ₁ Θ₂

/-- The rooted physical class is the frozen rooted HMSOS carrier, expressed as heights
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosRootedHeights_eq_frozen (n Θ₁ Θ₂ : ℕ+) :
    physicalHmsosRootedHeights n Θ₁ Θ₂ =
      {h | h ∈ TiltedIsing.sosHeights n Θ₁ Θ₂ ∧
        ∀ x : ℤ × ℤ, h (x.1, x.2 + 1) ≤ h x} := by
  exact physicalHmsosRootedHeights_eq_frozen_aux n Θ₁ Θ₂

end TiltedIsing.Impl.Transfer

end
