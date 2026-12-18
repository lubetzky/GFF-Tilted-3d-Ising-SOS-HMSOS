-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingClasses

import Mathlib.Tactic

/-!
# Volume translation charge

The displayed identity the proof of Proposition 6.10 [`prop:history-rooting`] is at
§6.2.3 [`sec:hmsos-rooting`]. The helper argument is at §6.2.3 [`sec:hmsos-rooting`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

private theorem volume_sum_range_shift_neg (f : ℤ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f ((i : ℤ) - 1)) =
      (∑ i ∈ Finset.range n, f (i : ℤ)) + f (-1) - f ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [Nat.cast_succ]
      ring_nf

private theorem physicalHmsosVolume_x_step_periodic (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂) (k l : ℤ) :
    physicalHmsosVolume n (fun x => H (x.1 - (k + 1), x.2 - l)) =
      physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - l)) +
        ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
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
              have hp := hH (-1 - k, (j : ℤ) - l)
              have heq : (-1 - k) + ((n : ℕ) : ℤ) = ((n : ℕ) : ℤ) - 1 - k := by ring
              rw [← heq]
              exact hp.1
      _ = (∑ j ∈ Finset.range (n : ℕ), H (-1 - k, (j : ℤ) - l)) -
          ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) := by
            rw [Finset.sum_sub_distrib]
            simp [Finset.sum_const, Finset.card_range]
  have hshift := volume_sum_range_shift_neg row (n : ℕ)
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

private theorem physicalHmsosVolume_y_step_periodic (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂) (k l : ℤ) :
    physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - (l + 1))) =
      physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - l)) +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
  unfold physicalHmsosVolume
  calc
    (∑ i ∈ Finset.range (n : ℕ),
        ∑ j ∈ Finset.range (n : ℕ), H ((i : ℤ) - k, (j : ℤ) - (l + 1))) =
      ∑ i ∈ Finset.range (n : ℕ),
        (∑ j ∈ Finset.range (n : ℕ), H ((i : ℤ) - k, (j : ℤ) - l) +
          ((Θ₂ : ℕ) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hshift := volume_sum_range_shift_neg
              (fun j : ℤ => H ((i : ℤ) - k, j - l)) (n : ℕ)
            have hp := hH ((i : ℤ) - k, -1 - l)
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

private theorem physicalHmsosVolume_x_shift_periodic (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂) (k l : ℤ) :
    physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - l)) =
      physicalHmsosVolume n (fun x => H (x.1, x.2 - l)) +
        ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * k := by
  induction k using Int.induction_on with
  | zero => simp [physicalHmsosVolume]
  | succ k ih =>
      rw [physicalHmsosVolume_x_step_periodic n Θ₁ Θ₂ H hH k l, ih]
      ring
  | pred k ih =>
      have hstep := physicalHmsosVolume_x_step_periodic n Θ₁ Θ₂ H hH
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

private theorem physicalHmsosVolume_y_shift_periodic (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂) (k l : ℤ) :
    physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - l)) =
      physicalHmsosVolume n (fun x => H (x.1 - k, x.2)) +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * l := by
  induction l using Int.induction_on with
  | zero => simp [physicalHmsosVolume]
  | succ l ih =>
      rw [physicalHmsosVolume_y_step_periodic n Θ₁ Θ₂ H hH k l, ih]
      ring
  | pred l ih =>
      have hstep := physicalHmsosVolume_y_step_periodic n Θ₁ Θ₂ H hH k
        (-(l : ℤ) - 1)
      have hstep' :
          physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - (-(l : ℤ)))) =
            physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - (-(l : ℤ) - 1))) +
              ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by
        simpa only [sub_add_cancel] using hstep
      rw [ih] at hstep'
      calc
        physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - (-(l : ℤ) - 1))) =
            physicalHmsosVolume n (fun x => H (x.1 - k, x.2 - (-(l : ℤ)))) -
              ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by linarith
        _ = physicalHmsosVolume n (fun x => H (x.1 - k, x.2)) +
              ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * (-(l : ℤ)) -
                ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) := by rw [ih]
        _ = _ := by ring

/-- The source volume charge for every integer-periodic height, translated by any lattice
vector (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem volume_translation_charge (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ) :
    physicalHmsosVolume n (physicalHmsosTranslate v H) - physicalHmsosVolume n H =
      ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * v.1 +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * v.2.1 +
        ((n : ℕ) : ℤ) ^ 2 * v.2.2 := by
  have hx := physicalHmsosVolume_x_shift_periodic n Θ₁ Θ₂ H hH v.1 v.2.1
  have hy := physicalHmsosVolume_y_shift_periodic n Θ₁ Θ₂ H hH 0 v.2.1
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

/-!
## the proof of Proposition 6.10 [`prop:history-rooting`]

Lean statement (verbatim):

```lean
theorem volume_translation_charge (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂) (v : ℤ × ℤ × ℤ) :
    physicalHmsosVolume n (physicalHmsosTranslate v H) - physicalHmsosVolume n H =
      ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * v.1 +
        ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * v.2.1 +
        ((n : ℕ) : ℤ) ^ 2 * v.2.2
```

- `H` is periodic with integer windings `(n, Θ₁, Θ₂)`: `hH : H ∈ fGamma n Θ₁ Θ₂`.
- For each translation `v ∈ ℤ³`: `(v : ℤ × ℤ × ℤ)` is universally quantified.
- The volume increment is the displayed equality in the conclusion.
- The constant scope `N₀ = n(n + Θ₁ + Θ₂)` is not used by this displayed equation.
- Source: §6.2.3 [`sec:hmsos-rooting`]; graph node the proof of Proposition 6.10 [`prop:history-rooting`].
-/

end TiltedIsing.Impl.Transfer

end
