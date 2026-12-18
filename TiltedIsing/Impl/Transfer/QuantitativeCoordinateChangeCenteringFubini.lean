-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCentering
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic

/-! # Fubini bridge for a periodic centering cell

This identifies the actual product-cell integral of the two-coordinate periodic correction with
the pair of one-dimensional remainders used in the centering estimate of the proof of
Proposition 6.6 [`prop:physical-height-transfer`] (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- The periodic correction integrated over one physical unit cell. -/
noncomputable def coordinateChangePeriodicCellCorrection
    (n m : ℤ) (k θ₁ θ₂ : ℝ) (F : ℝ × ℝ → ℝ) : ℝ :=
  ∫ u in coordinateChangePhysicalUnitCell (n, m),
    (θ₁ * coordinateChangePeriodicSawtooth u.1 +
      θ₂ * coordinateChangePeriodicSawtooth u.2) * F (u.1 / k, u.2 / k)

/-- Fubini's theorem expresses the correction on one unit square as the sum of the two
one-dimensional periodic remainders. -/
theorem coordinateChangePeriodicCellCorrection_eq_fubiniRemainder
    (n m : ℤ) (k θ₁ θ₂ : ℝ) (F : ℝ × ℝ → ℝ)
    (Hx Hy : ℝ → ℝ)
    (hHx : ∀ t, Hx t = ∫ y in (m : ℝ)..((m : ℝ) + 1), F (t, y / k))
    (hHy : ∀ t, Hy t = ∫ x in (n : ℝ)..((n : ℝ) + 1), F (x / k, t))
    (hInt₁ : IntegrableOn
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.1 *
        F (p.1 / k, p.2 / k))
      (Set.Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Set.Ico (m : ℝ) ((m : ℝ) + 1))
      (volume : Measure (ℝ × ℝ)))
    (hInt₂ : IntegrableOn
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.2 *
        F (p.1 / k, p.2 / k))
      (Set.Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Set.Ico (m : ℝ) ((m : ℝ) + 1))
      (volume : Measure (ℝ × ℝ))) :
    coordinateChangePeriodicCellCorrection n m k θ₁ θ₂ F =
      coordinateChangePeriodicRectangleFubiniRemainder n m k θ₁ θ₂ F Hx Hy := by
  let A : Set ℝ := Set.Ico (n : ℝ) ((n : ℝ) + 1)
  let B : Set ℝ := Set.Ico (m : ℝ) ((m : ℝ) + 1)
  let g₁ : ℝ × ℝ → ℝ := fun p =>
    coordinateChangePeriodicSawtooth p.1 * F (p.1 / k, p.2 / k)
  let g₂ : ℝ × ℝ → ℝ := fun p =>
    coordinateChangePeriodicSawtooth p.2 * F (p.1 / k, p.2 / k)
  have hInt₁' : IntegrableOn g₁ (A ×ˢ B) (volume : Measure (ℝ × ℝ)) := by
    simpa [g₁, A, B] using hInt₁
  have hInt₂' : IntegrableOn g₂ (A ×ˢ B) (volume : Measure (ℝ × ℝ)) := by
    simpa [g₂, A, B] using hInt₂
  have hprod₁ := MeasureTheory.setIntegral_prod g₁ hInt₁'
  have hprod₂ := MeasureTheory.setIntegral_prod_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) A B g₂
  have hprod₂iter := MeasureTheory.setIntegral_prod
      (fun p : ℝ × ℝ => g₂ p.swap) hInt₂'.swap
  have hprod₂' :
      ∫ p in B ×ˢ A, g₂ p.swap ∂(volume.prod volume) =
        ∫ y in B, ∫ x in A, g₂ (x, y) ∂volume ∂volume := by
    simpa [A, B, g₂] using hprod₂iter
  have hprod₂'' := hprod₂.symm.trans hprod₂'
  have hprod₁' :
      ∫ p in A ×ˢ B, g₁ p ∂(volume : Measure (ℝ × ℝ)) =
        ∫ x in A, ∫ y in B, g₁ (x, y) ∂volume ∂volume := hprod₁
  have hinner₁ (x : ℝ) :
      ∫ y in B, g₁ (x, y) ∂volume =
        coordinateChangePeriodicSawtooth x * ∫ y in B, F (x / k, y / k) ∂volume := by
    rw [show (fun y : ℝ => g₁ (x, y)) =
      fun y => coordinateChangePeriodicSawtooth x * F (x / k, y / k) by rfl,
      integral_const_mul]
  have hinner₂ (y : ℝ) :
      ∫ x in A, g₂ (x, y) ∂volume =
        coordinateChangePeriodicSawtooth y * ∫ x in A, F (x / k, y / k) ∂volume := by
    rw [show (fun x : ℝ => g₂ (x, y)) =
      fun x => coordinateChangePeriodicSawtooth y * F (x / k, y / k) by rfl,
      integral_const_mul]
  have hIco (f : ℝ → ℝ) (a : ℤ) :
      ∫ x in Set.Ico (a : ℝ) ((a : ℝ) + 1), f x ∂volume =
        ∫ x in (a : ℝ)..((a : ℝ) + 1), f x := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hpartial₁ (x : ℝ) :
      ∫ y in B, F (x / k, y / k) ∂volume = Hx (x / k) := by
    calc
      ∫ y in B, F (x / k, y / k) ∂volume =
          ∫ y in (m : ℝ)..((m : ℝ) + 1), F (x / k, y / k) :=
        hIco (fun y => F (x / k, y / k)) m
      _ = Hx (x / k) := (hHx (x / k)).symm
  have hpartial₂ (y : ℝ) :
      ∫ x in A, F (x / k, y / k) ∂volume = Hy (y / k) := by
    calc
      ∫ x in A, F (x / k, y / k) ∂volume =
          ∫ x in (n : ℝ)..((n : ℝ) + 1), F (x / k, y / k) :=
        hIco (fun x => F (x / k, y / k)) n
      _ = Hy (y / k) := (hHy (y / k)).symm
  have houter₁ :
      ∫ x in A, coordinateChangePeriodicSawtooth x *
          (∫ y in B, F (x / k, y / k) ∂volume) ∂volume =
        ∫ x in (n : ℝ)..((n : ℝ) + 1),
          coordinateChangePeriodicSawtooth x * Hx (x / k) := by
    rw [show (fun x : ℝ => coordinateChangePeriodicSawtooth x *
      (∫ y in B, F (x / k, y / k) ∂volume)) =
        fun x => coordinateChangePeriodicSawtooth x * Hx (x / k) by
          funext x
          rw [hpartial₁ x], hIco]
  have houter₂ :
      ∫ y in B, coordinateChangePeriodicSawtooth y *
          (∫ x in A, F (x / k, y / k) ∂volume) ∂volume =
        ∫ y in (m : ℝ)..((m : ℝ) + 1),
          coordinateChangePeriodicSawtooth y * Hy (y / k) := by
    rw [show (fun y : ℝ => coordinateChangePeriodicSawtooth y *
      (∫ x in A, F (x / k, y / k) ∂volume)) =
        fun y => coordinateChangePeriodicSawtooth y * Hy (y / k) by
          funext y
          rw [hpartial₂ y], hIco]
  unfold coordinateChangePeriodicCellCorrection
    coordinateChangePeriodicRectangleFubiniRemainder
  rw [Measure.volume_eq_prod ℝ ℝ]
  change (∫ u in A ×ˢ B,
      (θ₁ * coordinateChangePeriodicSawtooth u.1 +
        θ₂ * coordinateChangePeriodicSawtooth u.2) * F (u.1 / k, u.2 / k)
        ∂(volume.prod volume)) = _
  rw [
    show (fun u : DiagonalPoint =>
      (θ₁ * coordinateChangePeriodicSawtooth u.1 +
        θ₂ * coordinateChangePeriodicSawtooth u.2) * F (u.1 / k, u.2 / k)) =
      fun u => θ₁ * g₁ u + θ₂ * g₂ u by
        funext u
        dsimp [g₁, g₂]
        ring]
  have hInt₁s := hInt₁'.const_mul θ₁
  have hInt₂s := hInt₂'.const_mul θ₂
  have hInt₁sp : Integrable (fun u : ℝ × ℝ => θ₁ * g₁ u)
      ((volume.prod volume).restrict (A ×ˢ B)) := by
    simpa only [Measure.volume_eq_prod] using hInt₁s
  have hInt₂sp : Integrable (fun u : ℝ × ℝ => θ₂ * g₂ u)
      ((volume.prod volume).restrict (A ×ˢ B)) := by
    simpa only [Measure.volume_eq_prod] using hInt₂s
  have hprod₁p :
      ∫ p in A ×ˢ B, g₁ p ∂(volume.prod volume) =
        ∫ x in A, ∫ y in B, g₁ (x, y) ∂volume ∂volume := by
    simpa only [Measure.volume_eq_prod] using hprod₁'
  rw [integral_add hInt₁sp hInt₂sp,
    integral_const_mul, integral_const_mul]
  rw [hprod₁p, hprod₂'']
  simp_rw [hinner₁, hinner₂, houter₁, houter₂]

/-! ### HELPER Statement — product-cell Fubini correction

`coordinateChangePeriodicCellCorrection_eq_fubiniRemainder` states, verbatim:

```lean
theorem coordinateChangePeriodicCellCorrection_eq_fubiniRemainder
    (n m : ℤ) (k θ₁ θ₂ : ℝ) (F : ℝ × ℝ → ℝ)
    (Hx Hy : ℝ → ℝ)
    (hHx : ∀ t, Hx t = ∫ y in (m : ℝ)..((m : ℝ) + 1), F (t, y / k))
    (hHy : ∀ t, Hy t = ∫ x in (n : ℝ)..((n : ℝ) + 1), F (x / k, t))
    (hInt₁ : IntegrableOn
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.1 *
        F (p.1 / k, p.2 / k))
      (Set.Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Set.Ico (m : ℝ) ((m : ℝ) + 1))
      (volume : Measure (ℝ × ℝ)))
    (hInt₂ : IntegrableOn
      (fun p : ℝ × ℝ => coordinateChangePeriodicSawtooth p.2 *
        F (p.1 / k, p.2 / k))
      (Set.Ico (n : ℝ) ((n : ℝ) + 1) ×ˢ Set.Ico (m : ℝ) ((m : ℝ) + 1))
      (volume : Measure (ℝ × ℝ))) :
    coordinateChangePeriodicCellCorrection n m k θ₁ θ₂ F =
      coordinateChangePeriodicRectangleFubiniRemainder n m k θ₁ θ₂ F Hx Hy
```

- `hHx` and `hHy` are the two coordinate partial integrals over the opposite sides of the
  lattice cell. Product Fubini turns the periodic cell integral into their one-dimensional
  sawtooth remainders.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
