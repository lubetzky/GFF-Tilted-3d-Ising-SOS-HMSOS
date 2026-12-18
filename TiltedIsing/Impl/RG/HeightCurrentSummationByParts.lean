-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.PlaneFlip
import Mathlib.Tactic

/-! # Algebraic height-current summation by parts

The lattice part of the height-current transfer in the proof of Theorem 5.58 [`thm:dimer-height-gff`]. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Lozenge

abbrev Packet10Site := ℤ × ℤ

/-- The two positive coordinate steps in the diagonal lattice. -/
def packet10Step (i : Fin 2) : Packet10Site :=
  if i.val = 0 then (1, 0) else (0, 1)

/-- One component of the discrete divergence convention in the height-current proof. -/
def packet10CurrentDivergenceComponent (j : Packet10Site → ℝ) (g : Packet10Site → ℝ)
    (e : Packet10Site) (x : Packet10Site) : ℝ :=
  (j (x - e) - j x) * g x

/-- The squared modulus denominator in the Fourier current multiplier. -/
noncomputable def packet10CurrentSymbolNormSq (d : Fin 2 → ℂ) : ℝ :=
  ∑ i, ‖d i‖ ^ 2

/-- The Fourier multiplier for one current component, before proving that it is the transform of
a real rapidly decreasing lattice current. -/
noncomputable def packet10CurrentMultiplier (d : Fin 2 → ℂ) (w : ℂ) (i : Fin 2) : ℂ :=
  d i / (packet10CurrentSymbolNormSq d : ℂ) * w

/-- The nearest-neighbor gradient symbol in the Fourier convention of the current divergence. -/
noncomputable def packet10DiscreteGradientSymbol
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℂ :=
  Complex.exp (Complex.I * (p i : ℂ)) - 1

/-- The discrete gradient symbol has the conjugate symmetry required for a real current. -/
theorem packet10DiscreteGradientSymbol_neg (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    packet10DiscreteGradientSymbol (-p) i =
      star (packet10DiscreteGradientSymbol p i) := by
  simp only [packet10DiscreteGradientSymbol]
  have harg : Complex.I * (((-p) i : ℝ) : ℂ) =
      star (Complex.I * (p i : ℂ)) := by
    simp
  have hexp : Complex.exp (star (Complex.I * (p i : ℂ))) =
      star (Complex.exp (Complex.I * (p i : ℂ))) := by
    simpa using Complex.exp_conj (Complex.I * (p i : ℂ))
  rw [harg, hexp]
  simp

/-- The denominator of the current multiplier is even in momentum. -/
theorem packet10DiscreteCurrentSymbolNormSq_neg (p : EuclideanSpace ℝ (Fin 2)) :
    packet10CurrentSymbolNormSq (packet10DiscreteGradientSymbol (-p)) =
      packet10CurrentSymbolNormSq (packet10DiscreteGradientSymbol p) := by
  unfold packet10CurrentSymbolNormSq
  apply Finset.sum_congr rfl
  intro i hi
  rw [packet10DiscreteGradientSymbol_neg]
  simp

/-- Conjugate-symmetric source spectra produce conjugate-symmetric current spectra. This is the
Fourier-side reality check for step (ii); the inverse lattice transform still requires its
separate summability and periodization input. -/
theorem packet10DiscreteCurrentMultiplier_neg
    (p : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hw : ∀ p, w (-p) = star (w p)) (i : Fin 2) :
    packet10CurrentMultiplier (packet10DiscreteGradientSymbol (-p)) (w (-p)) i =
      star (packet10CurrentMultiplier (packet10DiscreteGradientSymbol p) (w p) i) := by
  rw [packet10CurrentMultiplier, packet10CurrentMultiplier,
    packet10DiscreteGradientSymbol_neg, hw p, packet10DiscreteCurrentSymbolNormSq_neg]
  simp

/-- The numerator and denominator in the height-current multiplier cancel exactly away from the
zero of the discrete gradient symbol. -/
theorem packet10CurrentMultiplier_reconstructs
    (d : Fin 2 → ℂ) (w : ℂ) (hden : packet10CurrentSymbolNormSq d ≠ 0) :
    ∑ i, star (d i) * packet10CurrentMultiplier d w i = w := by
  have hnum : (∑ i, star (d i) * d i) =
      (packet10CurrentSymbolNormSq d : ℂ) := by
    rw [packet10CurrentSymbolNormSq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      star (d i) * d i = d i * star (d i) := by ring
      _ = (Complex.normSq (d i) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      _ = ((‖d i‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
  have hdenC : (packet10CurrentSymbolNormSq d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  calc
    _ = (∑ i, star (d i) * d i) /
          (packet10CurrentSymbolNormSq d : ℂ) * w := by
      simp only [packet10CurrentMultiplier, div_eq_mul_inv]
      calc
        _ = ∑ i, (star (d i) * d i) *
              ((packet10CurrentSymbolNormSq d : ℂ)⁻¹ * w) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (∑ i, star (d i) * d i) *
              ((packet10CurrentSymbolNormSq d : ℂ)⁻¹ * w) := by rw [Finset.sum_mul]
        _ = _ := by ring
    _ = w := by rw [hnum]; field_simp

/-- Summation by parts in one lattice direction. Absolute summability of both translated
products is explicit, so the reindexing is valid for the linearly growing height functions in
the source once the rapidly decreasing current has been constructed. -/
theorem packet10_directionalSummationByParts
    (j g : Packet10Site → ℝ) (e : Packet10Site)
    (hshift : Summable (fun x => j x * g (x + e)))
    (hbase : Summable (fun x => j x * g x)) :
    (∑' x, (j (x - e) - j x) * g x) =
      ∑' x, j x * (g (x + e) - g x) := by
  have hleft : Summable (fun x => j (x - e) * g x) := by
    let f : Packet10Site → ℝ := fun x => j (x - e) * g x
    have hcomp : Summable (fun x => f (x + e)) := by
      simpa [f, add_sub_cancel_right] using hshift
    exact (Equiv.addRight e).summable_iff.mp hcomp
  have hreindex : (∑' x, j (x - e) * g x) = ∑' x, j x * g (x + e) := by
    simpa [Equiv.coe_addRight, add_sub_cancel_right, mul_ite] using
      ((Equiv.addRight e).tsum_eq (fun x => j (x - e) * g x)).symm
  calc
    _ = (∑' x, j (x - e) * g x) - ∑' x, j x * g x := by
      rw [← hleft.tsum_sub hbase]
      congr 1
      funext x
      ring
    _ = (∑' x, j x * g (x + e)) - ∑' x, j x * g x := by rw [hreindex]
    _ = ∑' x, j x * (g (x + e) - g x) := by
      rw [← hshift.tsum_sub hbase]
      congr 1
      funext x
      ring

/-- The deterministic east height increment is the negative indicator of orientation zero. -/
theorem packet10_eastHeightGradient_source
    (M : PlaneHoneycombMatching) (x : Packet10Site) :
    (matchingHeight M (x + (1, 0)) : ℝ) - matchingHeight M x =
      -((if M.val (blackVertex x) = 0 then (1 : ℝ) else 0)) := by
  rw [matchingHeight_east]
  simp [matchingEastStep]
  split_ifs <;> norm_num

/-- The deterministic north height increment is the negative indicator of orientation one at the
shifted black-triangle anchor, matching `eq:height-gradient-anchor-shift`. -/
theorem packet10_northHeightGradient_source
    (M : PlaneHoneycombMatching) (x : Packet10Site) :
    (matchingHeight M (x + (0, 1)) : ℝ) - matchingHeight M x =
      -((if M.val (blackVertex (x - (1, 0))) = 1 then (1 : ℝ) else 0)) := by
  have hanchor : M.val (whiteVertex x) = 1 ↔
      M.val (blackVertex (x - (1, 0))) = 1 := by
    have hcoord : x - (1, 0) + (1, 0) = x := by
      rcases x with ⟨a, b⟩
      simp
    have h := M.choice_neighbor_iff (blackVertex (x - (1, 0))) 1
    change M.val (whiteVertex (x - (1, 0) + (1, 0))) = 1 ↔
      M.val (blackVertex (x - (1, 0))) = 1 at h
    rw [hcoord] at h
    exact h
  rw [matchingHeight_north]
  simp [matchingNorthStep, hanchor]
  split_ifs <;> norm_num

/-- The east component of the height-current summation by parts is exactly the negative
orientation-zero edge source. The two summability hypotheses make both translated height sums
legitimate despite the linear growth of `matchingHeight`. -/
theorem packet10_eastHeightCurrentSource
    (M : PlaneHoneycombMatching) (j : Packet10Site → ℝ)
    (hshift : Summable (fun x : Packet10Site =>
      j x * (matchingHeight M (x + (1, 0)) : ℝ)))
    (hbase : Summable (fun x : Packet10Site => j x * (matchingHeight M x : ℝ))) :
    (∑' x : Packet10Site,
      (j (x - (1, 0)) - j x) * (matchingHeight M x : ℝ)) =
      -∑' x : Packet10Site,
        j x * (if M.val (blackVertex x) = 0 then (1 : ℝ) else 0) := by
  have hsbp := packet10_directionalSummationByParts j
    (fun x : Packet10Site => (matchingHeight M x : ℝ)) (1, 0) hshift hbase
  calc
    _ = ∑' x : Packet10Site,
        j x * ((matchingHeight M (x + (1, 0)) : ℝ) - matchingHeight M x) := by
          simpa using hsbp
    _ = ∑' x : Packet10Site,
        j x * (-(if M.val (blackVertex x) = 0 then (1 : ℝ) else 0)) := by
          apply tsum_congr
          intro x
          rw [packet10_eastHeightGradient_source]
    _ = -∑' x : Packet10Site,
        j x * (if M.val (blackVertex x) = 0 then (1 : ℝ) else 0) := by
          rw [← tsum_neg]
          apply tsum_congr
          intro x
          ring

/-- The north component has the anchor shift from `eq:height-gradient-anchor-shift`: after
reindexing, its source current is evaluated at `x + e₁` on the black vertex anchored at `x`. -/
theorem packet10_northHeightCurrentSource
    (M : PlaneHoneycombMatching) (j : Packet10Site → ℝ)
    (hshift : Summable (fun x : Packet10Site =>
      j x * (matchingHeight M (x + (0, 1)) : ℝ)))
    (hbase : Summable (fun x : Packet10Site => j x * (matchingHeight M x : ℝ))) :
    (∑' x : Packet10Site,
      (j (x - (0, 1)) - j x) * (matchingHeight M x : ℝ)) =
      -∑' x : Packet10Site,
        j (x + (1, 0)) *
          (if M.val (blackVertex x) = 1 then (1 : ℝ) else 0) := by
  have hsbp := packet10_directionalSummationByParts j
    (fun x : Packet10Site => (matchingHeight M x : ℝ)) (0, 1) hshift hbase
  let f : Packet10Site → ℝ := fun x =>
    j (x + (1, 0)) * (if M.val (blackVertex x) = 1 then (1 : ℝ) else 0)
  have hsource : (∑' x : Packet10Site,
      j x * (if M.val (blackVertex (x - (1, 0))) = 1 then (1 : ℝ) else 0)) =
      ∑' x : Packet10Site,
        j (x + (1, 0)) * (if M.val (blackVertex x) = 1 then (1 : ℝ) else 0) := by
    have hpoint (x : Packet10Site) :
        f (x + (-(1 : ℤ), (0 : ℤ))) =
          j x * (if M.val (blackVertex (x - (1, 0))) = 1 then (1 : ℝ) else 0) := by
      rcases x with ⟨a, b⟩
      simp [f, sub_eq_add_neg]
    calc
      _ = ∑' x : Packet10Site, f (x + (-(1 : ℤ), (0 : ℤ))) := by
        apply tsum_congr
        intro x
        exact (hpoint x).symm
      _ = ∑' x : Packet10Site, f x :=
        (Equiv.addRight (-(1 : ℤ), (0 : ℤ))).tsum_eq f
      _ = _ := by rfl
  calc
    _ = ∑' x : Packet10Site,
        j x * ((matchingHeight M (x + (0, 1)) : ℝ) - matchingHeight M x) := by
          simpa using hsbp
    _ = ∑' x : Packet10Site,
        j x * (-(if M.val (blackVertex (x - (1, 0))) = 1 then (1 : ℝ) else 0)) := by
          apply tsum_congr
          intro x
          rw [packet10_northHeightGradient_source]
    _ = -∑' x : Packet10Site,
        j x * (if M.val (blackVertex (x - (1, 0))) = 1 then (1 : ℝ) else 0) := by
          rw [← tsum_neg]
          apply tsum_congr
          intro x
          ring
    _ = -∑' x : Packet10Site,
        j (x + (1, 0)) * (if M.val (blackVertex x) = 1 then (1 : ℝ) else 0) := by
          rw [hsource]

end TiltedIsing.Impl.RG.Weak51

end
