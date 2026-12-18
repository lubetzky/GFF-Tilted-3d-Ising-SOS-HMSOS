-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input2InverseKernel
public import TiltedIsing.Impl.Dimers.TorusPressureMatchingDet

import Mathlib.Tactic

/-!
# The pattern terms of the four-seam formula in plane coordinates

This module is the second half of stage D of the proof of the weighted bulk local statistics input.
For a pattern of plane edges `(b i, u i)` with `u i = b i + honeycombOffset (o i)` inside a window
`|x| < (n + 3)/2`, the torus rows are `q i = squareTorusBlackRow n (b i)` and the torus targets are
`c i = q i + squareTorusFourierOffset n (o i) = squareTorusBlackRow n (u i)`. The theorem
`squareTorusTwistedPatternTerm_eq` shows that, for every side `n + 3` large enough that the window
fits, and every offsets `τ₁, τ₂ ∈ [0, 1]` with nonvanishing symbol on the tagged grid,

`∏ K (q i) (c i) * det [K⁻¹ (c j) (q i)] = ∏ w (o i) * det [taggedGreenSum (u j - b i)]`,

with the plane displacement `(u j .1 - b i .1, b i .2 - u j .2)` of `planeInverseKernel`. The proof
tracks the seam exactly: the raw representatives `ZMod.val` of a coordinate differ from the
integer by the wrap `(n + 3) * torusWrap x`, which `taggedGreenSum_add_mul` converts into powers of
the seam monodromies; these powers cancel against the seam factors of the weights `K (q i) (c i)`
as a diagonal gauge (Kenyon, Lectures on dimers, 2009, arXiv:0910.3129, §4).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The wrap of an integer coordinate: `1` for negative `x` and `0` otherwise. For `x` in the
window, the raw representative of `x` in `ZMod (n + 3)` is `x + (n + 3) * torusWrap x`. -/
def torusWrap (x : ℤ) : ℤ := if x < 0 then 1 else 0

/-- The window of coordinates `|x| < (n + 3) / 2`, in which the raw representative of a residue is
`x` or `x + (n + 3)` and the seam coordinate `-1` is distinguished. -/
def TorusWindow (n : ℕ) (x : ℤ) : Prop :=
  -((n + 3 : ℕ) : ℤ) < 2 * x ∧ 2 * x < ((n + 3 : ℕ) : ℤ)

theorem TorusWindow.neg {n : ℕ} {x : ℤ} (h : TorusWindow n x) : TorusWindow n (-x) := by
  unfold TorusWindow at *
  omega

/-- The torus row of a plane vertex `p`, in the reflected coordinates of
`squareTorusReflectedCoordinateEquiv`. -/
noncomputable def squareTorusBlackRow (n : ℕ) (p : HexCoord) :
    ZMod (n + 3) × ZMod (n + 3) :=
  ((p.1 : ZMod (n + 3)), -((p.2 : ZMod (n + 3))))

theorem squareTorusBlackRow_eq_reflected (n : ℕ) (p : HexCoord) :
    squareTorusBlackRow n p =
      squareTorusReflectedCoordinateEquiv n (QuotientAddGroup.mk p) := by
  simp [squareTorusBlackRow]

/-- The raw representative of an integer in the window. -/
theorem zmod_val_intCast_of_window (n : ℕ) (x : ℤ) (hx : TorusWindow n x) :
    (((x : ZMod (n + 3)).val : ℕ) : ℤ) = x + ((n + 3 : ℕ) : ℤ) * torusWrap x := by
  have : NeZero (n + 3) := ⟨by omega⟩
  rw [ZMod.val_intCast]
  unfold torusWrap
  obtain ⟨h1, h2⟩ := hx
  rcases lt_or_ge x 0 with h | h
  · simp only [h, ↓reduceIte]
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · simp only [not_lt.mpr h, ↓reduceIte]
    rw [Int.emod_eq_of_lt h (by omega)]
    ring

/-- The seam coordinate `n + 2 = -1` is the only residue of the window whose representative plus
one is the side. -/
theorem zmod_intCast_val_add_one_eq_iff (n : ℕ) (x : ℤ) (hx : TorusWindow n x) :
    (x : ZMod (n + 3)).val + 1 = n + 3 ↔ x = -1 := by
  have hv := zmod_val_intCast_of_window n x hx
  unfold torusWrap at hv
  obtain ⟨h1, h2⟩ := hx
  constructor
  · intro h
    have h' : (((x : ZMod (n + 3)).val : ℕ) : ℤ) + 1 = ((n + 3 : ℕ) : ℤ) := by exact_mod_cast h
    rcases lt_or_ge x 0 with hneg | hneg
    · simp only [hneg, ↓reduceIte] at hv
      omega
    · simp only [not_lt.mpr hneg, ↓reduceIte] at hv
      omega
  · intro h
    subst h
    simp only [show ((-1 : ℤ) < 0) from by omega, ↓reduceIte] at hv
    have : (((-1 : ℤ) : ZMod (n + 3)).val : ℤ) + 1 = ((n + 3 : ℕ) : ℤ) := by omega
    exact_mod_cast this

/-- The seam factor of a window coordinate, as a power of the monodromy. -/
theorem seamFactor_eq_zpow (n : ℕ) (x : ℤ) (hx : TorusWindow n x) (α : ℂ) :
    (if (x : ZMod (n + 3)).val + 1 = n + 3 then α else 1) =
      α ^ (torusWrap x - torusWrap (x + 1)) := by
  by_cases h : x = -1
  · subst h
    have hv := (zmod_intCast_val_add_one_eq_iff n (-1) hx).mpr rfl
    simp only [hv, ↓reduceIte]
    simp [torusWrap]
  · have hv : ¬ ((x : ZMod (n + 3)).val + 1 = n + 3) := fun h' =>
      h ((zmod_intCast_val_add_one_eq_iff n x hx).mp h')
    have h0 : torusWrap x - torusWrap (x + 1) = 0 := by
      unfold torusWrap
      split_ifs <;> omega
    simp only [hv, ↓reduceIte, h0, zpow_zero]

/-- The row of a displaced vertex is the row plus the reflected offset. -/
theorem squareTorusBlackRow_add_offset (n : ℕ) (p : HexCoord) (o : Fin 3) :
    squareTorusBlackRow n (p + honeycombOffset o) =
      squareTorusBlackRow n p + squareTorusFourierOffset n o := by
  fin_cases o
  · simp only [squareTorusBlackRow, honeycombOffset, squareTorusFourierOffset, Prod.ext_iff]
    simp
    ring
  · simp [squareTorusBlackRow, honeycombOffset, squareTorusFourierOffset]
  · simp [squareTorusBlackRow, honeycombOffset, squareTorusFourierOffset]

/-- The orientation weight is the plane edge weight of the corresponding edge. -/
theorem planeEdgeWeight_add_honeycombOffset (w : LiquidHoneycombWeights) (p : HexCoord)
    (o : Fin 3) : planeEdgeWeight w p (p + honeycombOffset o) = planeOrientationWeight w o := by
  fin_cases o <;>
    simp [planeEdgeWeight, honeycombOffset, planeOrientationWeight, Prod.ext_iff, sub_eq_add_neg]

/-- The tagged Green matrix at window vertices: the raw representatives become the plane
difference up to the wrap, which contributes the seam monodromies. -/
theorem squareTorusTaggedGreenMatrix_apply_window (n : ℕ) (w : LiquidHoneycombWeights)
    (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hnz : ∀ i < n + 3, ∀ j < n + 3,
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0) (x y : ℤ × ℤ)
    (hx₁ : TorusWindow n x.1) (hx₂ : TorusWindow n x.2) (hy₁ : TorusWindow n y.1)
    (hy₂ : TorusWindow n y.2) :
    squareTorusTaggedGreenMatrix n w τ₁ τ₂ ((x.1 : ZMod (n + 3)), (x.2 : ZMod (n + 3)))
        ((y.1 : ZMod (n + 3)), (y.2 : ZMod (n + 3))) =
      pressureTaggedTwist n τ₁ ^ (torusWrap x.1 - torusWrap y.1) *
        pressureTaggedTwist n τ₂ ^ (torusWrap x.2 - torusWrap y.2) *
        taggedGreenSum w (n + 3) τ₁ τ₂ (x.1 - y.1, x.2 - y.2) := by
  have h := taggedGreenSum_add_mul w n τ₁ τ₂ hτ₁ hτ₂ hnz (x.1 - y.1, x.2 - y.2)
    (torusWrap x.1 - torusWrap y.1, torusWrap x.2 - torusWrap y.2)
  simp only at h
  unfold squareTorusTaggedGreenMatrix
  simp only
  rw [zmod_val_intCast_of_window n _ hx₁, zmod_val_intCast_of_window n _ hx₂,
    zmod_val_intCast_of_window n _ hy₁, zmod_val_intCast_of_window n _ hy₂]
  rw [← h]
  congr 2 <;> ring

/-- The diagonal gauge: the seam powers of a pattern cancel. -/
theorem seam_gauge_cancel (α : ℂ) (hα : α ≠ 0) (s t : ℤ) :
    α ^ (s - t) * α ^ t * (α ^ s)⁻¹ = 1 := by
  have h1 : α ^ s ≠ 0 := zpow_ne_zero _ hα
  rw [zpow_sub₀ hα]
  field_simp

/-- The integer vector of the reflected coordinates of a plane vertex. -/
def blackVec (p : HexCoord) : ℤ × ℤ := (p.1, -p.2)

theorem squareTorusBlackRow_eq_cast (n : ℕ) (p : HexCoord) :
    squareTorusBlackRow n p =
      (((blackVec p).1 : ZMod (n + 3)), ((blackVec p).2 : ZMod (n + 3))) := by
  simp [squareTorusBlackRow, blackVec]

/-- The first seam factor of a pattern edge is a power of the monodromy. -/
theorem seamFactor_x_eq_zpow (n : ℕ) (p : HexCoord) (o : Fin 3) (hp : TorusWindow n p.1)
    (α : ℂ) :
    (if o = 1 ∧ (squareTorusBlackRow n p).1.val + 1 = n + 3 then α else 1) =
      α ^ (torusWrap p.1 - torusWrap (p + honeycombOffset o).1) := by
  fin_cases o
  · simp [honeycombOffset]
  · have h := seamFactor_eq_zpow n p.1 hp α
    simp only [squareTorusBlackRow, honeycombOffset]
    simpa using h
  · simp [honeycombOffset]

/-- The second seam factor of a pattern edge is a power of the monodromy. -/
theorem seamFactor_y_eq_zpow (n : ℕ) (p : HexCoord) (o : Fin 3) (hp : TorusWindow n p.2)
    (β : ℂ) :
    (if o = 0 ∧ (squareTorusBlackRow n p).2.val + 1 = n + 3 then β else 1) =
      β ^ (torusWrap (-p.2) - torusWrap (-(p + honeycombOffset o).2)) := by
  fin_cases o
  · show (if (0 : Fin 3) = 0 ∧ (squareTorusBlackRow n p).2.val + 1 = n + 3 then β else 1) =
      β ^ (torusWrap (-p.2) - torusWrap (-(p + honeycombOffset 0).2))
    have h := seamFactor_eq_zpow n (-p.2) hp.neg β
    have e : -(p + honeycombOffset 0).2 = -p.2 + 1 := by simp [honeycombOffset]; ring
    rw [e]
    simpa [squareTorusBlackRow] using h
  · simp [honeycombOffset]
  · simp [honeycombOffset]

/-- **Stage D3, exact form.** For a pattern of plane edges `(b i, u i = b i + honeycombOffset (o i))`
in the window of the side `n + 3`, the pattern term of the seam-twisted Kasteleyn matrix with
monodromies `pressureTaggedTwist n τ₁`, `pressureTaggedTwist n τ₂` is the product of the plane edge
weights times the determinant of the tagged Green sums at the plane displacements. The seam
factors cancel exactly. -/
theorem squareTorusTwistedPatternTerm_eq (n : ℕ) (w : LiquidHoneycombWeights) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hnz : ∀ i < n + 3, ∀ j < n + 3,
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0)
    {k : ℕ} (b u : Fin k → HexCoord) (o : Fin k → Fin 3)
    (hu : ∀ i, u i = b i + honeycombOffset (o i))
    (hwin : ∀ i, TorusWindow n (b i).1 ∧ TorusWindow n (b i).2 ∧ TorusWindow n (u i).1 ∧
      TorusWindow n (u i).2) :
    (∏ i, squareTorusTwistedKasteleynMatrix n w (pressureTaggedTwist n τ₁)
        (pressureTaggedTwist n τ₂) (squareTorusBlackRow n (b i))
        (squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i))) *
      Matrix.det (Matrix.of fun i j => (squareTorusTwistedKasteleynMatrix n w
        (pressureTaggedTwist n τ₁) (pressureTaggedTwist n τ₂))⁻¹
          (squareTorusBlackRow n (b j) + squareTorusFourierOffset n (o j))
          (squareTorusBlackRow n (b i))) =
      (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
        Matrix.det (Matrix.of fun i j =>
          taggedGreenSum w (n + 3) τ₁ τ₂ ((u j).1 - (b i).1, (b i).2 - (u j).2)) := by
  set α := pressureTaggedTwist n τ₁ with hαdef
  set β := pressureTaggedTwist n τ₂ with hβdef
  have hα : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hαdef, pressureTaggedTwist_norm]; exact one_ne_zero)
  have hβ : β ≠ 0 := norm_ne_zero_iff.mp (by rw [hβdef, pressureTaggedTwist_norm]; exact one_ne_zero)
  -- the weights
  have hK : ∀ i, squareTorusTwistedKasteleynMatrix n w α β (squareTorusBlackRow n (b i))
      (squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i)) =
      (planeEdgeWeight w (b i) (u i) : ℂ) *
        (α ^ (torusWrap (b i).1 - torusWrap (u i).1) *
          β ^ (torusWrap (-(b i).2) - torusWrap (-(u i).2))) := by
    intro i
    obtain ⟨h1, h2, -, -⟩ := hwin i
    rw [squareTorusTwistedKasteleynMatrix_offsetEntry, hu i, planeEdgeWeight_add_honeycombOffset,
      seamFactor_x_eq_zpow n (b i) (o i) h1 α, seamFactor_y_eq_zpow n (b i) (o i) h2 β]
    ring
  -- the inverse
  have hinv := squareTorusTwistedKasteleynMatrix_inv_eq_taggedGreen n w τ₁ τ₂ hτ₁ hτ₂ hnz
  have hc : ∀ j, squareTorusBlackRow n (b j) + squareTorusFourierOffset n (o j) =
      squareTorusBlackRow n (u j) := fun j => by
    rw [hu j, squareTorusBlackRow_add_offset]
  have hG : ∀ i j, squareTorusTaggedGreenMatrix n w τ₁ τ₂ (squareTorusBlackRow n (u j))
      (squareTorusBlackRow n (b i)) =
      (α ^ (torusWrap (u j).1) * β ^ (torusWrap (-(u j).2))) *
        ((α ^ (torusWrap (b i).1) * β ^ (torusWrap (-(b i).2)))⁻¹ *
          taggedGreenSum w (n + 3) τ₁ τ₂ ((u j).1 - (b i).1, (b i).2 - (u j).2)) := by
    intro i j
    obtain ⟨hb1, hb2, -, -⟩ := hwin i
    obtain ⟨-, -, hu1, hu2⟩ := hwin j
    rw [squareTorusBlackRow_eq_cast n (u j), squareTorusBlackRow_eq_cast n (b i),
      squareTorusTaggedGreenMatrix_apply_window n w τ₁ τ₂ hτ₁ hτ₂ hnz (blackVec (u j))
        (blackVec (b i)) hu1 hu2.neg hb1 hb2.neg]
    have e1 : ((blackVec (u j)).1 - (blackVec (b i)).1, (blackVec (u j)).2 - (blackVec (b i)).2) =
        ((u j).1 - (b i).1, (b i).2 - (u j).2) := by
      simp only [blackVec]
      ext
      · simp
      · simp; ring
    rw [e1, zpow_sub₀ hα, zpow_sub₀ hβ]
    simp only [blackVec, mul_inv]
    ring
  -- the gauge
  obtain ⟨A, hA⟩ : ∃ A : Fin k → ℂ, ∀ j,
      A j = α ^ (torusWrap (u j).1) * β ^ (torusWrap (-(u j).2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin k → ℂ, ∀ i,
      B i = (α ^ (torusWrap (b i).1) * β ^ (torusWrap (-(b i).2)))⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin k → Fin k → ℂ, ∀ i j,
      g i j = taggedGreenSum w (n + 3) τ₁ τ₂ ((u j).1 - (b i).1, (b i).2 - (u j).2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin k → ℂ, ∀ i, W i = (planeEdgeWeight w (b i) (u i) : ℂ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin k → ℂ, ∀ i, S i =
      α ^ (torusWrap (b i).1 - torusWrap (u i).1) *
        β ^ (torusWrap (-(b i).2) - torusWrap (-(u i).2)) := ⟨_, fun _ => rfl⟩
  have hcancel : ∀ i, S i * A i * B i = 1 := by
    intro i
    have h1 := seam_gauge_cancel α hα (torusWrap (b i).1) (torusWrap (u i).1)
    have h2 := seam_gauge_cancel β hβ (torusWrap (-(b i).2)) (torusWrap (-(u i).2))
    rw [hS, hA, hB, mul_inv]
    calc _ = (α ^ (torusWrap (b i).1 - torusWrap (u i).1) * α ^ torusWrap (u i).1 *
          (α ^ torusWrap (b i).1)⁻¹) *
        (β ^ (torusWrap (-(b i).2) - torusWrap (-(u i).2)) * β ^ torusWrap (-(u i).2) *
          (β ^ torusWrap (-(b i).2))⁻¹) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hmat : (Matrix.of fun i j => (squareTorusTwistedKasteleynMatrix n w α β)⁻¹
          (squareTorusBlackRow n (b j) + squareTorusFourierOffset n (o j))
          (squareTorusBlackRow n (b i))) = Matrix.of fun i j => A j * (B i * g i j) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [hinv, hc j, hG i j, hA, hB, hg]
  have hdet : Matrix.det (Matrix.of fun i j => A j * (B i * g i j)) =
      (∏ j, A j) * ((∏ i, B i) * Matrix.det (Matrix.of g)) :=
    (Matrix.det_mul_row A (Matrix.of fun i j => B i * g i j)).trans
      (congrArg ((∏ i, A i) * ·) (Matrix.det_mul_column B (Matrix.of g)))
  have hprod : (∏ i, squareTorusTwistedKasteleynMatrix n w α β (squareTorusBlackRow n (b i))
        (squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i))) =
      (∏ i, W i) * ∏ i, S i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hK i, hW, hS]
  have hdetg : Matrix.det (Matrix.of fun i j =>
      taggedGreenSum w (n + 3) τ₁ τ₂ ((u j).1 - (b i).1, (b i).2 - (u j).2)) =
      Matrix.det (Matrix.of g) := by
    congr 1
    ext i j
    simp [hg]
  rw [hmat, hdet, hprod, hdetg]
  have h1 : (∏ i, S i) * ((∏ j, A j) * ∏ i, B i) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [← mul_assoc]; exact hcancel i
  have hWW : (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) = ∏ i, W i := by
    simp [hW]
  rw [hWW]
  calc (∏ i, W i) * (∏ i, S i) * ((∏ j, A j) * ((∏ i, B i) * Matrix.det (Matrix.of g))) =
      (∏ i, W i) * (((∏ i, S i) * ((∏ j, A j) * ∏ i, B i)) * Matrix.det (Matrix.of g)) := by ring
    _ = _ := by rw [h1, one_mul]

end TiltedIsing.Impl.Dimers

end
