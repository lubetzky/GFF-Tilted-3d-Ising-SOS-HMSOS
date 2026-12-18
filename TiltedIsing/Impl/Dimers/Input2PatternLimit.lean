-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input2PatternTerm
public import TiltedIsing.Impl.Dimers.Input2GreenLimit

import Mathlib.Tactic

/-!
# The limit of the four pattern terms

This module finishes stage D of the proof of the weighted bulk local statistics input. It
identifies each of the four seam twists `τ : Bool × Bool` with the pair of tagged offsets
`(seamTagOffset n τ.1, seamTagOffset n τ.2) ∈ {0, 1/2}²` (the pairing depends on the parity of
`n + 3`, `pressureTaggedTwist_realizes_seam`), shows that the pattern term
`squareTorusPatternTerm n w τ b o` of the four-seam formula
(`squareTorusPatternProbability_eq_fourSeam`) equals the exact expression of
`squareTorusTwistedPatternTerm_eq` for every large side, and proves that along the subsequence of
`exists_strictMono_seamGreen_limit` all four pattern terms have the same limit, the product of the
plane edge weights times the determinant of the plane inverse kernel.

The tagged offsets vary with the parity of the side along the subsequence, so the limit of the tagged
sums at the four offset pairs is used for all four pairs at once (`taggedGreenSum_seamTagOffset_tendsto`).
This is the conclusion of Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006
(arXiv:math-ph/0311005), §4.3, before the passage to the plane measure.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open Filter
open scoped BigOperators Topology

/-- The tagged offset in `{0, 1/2}` realizing the seam sign `t` for the side `n + 3`. -/
noncomputable def seamTagOffset (n : ℕ) (t : Bool) : ℝ :=
  Classical.choose (pressureTaggedTwist_realizes_seam n t)

theorem seamTagOffset_cases (n : ℕ) (t : Bool) : seamTagOffset n t = 0 ∨ seamTagOffset n t = 1 / 2 :=
  (Classical.choose_spec (pressureTaggedTwist_realizes_seam n t)).1

theorem seamTagOffset_mem (n : ℕ) (t : Bool) : seamTagOffset n t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases seamTagOffset_cases n t with h | h <;> rw [h] <;> norm_num

theorem pressureTaggedTwist_seamTagOffset (n : ℕ) (t : Bool) :
    pressureTaggedTwist n (seamTagOffset n t) = squareTorusSeamSign t :=
  (Classical.choose_spec (pressureTaggedTwist_realizes_seam n t)).2

/-- The four seam-twisted matrices are the twisted matrices at the tagged monodromies. -/
theorem squareTorusSeamKasteleynMatrix_eq_twisted (n : ℕ) (w : LiquidHoneycombWeights)
    (τ : Bool × Bool) :
    squareTorusSeamKasteleynMatrix n w τ = squareTorusTwistedKasteleynMatrix n w
      (pressureTaggedTwist n (seamTagOffset n τ.1)) (pressureTaggedTwist n (seamTagOffset n τ.2)) := by
  simp only [squareTorusSeamKasteleynMatrix, pressureTaggedTwist_seamTagOffset]

/-- The pattern term of the seam twist `τ` in the four-seam formula
`squareTorusPatternProbability_eq_fourSeam`, for the pattern with rows `squareTorusBlackRow n (b i)`
and targets `squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i)`. -/
noncomputable def squareTorusPatternTerm (n : ℕ) (w : LiquidHoneycombWeights) (τ : Bool × Bool)
    {k : ℕ} (b : Fin k → HexCoord) (o : Fin k → Fin 3) : ℂ :=
  (∏ i, squareTorusSeamKasteleynMatrix n w τ (squareTorusBlackRow n (b i))
      (squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i))) *
    Matrix.det (Matrix.of fun i j => (squareTorusSeamKasteleynMatrix n w τ)⁻¹
      (squareTorusBlackRow n (b j) + squareTorusFourierOffset n (o j))
      (squareTorusBlackRow n (b i)))

/-- Stage C for plane patterns: the free torus probability that the matching sends each row
`squareTorusBlackRow n (b i)` to `squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i)`
is the four-seam combination of the pattern terms `squareTorusPatternTerm`. -/
theorem squareTorusPatternProbability_eq_fourSeam_patternTerm (n : ℕ) (w : LiquidHoneycombWeights)
    (hInput : HoneycombTorusParitySignInput)
    (hdet : ∀ τ : Bool × Bool, IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix n w τ)))
    {k : ℕ} (b : Fin k → HexCoord) (o : Fin k → Fin 3)
    (hq : Function.Injective fun i => squareTorusBlackRow n (b i)) :
    (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (squareTorusBlackRow n (b i)) =
            squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i)),
        (freeSquareTorusPMF n w M).toReal : ℝ)) : ℂ) =
      ∑ τ : Bool × Bool, squareTorusFourSeamWeight n w hInput τ *
        squareTorusPatternTerm n w τ b o :=
  squareTorusPatternProbability_eq_fourSeam hInput hdet hq _

/-- **Stage D3 for the four seams.** If `K_τ` is invertible and the pattern fits in the window,
the pattern term of `τ` is the product of the plane edge weights times the determinant of the tagged
Green sums at the offsets `seamTagOffset n τ.1`, `seamTagOffset n τ.2`. -/
theorem squareTorusPatternTerm_eq (n : ℕ) (w : LiquidHoneycombWeights) (τ : Bool × Bool)
    (hdet : IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix n w τ)))
    {k : ℕ} (b u : Fin k → HexCoord) (o : Fin k → Fin 3)
    (hu : ∀ i, u i = b i + honeycombOffset (o i))
    (hwin : ∀ i, TorusWindow n (b i).1 ∧ TorusWindow n (b i).2 ∧ TorusWindow n (u i).1 ∧
      TorusWindow n (u i).2) :
    squareTorusPatternTerm n w τ b o =
      (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
        Matrix.det (Matrix.of fun i j => taggedGreenSum w (n + 3) (seamTagOffset n τ.1)
          (seamTagOffset n τ.2) ((u j).1 - (b i).1, (b i).2 - (u j).2)) := by
  rw [squareTorusSeamKasteleynMatrix_eq_twisted] at hdet
  have hnz := kasteleynSymbol_tagged_ne_zero_of_isUnit_det n w _ _ hdet
  unfold squareTorusPatternTerm
  rw [squareTorusSeamKasteleynMatrix_eq_twisted]
  exact squareTorusTwistedPatternTerm_eq n w _ _ (seamTagOffset_mem n _) (seamTagOffset_mem n _)
    hnz b u o hu hwin

/-- Residues of two window integers agree only if the integers do. -/
theorem intCast_injective_of_window (n : ℕ) {x y : ℤ} (hx : TorusWindow n x)
    (hy : TorusWindow n y) (h : (x : ZMod (n + 3)) = (y : ZMod (n + 3))) : x = y := by
  have hd : ((n + 3 : ℕ) : ℤ) ∣ x - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

/-- Distinct window vertices have distinct torus rows. -/
theorem squareTorusBlackRow_injective_of_window (n : ℕ) {k : ℕ} (b : Fin k → HexCoord)
    (hb : Function.Injective b) (hwin : ∀ i, TorusWindow n (b i).1 ∧ TorusWindow n (b i).2) :
    Function.Injective fun i => squareTorusBlackRow n (b i) := by
  intro i j h
  apply hb
  simp only [squareTorusBlackRow, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext (intCast_injective_of_window n (hwin i).1 (hwin j).1 h.1)
    (intCast_injective_of_window n (hwin i).2 (hwin j).2 h.2)

/-- For every fixed window vertex coordinate, the window holds for all large sides. -/
theorem eventually_torusWindow {φ : ℕ → ℕ} (hφ : StrictMono φ) (x : ℤ) :
    ∀ᶠ j in atTop, TorusWindow (φ j) x := by
  filter_upwards [tendsto_atTop.mp hφ.tendsto_atTop (2 * x.natAbs + 1)] with j hj
  unfold TorusWindow
  push_cast
  omega

/-- The tagged Green sums at the offsets realizing the four seams converge to the free Green
kernel, although the pairing of seams with offsets changes with the parity of the side. -/
theorem taggedGreenSum_seamTagOffset_tendsto (w : LiquidHoneycombWeights) (φ : ℕ → ℕ)
    (hlim : ∀ τ₁ τ₂ : ℝ, (τ₁ = 0 ∨ τ₁ = 1 / 2) → (τ₂ = 0 ∨ τ₂ = 1 / 2) → ∀ x : ℤ × ℤ,
      Tendsto (fun j => taggedGreenSum w (φ j + 3) τ₁ τ₂ x) atTop (𝓝 (freeGreenKernel w x)))
    (t : Bool × Bool) (x : ℤ × ℤ) :
    Tendsto (fun j => taggedGreenSum w (φ j + 3) (seamTagOffset (φ j) t.1)
      (seamTagOffset (φ j) t.2) x) atTop (𝓝 (freeGreenKernel w x)) := by
  let off : Bool → ℝ := fun s => if s then 1 / 2 else 0
  have hoff : ∀ s, off s = 0 ∨ off s = 1 / 2 := by
    intro s
    cases s <;> simp [off]
  have hcases : ∀ n : ℕ, ∀ s : Bool, ∃ s' : Bool, seamTagOffset n s = off s' := by
    intro n s
    rcases seamTagOffset_cases n s with h | h
    · exact ⟨false, by simp [off, h]⟩
    · exact ⟨true, by simp [off, h]⟩
  rw [tendsto_def]
  intro U hU
  have hall : ∀ᶠ j in atTop, ∀ s : Bool × Bool,
      taggedGreenSum w (φ j + 3) (off s.1) (off s.2) x ∈ U := by
    rw [Filter.eventually_all]
    intro s
    exact hlim _ _ (hoff _) (hoff _) x hU
  filter_upwards [hall] with j hj
  obtain ⟨s₁, h₁⟩ := hcases (φ j) t.1
  obtain ⟨s₂, h₂⟩ := hcases (φ j) t.2
  rw [Set.mem_preimage, h₁, h₂]
  exact hj (s₁, s₂)

/-- **Stage D, limit form.** For every pattern of plane edges `(b i, u i = b i + honeycombOffset (o i))`
and for every seam twist `τ`, the pattern term of `τ` tends along `φ` to the product of the plane
edge weights times the determinant of the plane inverse kernel; the limit does not depend on `τ`. -/
theorem squareTorusPatternTerm_tendsto (w : LiquidHoneycombWeights) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hdet : ∀ j : ℕ, ∀ τ : Bool × Bool,
      IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix (φ j) w τ)))
    (hlim : ∀ τ₁ τ₂ : ℝ, (τ₁ = 0 ∨ τ₁ = 1 / 2) → (τ₂ = 0 ∨ τ₂ = 1 / 2) → ∀ x : ℤ × ℤ,
      Tendsto (fun j => taggedGreenSum w (φ j + 3) τ₁ τ₂ x) atTop (𝓝 (freeGreenKernel w x)))
    {k : ℕ} (b u : Fin k → HexCoord) (o : Fin k → Fin 3)
    (hu : ∀ i, u i = b i + honeycombOffset (o i)) (τ : Bool × Bool) :
    Tendsto (fun j => squareTorusPatternTerm (φ j) w τ b o) atTop
      (𝓝 ((∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
        Matrix.det (Matrix.of fun i j => planeInverseKernel w (u j) (b i)))) := by
  have hwin : ∀ᶠ j in atTop, ∀ i, TorusWindow (φ j) (b i).1 ∧ TorusWindow (φ j) (b i).2 ∧
      TorusWindow (φ j) (u i).1 ∧ TorusWindow (φ j) (u i).2 := by
    rw [Filter.eventually_all]
    intro i
    exact (eventually_torusWindow hφ _).and ((eventually_torusWindow hφ _).and
      ((eventually_torusWindow hφ _).and (eventually_torusWindow hφ _)))
  have hT : Tendsto (fun j => (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
      Matrix.det (Matrix.of fun i i' => taggedGreenSum w (φ j + 3) (seamTagOffset (φ j) τ.1)
        (seamTagOffset (φ j) τ.2) ((u i').1 - (b i).1, (b i).2 - (u i').2))) atTop
      (𝓝 ((∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
        Matrix.det (Matrix.of fun i i' => planeInverseKernel w (u i') (b i)))) := by
    refine Tendsto.const_mul _ ?_
    have hmat : Tendsto (fun j => (Matrix.of fun i i' => taggedGreenSum w (φ j + 3)
        (seamTagOffset (φ j) τ.1) (seamTagOffset (φ j) τ.2)
          ((u i').1 - (b i).1, (b i).2 - (u i').2) : Matrix (Fin k) (Fin k) ℂ)) atTop
        (𝓝 (Matrix.of fun i i' => planeInverseKernel w (u i') (b i))) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun i' => ?_
      exact taggedGreenSum_seamTagOffset_tendsto w φ hlim τ _
    exact ((continuous_id.matrix_det : Continuous fun M : Matrix (Fin k) (Fin k) ℂ =>
      Matrix.det M).tendsto _).comp hmat
  refine hT.congr' ?_
  filter_upwards [hwin] with j hj
  exact (squareTorusPatternTerm_eq (φ j) w τ (hdet j τ) b u o hu hj).symm

/-- **Stage D, packaged.** There is a strictly increasing sequence `φ` of torus parameters along
which all four seam-twisted Kasteleyn matrices are invertible and, for every pattern of plane edges
and every seam twist, the pattern term of the four-seam formula converges to the product of the
plane edge weights times the determinant of the plane inverse kernel. -/
theorem exists_strictMono_squareTorusPatternTerm_tendsto (w : LiquidHoneycombWeights) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ j : ℕ, ∀ τ : Bool × Bool,
        IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix (φ j) w τ))) ∧
      ∀ {k : ℕ} (b u : Fin k → HexCoord) (o : Fin k → Fin 3),
        (∀ i, u i = b i + honeycombOffset (o i)) → ∀ τ : Bool × Bool,
          Tendsto (fun j => squareTorusPatternTerm (φ j) w τ b o) atTop
            (𝓝 ((∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
              Matrix.det (Matrix.of fun i j => planeInverseKernel w (u j) (b i)))) := by
  obtain ⟨φ, hφ, hdet, hlim⟩ := exists_strictMono_seamGreen_limit w
  exact ⟨φ, hφ, hdet, fun b u o hu τ =>
    squareTorusPatternTerm_tendsto w φ hφ hdet hlim b u o hu τ⟩

end TiltedIsing.Impl.Dimers

end
