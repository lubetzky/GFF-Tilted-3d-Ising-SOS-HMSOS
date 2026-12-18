-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleAngular
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardChains
import Mathlib.Tactic

/-! # Explicit free-bubble chains for the general-lattice Ward limit -/

public section

open Filter Topology

namespace TiltedIsing.Impl.RG

/-- At fixed invertible periods and nonzero transfer, the exact bubble limit passes
through the ordered chain of each fixed length. -/
theorem referenceLatticeCutoffOrderedChain_tendsto_explicit
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (p : ℤ × ℤ) (hp : p ≠ 0) (scale v : ℂ) (r : ℕ) (a b : Bool) :
    Tendsto (fun N => referenceDensityAlternatingChain
      (fun ω => -scale * referenceLatticeTorusBubble χ B hB N ω p) v r a b)
      atTop (𝓝 (referenceDensityAlternatingChain
        (fun ω => -scale * referenceLatticeExplicitBubble B ω p) v r a b)) :=
  referenceDensityAlternatingChain_tendsto _ _ v
    (fun ω => (referenceLatticeTorusBubble_tendsto_explicit χ B hB ω p hp).const_mul (-scale))
    r a b

/-- The norm of every nonzero-transfer explicit chiral bubble is (1/(4π)),
independently of the periods and chirality. -/
theorem norm_referenceLatticeExplicitBubble (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (p : ℤ × ℤ) (hp : p ≠ 0) (ω : Bool) :
    ‖referenceLatticeExplicitBubble B ω p‖ = (4 * Real.pi)⁻¹ := by
  have hpos := norm_pos_iff.mpr (referenceLatticePeriodicComplexMomentum_ne_zero B hB hp)
  rw [referenceLatticeExplicitBubble, norm_div, norm_mul, referenceLatticeDiracDispersion_norm,
    referenceLatticeDiracDispersion_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

/-- The two opposite chiral bubbles in the ordered chain give the mixed Ward
multiplier after summation. The scale retains the physical covariance normalization.

Statement (–T5, –(5), §5.7.2 [`sec:height-covariance`]).
This free-chain identity uses the actual periodic momentum at fixed invertible
periods, requires a nonzero transfer, and sums all interaction orders when the
geometric ratio has norm below one. -/
theorem referenceLatticeExplicitBubble_mixedChain_hasSum_ward
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (p : ℤ × ℤ) (hp : p ≠ 0) (scale v : ℂ) (a : Bool)
    (h : ‖(scale / ((4 * Real.pi : ℝ) : ℂ)) * v‖ < 1) :
    let c := scale / ((4 * Real.pi : ℝ) : ℂ)
    let β ω := -scale * referenceLatticeExplicitBubble B ω p
    let τv := -(c * v)
    HasSum (fun r => referenceDensityAlternatingChain β v r a (!a))
      (-(c * τv) / (1 - τv ^ 2)) := by
  intro c β τv
  have hπ : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hD (ω : Bool) := referenceLatticePeriodicDiracDispersion_ne_zero B hB ω hp
  have hProd : β a * β (!a) = c ^ 2 := by
    simp only [β, c, referenceLatticeExplicitBubble, Bool.not_not]
    field_simp [hπ, hD]
  have hFactor : β a * β (!a) * v ^ 2 = τv ^ 2 := by
    rw [hProd]
    dsimp only [τv]
    ring
  have hq : ‖β a * β (!a) * v ^ 2‖ < 1 := by
    rw [hFactor, norm_pow]
    change ‖-(c * v)‖ ^ 2 < 1
    rw [norm_neg]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have hh := referenceDensityAlternatingChain_mixed_hasSum β v a hq
  rw [hFactor, hProd, show c ^ 2 * v = -(c * τv) by dsimp only [τv]; ring] at hh
  exact hh

end TiltedIsing.Impl.RG
