-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointAggregate
public import TiltedIsing.Impl.RG.MultiscaleRecursion
import Mathlib.Tactic

/-! # All anchored spatial moments from the positive tree weight

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. An anchored tuple has total relative
length at most its degree times the square of its support-tree length.
Every fixed polynomial is therefore paid by an unused positive exponent.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- All relative positions of an anchored tuple are controlled by its
actual support tree. The coefficient and its enumeration are irrelevant. -/
theorem initialEndpoint_anchoredLength_le_support (k : ℕ)
    (α : Fin (k+1) → Fin 4) (x : RGAnchoredPositionTuple k) :
    rgAnchoredTupleLength x ≤ (k+1 : ℝ) *
      anchoredTreeLength (Finset.univ.image (initialEndpoint_originalTuple α x.1)) ^ 2 := by
  let v := initialEndpoint_originalTuple α x.1
  let S := Finset.univ.image v
  have hm (i : Fin (k+1)) : v i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have ht : 0 ≤ anchoredTreeLength S := by
    simpa only [initialEndpoint_stretchedDistance, sub_self, norm_zero, Real.sqrt_zero] using
      initialEndpoint_stretchedDistance_le_support S (v 0) (v 0) (hm 0) (hm 0)
  have hi (i : Fin (k+1)) : momentumNorm (((x.1 i).1 : ℝ), ((x.1 i).2 : ℝ)) ≤
      anchoredTreeLength S ^ 2 := by
    have hd := initialEndpoint_stretchedDistance_le_support S (v i) (v 0) (hm i) (hm 0)
    have he : ‖firstTreeOccurrencePosition (v i) - firstTreeOccurrencePosition (v 0)‖ =
        momentumNorm (((x.1 i).1 : ℝ), ((x.1 i).2 : ℝ)) := by
      simp [v, initialEndpoint_originalTuple, firstTreeOccurrencePosition, x.property,
        momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]
    unfold initialEndpoint_stretchedDistance at hd
    rw [he] at hd
    have hs := Real.sq_sqrt (momentumNorm_nonneg (((x.1 i).1 : ℝ), ((x.1 i).2 : ℝ)))
    have hz := Real.sqrt_nonneg (momentumNorm (((x.1 i).1 : ℝ), ((x.1 i).2 : ℝ)))
    nlinarith
  unfold rgAnchoredTupleLength
  calc
    _ ≤ ∑ _ : Fin (k+1), anchoredTreeLength S ^ 2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp [S,v]

/-- Explicit moment cost, chosen before the inverse temperature. -/
@[expose] noncomputable def initialEndpoint_anchoredMomentCost (k r : ℕ) (η : ℝ) : ℝ :=
  (k+1 : ℝ)^r * ((Nat.factorial (2*r) : ℝ) / η^(2*r)) * Real.exp η

/-- An arbitrary positive tree-length reserve pays every anchored moment. -/
theorem initialEndpoint_anchoredMoment_le (k r : ℕ) (η : ℝ) (hη : 0 < η)
    (α : Fin (k+1) → Fin 4) (x : RGAnchoredPositionTuple k) :
    (1 + rgAnchoredTupleLength x)^r ≤ initialEndpoint_anchoredMomentCost k r η *
      Real.exp (η * anchoredTreeLength
        (Finset.univ.image (initialEndpoint_originalTuple α x.1))) := by
  let S := Finset.univ.image (initialEndpoint_originalTuple α x.1)
  let t := anchoredTreeLength S
  have hm : initialEndpoint_originalTuple α x.1 0 ∈ S :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _,rfl⟩
  have ht : 0 ≤ t := by
    simpa only [initialEndpoint_stretchedDistance, sub_self, norm_zero, Real.sqrt_zero] using
      initialEndpoint_stretchedDistance_le_support S _ _ hm hm
  have hl := initialEndpoint_anchoredLength_le_support k α x
  have hn : (1 : ℝ) ≤ (k+1 : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
  have hpoly : 1 + rgAnchoredTupleLength x ≤ (k+1 : ℝ) * (1+t)^2 := by
    dsimp only [S,t] at *
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (k+1 : ℝ) by positivity) ht]
  have hlen : 0 ≤ rgAnchoredTupleLength x :=
    Finset.sum_nonneg (fun i _ => momentumNorm_nonneg _)
  calc
    _ ≤ ((k+1 : ℝ) * (1+t)^2)^r := pow_le_pow_left₀ (by linarith) hpoly r
    _ = (k+1 : ℝ)^r * (1+t)^(2*r) := by rw [mul_pow, pow_mul]
    _ ≤ (k+1 : ℝ)^r *
        (((Nat.factorial (2*r) : ℝ) / η^(2*r)) * Real.exp (η*(1+t))) :=
      mul_le_mul_of_nonneg_left (initialEndpoint_polynomialMoment (2*r) η (1+t) hη (by linarith))
        (by positivity)
    _ = _ := by
      rw [show η*(1+t) = η + η*t by ring, Real.exp_add]
      unfold initialEndpoint_anchoredMomentCost
      dsimp only [t,S]
      ring

end TiltedIsing.Impl.RG
