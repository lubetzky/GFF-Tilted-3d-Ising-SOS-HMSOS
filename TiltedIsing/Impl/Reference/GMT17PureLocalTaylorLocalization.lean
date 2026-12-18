-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDirectionalSites
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLifts
public import TiltedIsing.Impl.Reference.GMT17PureLocalStretchImageRows
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-!
# Signed localization on the finite jet-site algebra

The ordered quartic subtraction and the rooted quadratic affine subtraction
are realized by grid sums with explicit derivative sites. This is the signed
word-level step of the construction, using the Taylor subtraction
of the proof of Lemma 5.19 [`lem:all-order-reference-sampling`] and GMT20 (6.37), arXiv:1904.07526.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

variable (c0 : ℝ)

/-- Readout of a translated field with a fixed smooth cutoff and an additional
momentum factor, which may be the constant one. -/
noncomputable def translatedTaylorField (L : ℝ) (plus : Bool) (w : ℤˣ)
    (m F : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : Alg (irDim c0 L) :=
  ∑ n ∈ irModes c0 L,
    (let q := adaptedMode L n
     ((L : ℂ) ^ 2)⁻¹ * m q * signedProbePhase plus q x * F q) • phiMode c0 L plus n w

/-- Jet representative of the first Taylor difference of one field. -/
noncomputable def firstTaylorJetField (L : ℝ) (N : ℕ) (plus : Bool) (w : ℤˣ)
    (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) : Algebra (taylorJetDim N) :=
  ∑ j : Fin N × Fin N,
    fourierProbeRow c0 L N plus (firstTaylorProbeMultiplier L plus m x d) j •
      directionalJetOne N plus (j, w) d

/-- Jet representative of the affine Taylor difference of one field. -/
noncomputable def secondTaylorJetField (L : ℝ) (N : ℕ) (plus : Bool) (w : ℤˣ)
    (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) : Algebra (taylorJetDim N) :=
  ∑ j : Fin N × Fin N,
    fourierProbeRow c0 L N plus (secondTaylorProbeMultiplier L plus m x d) j •
      directionalJetTwo N plus (j, w) d

private theorem signedProbePhase_add_displacement (plus : Bool) (q x d : ℝ × ℝ) :
    signedProbePhase plus q (x + d) =
      signedProbePhase plus q x * Complex.exp (directionalProbe plus d q) := by
  cases plus <;> simp only [signedProbePhase, directionalProbe, Bool.false_eq_true,
    ite_false, ite_true, ← Complex.exp_add]
  all_goals
    congr 1
    simp only [momentumPairing, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
    ring

/-- The first replacement reads out to the exact signed field difference. -/
theorem taylorJetReadout_firstTaylorJetField (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) :
    taylorJetReadout c0 L N (firstTaylorJetField c0 L N plus w m x d) =
      translatedTaylorField c0 L plus w m 1 (x + d) -
        translatedTaylorField c0 L plus w m 1 x := by
  simp only [firstTaylorJetField, map_sum, map_smul, taylorJetReadout_directionalJetOne]
  rw [← firstTaylorProbe_eq_gridSum c0 L N hN hgrid plus w m x d]
  simp only [translatedTaylorField, Pi.one_apply, mul_one, ← Finset.sum_sub_distrib, ← sub_smul,
    signedProbePhase_add_displacement]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  ring

/-- The second replacement reads out to the exact affine field remainder. -/
theorem taylorJetReadout_secondTaylorJetField (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) :
    taylorJetReadout c0 L N (secondTaylorJetField c0 L N plus w m x d) =
      translatedTaylorField c0 L plus w m 1 (x + d) -
        translatedTaylorField c0 L plus w m 1 x -
        translatedTaylorField c0 L plus w m (directionalProbe plus d) x := by
  simp only [secondTaylorJetField, map_sum, map_smul, taylorJetReadout_directionalJetTwo]
  rw [← secondTaylorProbe_eq_gridSum c0 L N hN hgrid plus w m x d]
  simp only [translatedTaylorField, Pi.one_apply, mul_one, ← Finset.sum_sub_distrib, ← sub_smul,
    signedProbePhase_add_displacement]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  ring

/-- The twisted lift phase multiplies the entire readout, including its
derivative factor. -/
theorem translatedTaylorField_add_period {L : ℝ} (hL : L ≠ 0)
    (plus : Bool) (w : ℤˣ) (m F : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (z : ℤ × ℤ) :
    translatedTaylorField c0 L plus w m F (x + (L * (z.1 : ℝ), L * (z.2 : ℝ))) =
      imageSign z • translatedTaylorField c0 L plus w m F x := by
  simp only [translatedTaylorField, Finset.smul_sum, smul_smul, signedProbePhase_add_period hL]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  ring

/-- The period vector removed from a displacement by coordinatewise nearest lifts. -/
noncomputable def nearestTaylorPeriod (L : ℝ) (d : ℝ × ℝ) : ℤ × ℤ :=
  (round (d.1 / L), round (d.2 / L))

/-- A displacement of minimal coordinatewise length modulo the periods. -/
noncomputable def nearestTaylorDisplacement (L : ℝ) (d : ℝ × ℝ) : ℝ × ℝ :=
  let z := nearestTaylorPeriod L d
  d - (L * (z.1 : ℝ), L * (z.2 : ℝ))

/-- The moment paid by the shortest displacement is exactly the torus distance. -/
theorem norm_nearestTaylorDisplacement {L : ℝ} (hL : 0 < L) (d : ℝ × ℝ) :
    ‖nearestTaylorDisplacement L d‖ = quotientRadius L d := by
  simp only [nearestTaylorDisplacement, nearestTaylorPeriod, Prod.norm_def, Prod.fst_sub,
    Prod.snd_sub, Real.norm_eq_abs, quotientRadius, circDist_eq_abs_sub_round hL]

/-- The lifted field difference carries the antiperiodic sign of the removed
period. The same sign multiplies the local anchor and the first Taylor remainder. -/
theorem translatedTaylorField_eq_nearest_firstTaylor {L : ℝ} (hL : 0 < L) (N : ℕ)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) :
    translatedTaylorField c0 L plus w m 1 (x + d) =
      imageSign (nearestTaylorPeriod L d) •
        (translatedTaylorField c0 L plus w m 1 x +
          taylorJetReadout c0 L N (firstTaylorJetField c0 L N plus w m x
            (nearestTaylorDisplacement L d))) := by
  let z := nearestTaylorPeriod L d
  let v := (L * (z.1 : ℝ), L * (z.2 : ℝ))
  have hd : x + d = (x + nearestTaylorDisplacement L d) + v := by
    change x + d = x + (d - v) + v
    abel
  rw [hd, translatedTaylorField_add_period c0 hL.ne',
    taylorJetReadout_firstTaylorJetField c0 L N hN hgrid]
  congr 1
  abel

/-- The signed nearest-lift decomposition of a translated field into its
value, slope, and second-order jet remainder at the anchor. -/
theorem translatedTaylorField_eq_nearest_secondTaylor {L : ℝ} (hL : 0 < L) (N : ℕ)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) :
    let e := nearestTaylorDisplacement L d
    translatedTaylorField c0 L plus w m 1 (x + d) =
      imageSign (nearestTaylorPeriod L d) •
        (translatedTaylorField c0 L plus w m 1 x +
          translatedTaylorField c0 L plus w m (directionalProbe plus e) x +
          taylorJetReadout c0 L N (secondTaylorJetField c0 L N plus w m x e)) := by
  dsimp only
  let z := nearestTaylorPeriod L d
  let v := (L * (z.1 : ℝ), L * (z.2 : ℝ))
  have hd : x + d = (x + nearestTaylorDisplacement L d) + v := by
    change x + d = x + (d - v) + v
    abel
  rw [hd, translatedTaylorField_add_period c0 hL.ne',
    taylorJetReadout_secondTaylorJetField c0 L N hN hgrid]
  congr 1
  abel

/-- Localize the nonroot leg of an ordered quadratic after giving its
constant and first-order jets. The root field is carried unchanged. -/
theorem taylorJetReadout_quadratic_remainder (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (root : Algebra (taylorJetDim N)) (plus : Bool) (w : ℤˣ)
    (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) :
    taylorJetReadout c0 L N (root * secondTaylorJetField c0 L N plus w m x d) =
      taylorJetReadout c0 L N root * translatedTaylorField c0 L plus w m 1 (x + d) -
        taylorJetReadout c0 L N root * translatedTaylorField c0 L plus w m 1 x -
        taylorJetReadout c0 L N root *
          translatedTaylorField c0 L plus w m (directionalProbe plus d) x := by
  rw [map_mul, taylorJetReadout_secondTaylorJetField c0 L N hN hgrid, mul_sub, mul_sub]

/-- The three ordered quartic Taylor terms implement the complete subtraction
when each input difference is represented by its grid sum. -/
theorem taylorJetReadout_quartic_remainder (L : ℝ) (N : ℕ)
    (root : Algebra (taylorJetDim N)) (a b Δ : Fin 3 → Algebra (taylorJetDim N))
    (hΔ : ∀ i, taylorJetReadout c0 L N (Δ i) =
      taylorJetReadout c0 L N (a i) - taylorJetReadout c0 L N (b i)) :
    taylorJetReadout c0 L N
        (root * Δ 0 * a 1 * a 2 + root * b 0 * Δ 1 * a 2 + root * b 0 * b 1 * Δ 2) =
      taylorJetReadout c0 L N (root * a 0 * a 1 * a 2 - root * b 0 * b 1 * b 2) := by
  simp only [map_add, map_mul, map_sub, hΔ]
  exact (orderedQuartic_sub_anchored _ _ _ _ _ _ _).symm

end TiltedIsing.Impl.Reference.GMT20Parameters
