-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The pinned lattice sum against a stretched-exponential anchor decay

The sum over a finite set of lattice points of `exp (-a sqrt (dist to an anchor))` is bounded by
the full lattice sum, which does not depend on the finite set. This is the constant `Λ` of
the pinned plane-exit cap.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem summable_exp_neg_mul_sqrt_abs_int' {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * Real.sqrt |(n : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * Real.sqrt (n : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    have hinv : Summable (fun n : ℕ => (24 / a ^ 4) * (1 / ((n : ℝ) + 1) ^ 2)) := by
      have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
      have h' := (summable_nat_add_iff 1).2 h
      simpa only [Nat.cast_add, Nat.cast_one] using h'.mul_left (24 / a ^ 4)
    apply hinv.of_nonneg_of_le (fun _ => Real.exp_nonneg _)
    intro n
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hpow := Real.pow_div_factorial_le_exp (a * Real.sqrt x) (by positivity) 4
    norm_num at hpow
    have heq : (a * Real.sqrt x) ^ 4 = a ^ 4 * x ^ 2 := by
      rw [mul_pow, show (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hx.le]
    rw [Nat.cast_add, Nat.cast_one]
    change Real.exp (-a * Real.sqrt x) ≤ (24 / a ^ 4) * (1 / x ^ 2)
    rw [neg_mul, Real.exp_neg]
    calc
      _ ≤ ((a * Real.sqrt x) ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) hpow
      _ = _ := by rw [heq]; field_simp
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using hnat

/-- The stretched exponential of the Euclidean length is summable on the lattice. -/
theorem summable_exp_neg_mul_sqrt_latticeLength {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Pt => Real.exp (-a * Real.sqrt (firstIntegrationLatticeLength z))) := by
  have hb : 0 < a / 2 := half_pos ha
  let g (z : ℤ) := Real.exp (-(a / 2) * Real.sqrt |(z : ℝ)|)
  have hsg : Summable g := summable_exp_neg_mul_sqrt_abs_int' hb
  have hg (z : ℤ) : 0 ≤ g z := Real.exp_nonneg _
  have hsp : Summable (fun z : Pt => g z.1 * g z.2) :=
    hsg.mul_of_nonneg hsg hg hg
  refine hsp.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_
  intro z
  have hlen : max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ firstIntegrationLatticeLength z := by
    unfold firstIntegrationLatticeLength momentumNorm
    apply max_le
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z.2 : ℝ)])
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z.1 : ℝ)])
  have h1 : Real.sqrt |(z.1 : ℝ)| ≤ Real.sqrt (firstIntegrationLatticeLength z) :=
    Real.sqrt_le_sqrt ((le_max_left _ _).trans hlen)
  have h2 : Real.sqrt |(z.2 : ℝ)| ≤ Real.sqrt (firstIntegrationLatticeLength z) :=
    Real.sqrt_le_sqrt ((le_max_right _ _).trans hlen)
  change Real.exp (-a * Real.sqrt (firstIntegrationLatticeLength z)) ≤
    Real.exp (-(a / 2) * Real.sqrt |(z.1 : ℝ)|) * Real.exp (-(a / 2) * Real.sqrt |(z.2 : ℝ)|)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 ha.le]

/-- A finite sum of the stretched exponential about a centre is at most the full lattice sum. -/
theorem sum_exp_neg_mul_sqrt_sub_le {a : ℝ} (ha : 0 < a) (y : Pt) (P : Finset Pt) :
    ∑ x ∈ P, Real.exp (-a * Real.sqrt (firstIntegrationLatticeLength (x - y))) ≤
      ∑' z : Pt, Real.exp (-a * Real.sqrt (firstIntegrationLatticeLength z)) := by
  have hs := summable_exp_neg_mul_sqrt_latticeLength ha
  have hinj : Set.InjOn (fun x : Pt => x - y) (P : Set Pt) := fun _ _ _ _ h => sub_left_inj.mp h
  calc
    _ = ∑ z ∈ P.image (fun x : Pt => x - y),
        Real.exp (-a * Real.sqrt (firstIntegrationLatticeLength z)) :=
      (Finset.sum_image hinj).symm
    _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)

/-- The Euclidean distance from a point to a finite nonempty anchor set. -/
@[expose] noncomputable def uvPlaneAnchorDist (Y : Finset Pt) (hY : Y.Nonempty) (x : Pt) : ℝ :=
  Y.inf' hY (fun y => firstIntegrationLatticeLength (x - y))

/-- The pinned sum against the anchor decay is bounded by the anchor count times the lattice sum. -/
theorem sum_exp_neg_anchorDist_le {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (Y : Finset Pt) (hY : Y.Nonempty) (P : Finset Pt) :
    ∑ x ∈ P, Real.exp (-(c / 2) * Real.sqrt (s * uvPlaneAnchorDist Y hY x)) ≤
      Y.card * ∑' z : Pt,
        Real.exp (-((c / 2) * Real.sqrt s) * Real.sqrt (firstIntegrationLatticeLength z)) := by
  have ha : 0 < (c / 2) * Real.sqrt s := by positivity
  have hterm (x : Pt) :
      Real.exp (-(c / 2) * Real.sqrt (s * uvPlaneAnchorDist Y hY x)) ≤
        ∑ y ∈ Y, Real.exp (-((c / 2) * Real.sqrt s) *
          Real.sqrt (firstIntegrationLatticeLength (x - y))) := by
    obtain ⟨y, hy, hmin⟩ := Finset.exists_mem_eq_inf' hY
      (fun y => firstIntegrationLatticeLength (x - y))
    have hq : Real.exp (-(c / 2) * Real.sqrt (s * uvPlaneAnchorDist Y hY x)) =
        Real.exp (-((c / 2) * Real.sqrt s) *
          Real.sqrt (firstIntegrationLatticeLength (x - y))) := by
      unfold uvPlaneAnchorDist
      rw [hmin, Real.sqrt_mul hs.le]
      ring_nf
    rw [hq]
    exact Finset.single_le_sum (f := fun y => Real.exp (-((c / 2) * Real.sqrt s) *
      Real.sqrt (firstIntegrationLatticeLength (x - y)))) (fun _ _ => Real.exp_nonneg _) hy
  calc
    _ ≤ ∑ x ∈ P, ∑ y ∈ Y, Real.exp (-((c / 2) * Real.sqrt s) *
          Real.sqrt (firstIntegrationLatticeLength (x - y))) :=
      Finset.sum_le_sum fun x _ => hterm x
    _ = ∑ y ∈ Y, ∑ x ∈ P, Real.exp (-((c / 2) * Real.sqrt s) *
          Real.sqrt (firstIntegrationLatticeLength (x - y))) := Finset.sum_comm
    _ ≤ ∑ y ∈ Y, ∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
          Real.sqrt (firstIntegrationLatticeLength z)) :=
      Finset.sum_le_sum fun y _ => sum_exp_neg_mul_sqrt_sub_le ha y P
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end TiltedIsing.Impl.RG.Packet3
