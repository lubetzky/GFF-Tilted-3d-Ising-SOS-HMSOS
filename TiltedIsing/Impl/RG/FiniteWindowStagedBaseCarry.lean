-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordMain
import Mathlib.Tactic

/-! # The weighted carry and the series closure of the staged presentation cost
(consumer of the base-vertex contraction at stage
`j + 1`)

Two ingredients of `Packet9StagedBaseContraction` proved directly at stage `j + 1`:

* `StagedTerm.mass_carry_le_weight`, `stagedNuExt_division_le_weight`: a term of `f` legs, divided
 by the field factor `(1 + z)⁻¹` (`‖z‖ ≤ 1/201`) and read at stage `j + 1`, costs at most its total
 variation at the leg weight `a = H √(201/400)` and the stage-`j` scale `s = 2^{-j}`, namely
 `‖coeff‖ ((a √s)^f s^{|α|}) ‖K‖_TV`. This is the exponent `(201/400)^{f/2}` (instead of the single
 factor `201/400` of the carry bound `StagedTerm.mass_carry_le`), the form in which the tree
 reserve `a + 4 √Γ ≤ A = H` of `stagedRootedTuple_mass_atRatio` is paid by the halving;
* `gauge_tsum_le`: a subadditive homogeneous `ℝ≥0∞`-valued gauge on a finite coordinate space whose
 values on the unit vectors are finite is bounded on the sum of a coordinatewise convergent series
 by the sum of the gauges of its terms (the closure of the finite-list presentation infimum under
 the cumulant series). -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal Topology
open Filter

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow


/-- Real inequality behind the weighted carry: `d ≥ 0` leg pairs. -/
theorem stagedCarryWeight_real (H s : ℝ) (hs : 0 < s) (d b : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 201) :
    ‖((1 + z)⁻¹) ^ d‖ * ((H * Real.sqrt (s / 2)) ^ (d + d) * (s / 2) ^ b) ≤
      (H * Real.sqrt (201 / 400) * Real.sqrt s) ^ (d + d) * s ^ b := by
  have h1 : (200 / 201 : ℝ) ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h2 : ‖(1 + z)⁻¹‖ ≤ 201 / 200 := by
    rw [norm_inv]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hb : ((1 : ℝ) / 2) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA : (H * Real.sqrt (s / 2)) ^ (d + d) = (H ^ 2 * (s / 2)) ^ d := by
    rw [← two_mul, pow_mul, mul_pow, Real.sq_sqrt (by positivity)]
  have hB : (H * Real.sqrt (201 / 400) * Real.sqrt s) ^ (d + d) = (H ^ 2 * (201 / 400 * s)) ^ d := by
    have h2' : (H * Real.sqrt (201 / 400) * Real.sqrt s) ^ 2 = H ^ 2 * (201 / 400 * s) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hs.le]
      ring
    rw [← two_mul, pow_mul, h2']
  have e2 : (s / 2) ^ b = ((1 : ℝ) / 2) ^ b * s ^ b := by
    rw [← mul_pow]; congr 1; ring
  have hs2 : 0 ≤ H ^ 2 * (s / 2) := by positivity
  have hmain : ‖(1 + z)⁻¹‖ * (H ^ 2 * (s / 2)) ≤ H ^ 2 * (201 / 400 * s) := by
    calc ‖(1 + z)⁻¹‖ * (H ^ 2 * (s / 2)) ≤ 201 / 200 * (H ^ 2 * (s / 2)) := by gcongr
      _ = _ := by ring
  have hnn : 0 ≤ ‖(1 + z)⁻¹‖ * (H ^ 2 * (s / 2)) := by positivity
  calc ‖((1 + z)⁻¹) ^ d‖ * ((H * Real.sqrt (s / 2)) ^ (d + d) * (s / 2) ^ b)
      = (‖(1 + z)⁻¹‖ * (H ^ 2 * (s / 2))) ^ d * (((1 : ℝ) / 2) ^ b * s ^ b) := by
        rw [norm_pow, hA, e2, mul_pow]; ring
    _ ≤ (H ^ 2 * (201 / 400 * s)) ^ d * (1 * s ^ b) := by
        refine mul_le_mul (pow_le_pow_left₀ hnn hmain d) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [hB]; ring

/-- The weighted carry for one term: scale halving and field division `(1+z)⁻¹`,
`‖z‖ ≤ 1/201`, read at stage `j + 1`, cost at most the term's total variation at the leg weight
`a = H √(201/400)` and the stage-`j` scale. -/
theorem StagedTerm.mass_carry_le_weight {w : Window} (H : ℝ) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 201) (t : StagedTerm w) :
    (t.scale (((1 + z)⁻¹) ^ (t.f / 2))).mass H (j + 1) ≤
      ‖t.coeff‖ₑ * (ENNReal.ofReal ((H * Real.sqrt (201 / 400) * Real.sqrt (stagedScale j)) ^ t.f *
        (stagedScale j) ^ ordinaryJetOrder t.dirs) * t.kernel.variation Set.univ) := by
  obtain ⟨d, hd⟩ := t.even_f
  have hfd : t.f / 2 = d := by omega
  have hreal := stagedCarryWeight_real H (stagedScale j) (stagedScale_pos j) d
    (ordinaryJetOrder t.dirs) z hz
  have hpow (x : ℝ) : x ^ t.f = x ^ (d + d) := by rw [hd]
  have hkey : ‖((1 + z)⁻¹) ^ d‖ₑ * ENNReal.ofReal ((H * Real.sqrt (stagedScale (j + 1))) ^ t.f *
        (stagedScale (j + 1)) ^ ordinaryJetOrder t.dirs) ≤
      ENNReal.ofReal ((H * Real.sqrt (201 / 400) * Real.sqrt (stagedScale j)) ^ t.f *
        (stagedScale j) ^ ordinaryJetOrder t.dirs) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), stagedScale_succ]
    simp only [hpow]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [StagedTerm.mass_scale, hfd]
  unfold StagedTerm.mass
  calc ‖((1 + z)⁻¹) ^ d‖ₑ * (‖t.coeff‖ₑ * (ENNReal.ofReal ((H * Real.sqrt (stagedScale (j + 1))) ^ t.f *
        (stagedScale (j + 1)) ^ ordinaryJetOrder t.dirs) * t.kernel.variation Set.univ))
      = ‖t.coeff‖ₑ * ((‖((1 + z)⁻¹) ^ d‖ₑ * ENNReal.ofReal ((H * Real.sqrt (stagedScale (j + 1))) ^ t.f *
        (stagedScale (j + 1)) ^ ordinaryJetOrder t.dirs)) * t.kernel.variation Set.univ) := by ring
    _ ≤ _ := by gcongr

/-- The cost of the field division of a vector with a presentation `l`: the weighted total
variations. -/
theorem stagedNuExt_division_le_weight {w : Window} (H : ℝ) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1 / 201) (l : List (StagedTerm w)) :
    stagedNuExt w H (j + 1) (stagedFieldDivision w (1 + z)⁻¹ (stagedListValue l)) ≤
      (l.map fun t => ‖t.coeff‖ₑ * (ENNReal.ofReal
        ((H * Real.sqrt (201 / 400) * Real.sqrt (stagedScale j)) ^ t.f *
          (stagedScale j) ^ ordinaryJetOrder t.dirs) * t.kernel.variation Set.univ)).sum := by
  refine (stagedNuExt_le H (j + 1) (l.map fun t => t.scale (((1 + z)⁻¹) ^ (t.f / 2)))
    (stagedFieldDivision_listValue _ l)).trans ?_
  unfold stagedListMass
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (StagedTerm.mass_carry_le_weight H j z hz t) ih



/-- A subadditive homogeneous `ℝ≥0∞`-valued gauge on a finite coordinate space is bounded by the
coordinatewise `ℓ¹` norm against its (finite) values on the basis. -/
theorem gauge_le_basis_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : (ι → ℂ) → ℝ≥0∞)
    (hzero : ν 0 = 0) (hadd : ∀ x y, ν (x + y) ≤ ν x + ν y)
    (hsmul : ∀ (c : ℂ) x, ν (c • x) ≤ ‖c‖ₑ * ν x) (z : ι → ℂ) :
    ν z ≤ ∑ i, ‖z i‖ₑ * ν (Pi.single i 1) := by
  have hsum : ∀ (s : Finset ι) (f : ι → (ι → ℂ)), ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hadd _ _).trans (add_le_add le_rfl ih)
  have hz : z = ∑ i, z i • (Pi.single i (1 : ℂ) : ι → ℂ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc ν z = ν (∑ i, z i • (Pi.single i (1 : ℂ) : ι → ℂ)) := by rw [← hz]
    _ ≤ ∑ i, ν (z i • (Pi.single i (1 : ℂ) : ι → ℂ)) := hsum _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hsmul _ _

/-- The gauge of a coordinatewise convergent series is at most the sum of the gauges of its terms. -/
theorem gauge_tsum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : (ι → ℂ) → ℝ≥0∞)
    (hzero : ν 0 = 0) (hadd : ∀ x y, ν (x + y) ≤ ν x + ν y)
    (hsmul : ∀ (c : ℂ) x, ν (c • x) ≤ ‖c‖ₑ * ν x) (hfin : ∀ i, ν (Pi.single i 1) ≠ ⊤)
    {x : ℕ → ι → ℂ} {X : ι → ℂ} (hx : HasSum x X) :
    ν X ≤ ∑' n, ν (x n) := by
  have hsum : ∀ (s : Finset ℕ), ν (∑ i ∈ s, x i) ≤ ∑ i ∈ s, ν (x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hadd _ _).trans (add_le_add le_rfl ih)
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ν (x n) +
      ∑ i, ‖X i - (∑ n ∈ Finset.range N, x n) i‖ₑ * ν (Pi.single i 1)) atTop
      (𝓝 (∑' n, ν (x n) + 0)) := by
    refine Tendsto.add (ENNReal.tendsto_nat_tsum _) ?_
    have h0 : Tendsto (fun N : ℕ => ∑ i, ‖X i - (∑ n ∈ Finset.range N, x n) i‖ₑ *
        ν (Pi.single i 1)) atTop (𝓝 (∑ i : ι, (0 : ℝ≥0∞) * ν (Pi.single i 1))) := by
      refine tendsto_finsetSum _ fun i _ => ENNReal.Tendsto.mul_const ?_ (Or.inr (hfin i))
      have hi : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, x n) i) atTop (𝓝 (X i)) := by
        have h := (Pi.hasSum.mp hx i).tendsto_sum_nat
        simpa [Finset.sum_apply] using h
      have : Tendsto (fun N : ℕ => X i - (∑ n ∈ Finset.range N, x n) i) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := X i)).sub hi
      simpa [Function.comp_def] using (continuous_enorm.tendsto (0 : ℂ)).comp this
    simpa using h0
  refine ge_of_tendsto' (by simpa using hlim) fun N => ?_
  have hsplit : X = (∑ n ∈ Finset.range N, x n) + (X - ∑ n ∈ Finset.range N, x n) := by abel
  calc ν X = ν ((∑ n ∈ Finset.range N, x n) + (X - ∑ n ∈ Finset.range N, x n)) := by rw [← hsplit]
    _ ≤ ν (∑ n ∈ Finset.range N, x n) + ν (X - ∑ n ∈ Finset.range N, x n) := hadd _ _
    _ ≤ _ := by
        refine add_le_add (hsum _) ((gauge_le_basis_sum ν hzero hadd hsmul _).trans (le_of_eq ?_))
        simp [Finset.sum_apply]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
