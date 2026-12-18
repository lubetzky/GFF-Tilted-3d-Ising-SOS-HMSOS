-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedCollectionNumerics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Size summation for marked activities

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] groups actual coefficient patterns by their number of
lozenges. These finite inequalities implement that grouping without
counting presentations or decompositions as additional patterns.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- A finite subcollection of the geometric tail is bounded by the full
tail, including a cutoff of zero (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedSize_geometricTail (S : Finset ℕ) (k : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hk : ∀ s ∈ S, k ≤ s) :
    ∑ s ∈ S, q ^ s ≤ q ^ k / (1 - q) := by
  classical
  have hinj : Set.InjOn (fun s : ℕ => s - k) S := by
    intro s hs t ht he
    dsimp only at he
    have := hk s hs
    have := hk t ht
    omega
  have hsum : (∑ s ∈ S, q ^ s) =
      q ^ k * ∑ j ∈ S.image (fun s => s - k), q ^ j := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← pow_add, Nat.add_sub_of_le (hk s hs)]
  rw [hsum, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  rw [← tsum_geometric_of_lt_one hq hq1]
  exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ (fun _ _ => pow_nonneg hq _)

/-- Group a finite weighted family by size and apply its rooted-count
bound. Zero activities are removed before counting; overlapping thin
and fat families are therefore handled separately, as in the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
This is a conditional counting helper, not a bound on physical activities. -/
theorem markedSize_sum_le_of_fiberBounds {α : Type*} (S : Finset α)
    (size : α → ℕ) (w : α → ℝ) (k : ℕ) (r q : ℝ)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hrq : r * q < 1)
    (hsize : ∀ P ∈ S, w P ≠ 0 → k ≤ size P)
    (hweight : ∀ P ∈ S, w P ≤ q ^ size P)
    (hcount : ∀ s : ℕ,
      (((S.filter (fun P => w P ≠ 0)).filter (fun P => size P = s)).card : ℝ) ≤ r ^ s) :
    ∑ P ∈ S, w P ≤ (r * q) ^ k / (1 - r * q) := by
  classical
  let F := S.filter (fun P => w P ≠ 0)
  let sizes := F.image size
  have hzero : (∑ P ∈ S, w P) = ∑ P ∈ F, w P := by
    exact (Finset.sum_filter_ne_zero _).symm
  have hgroup : (∑ P ∈ F, w P) =
      ∑ s ∈ sizes, ∑ P ∈ F with size P = s, w P :=
    (Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_image_of_mem size hP) w).symm
  have hfiber (s : ℕ) : (∑ P ∈ F with size P = s, w P) ≤ (r * q) ^ s := by
    calc
      (∑ P ∈ F with size P = s, w P) ≤
          ∑ P ∈ F with size P = s, q ^ s := by
        apply Finset.sum_le_sum
        intro P hP
        obtain ⟨hPF, hPs⟩ := Finset.mem_filter.mp hP
        simpa only [hPs] using hweight P (Finset.mem_filter.mp hPF).1
      _ = ((F.filter (fun P => size P = s)).card : ℝ) * q ^ s := by simp
      _ ≤ r ^ s * q ^ s :=
        mul_le_mul_of_nonneg_right (hcount s) (pow_nonneg hq _)
      _ = (r * q) ^ s := (mul_pow r q s).symm
  have hk : ∀ s ∈ sizes, k ≤ s := by
    intro s hs
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hs
    exact hsize P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2
  rw [hzero, hgroup]
  exact (Finset.sum_le_sum (fun s _ => hfiber s)).trans
    (markedSize_geometricTail sizes k (r * q) (mul_nonneg hr hq) hrq hk)

/-- The small denominator in the exponential tail costs at most 2/θ
for 0 < θ ≤ 1, the uniform estimate used in the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem markedSize_expDenominator (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 - Real.exp (-θ))⁻¹ ≤ 2 / θ := by
  have he : 1 + θ ≤ Real.exp θ := by simpa [add_comm] using Real.add_one_le_exp θ
  have hlin : 0 ≤ 1 - θ / 2 := by linarith
  have hprod : 1 ≤ (1 - θ / 2) * Real.exp θ := by
    have hh := mul_le_mul_of_nonneg_left he hlin
    nlinarith
  have hneg : Real.exp (-θ) ≤ 1 - θ / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos θ)]
    exact hprod
  have hden : θ / 2 ≤ 1 - Real.exp (-θ) := by linarith
  calc
    _ ≤ (θ / 2)⁻¹ := inv_anti₀ (by positivity) hden
    _ = 2 / θ := by ring

/-- The thin geometric ratio is absorbed by the source exponential
once the common exponent is large (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedSize_thinRatio (r A : ℝ) (hr : 0 ≤ r)
    (hrhalf : r ≤ 1 / 2) (hrA : r ≤ Real.exp (-A / 3)) :
    r / (1 - r) ≤ 2 * Real.exp (-A / 3) := by
  have hden : 0 < 1 - r := by linarith
  calc
    r / (1 - r) ≤ 2 * r := by
      rw [div_le_iff₀ hden]
      nlinarith
    _ ≤ 2 * Real.exp (-A / 3) := mul_le_mul_of_nonneg_left hrA (by norm_num)

/-- The fat size sum in the proof of Lemma 4.12 [`lem:marked-union-envelopes`], with its real minimum size
rounded upwards. The constant four is independent of all volumes and roots. -/
theorem markedSize_fatTail (S : Finset ℕ) (B ζ : ℝ)
    (hζ : 0 < ζ) (hζ2 : ζ ≤ 2) (hB : ∀ s ∈ S, B ≤ s) :
    ∑ s ∈ S, Real.exp (-(ζ / 2) * s) ≤
      4 * ζ⁻¹ * Real.exp (-ζ * B / 2) := by
  have hq : 0 ≤ Real.exp (-(ζ / 2)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(ζ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := markedSize_geometricTail S ⌈B⌉₊ (Real.exp (-(ζ / 2))) hq hq1
    (fun s hs => Nat.ceil_le.mpr (hB s hs))
  simp_rw [← Real.exp_nat_mul] at hsum
  have hnum : Real.exp (-(ζ / 2) * (⌈B⌉₊ : ℝ)) ≤ Real.exp (-ζ * B / 2) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left (Nat.le_ceil B) (by linarith : -(ζ / 2) ≤ 0)
    nlinarith
  have hden := markedSize_expDenominator (ζ / 2) (by positivity) (by linarith)
  have hden' : (1 - Real.exp (-(ζ / 2)))⁻¹ ≤ 4 * ζ⁻¹ := by
    convert hden using 1 <;> ring
  calc
    _ ≤ Real.exp (-(ζ / 2) * (⌈B⌉₊ : ℝ)) /
        (1 - Real.exp (-(ζ / 2))) := by
      convert hsum using 1 <;> simp [mul_comm]
    _ ≤ Real.exp (-ζ * B / 2) * (4 * ζ⁻¹) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hnum hden' (by positivity) (Real.exp_nonneg _)
    _ = _ := by ring

/-- The fat geometric ratio includes BOTH the coefficient growth and
the rooted-pattern entropy. The source damping beats their sum,
the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem markedSize_fatRatio (B ε ζ : ℝ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hεζ : 4 * ε ≤ ζ) :
    (Real.exp ε * Real.exp (ε - ζ)) ^ ⌈B⌉₊ /
      (1 - Real.exp ε * Real.exp (ε - ζ)) ≤
      4 * ζ⁻¹ * Real.exp (-ζ * B / 2) := by
  let θ := ζ - 2 * ε
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hθζ : ζ / 2 ≤ θ := by dsimp [θ]; linarith
  have hq1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hratio : Real.exp ε * Real.exp (ε - ζ) = Real.exp (-θ) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [θ]
    ring
  have hden : (1 - Real.exp (-θ))⁻¹ ≤ 4 * ζ⁻¹ := by
    apply (markedSize_expDenominator θ hθ hθ1).trans
    rw [div_eq_mul_inv, ← div_eq_mul_inv]
    apply (div_le_iff₀ hθ).mpr
    have hz : ζ ≠ 0 := hζ.ne'
    have hh := mul_le_mul_of_nonneg_right hθζ (by positivity : 0 ≤ 4 * ζ⁻¹)
    have hc : ζ / 2 * (4 * ζ⁻¹) = 2 := by field_simp; ring
    nlinarith
  have hnum : Real.exp (-θ) ^ ⌈B⌉₊ ≤ Real.exp (-ζ * B / 2) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil B) hθ.le
    have h₂ := mul_le_mul_of_nonneg_right hθζ hB
    nlinarith
  rw [hratio, div_eq_mul_inv]
  calc
    _ ≤ Real.exp (-ζ * B / 2) * (4 * ζ⁻¹) :=
      mul_le_mul hnum hden (by positivity) (Real.exp_nonneg _)
    _ = _ := by ring

/-- The finite, volume-independent two-tail activity estimate of the proof of Lemma 4.12 [`lem:marked-union-envelopes`], assuming the coefficient and rooted-count ingredients.
Here `wt` already includes the thin enhancement and damping, and `wf`
includes the fat damping. This helper does not assert those ingredients
for the physical mixed coefficients. -/
theorem markedSize_activitySum_le_of_bounds {α : Type*} (S : Finset α)
    (size : α → ℕ) (wt wf : α → ℝ) (A B C₀ ε ζ : ℝ)
    (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hεζ : 4 * ε ≤ ζ)
    (hthinHalf : C₀ * Real.exp (-A / 2) ≤ 1 / 2)
    (hthinA : C₀ * Real.exp (-A / 2) ≤ Real.exp (-A / 3))
    (htsize : ∀ P ∈ S, wt P ≠ 0 → 1 ≤ size P)
    (hfsize : ∀ P ∈ S, wf P ≠ 0 → B ≤ size P)
    (htweight : ∀ P ∈ S, wt P ≤ Real.exp (-A / 2) ^ size P)
    (hfweight : ∀ P ∈ S, wf P ≤ Real.exp (ε - ζ) ^ size P)
    (htcount : ∀ s : ℕ,
      (((S.filter (fun P => wt P ≠ 0)).filter (fun P => size P = s)).card : ℝ) ≤ C₀ ^ s)
    (hfcount : ∀ s : ℕ,
      (((S.filter (fun P => wf P ≠ 0)).filter (fun P => size P = s)).card : ℝ) ≤
        Real.exp ε ^ s) :
    ∑ P ∈ S, (wt P + wf P) ≤
      2 * Real.exp (-A / 3) + 4 * ζ⁻¹ * Real.exp (-ζ * B / 2) := by
  have ht := markedSize_sum_le_of_fiberBounds S size wt 1 C₀ (Real.exp (-A / 2))
    hC₀ (Real.exp_nonneg _) (by linarith) htsize htweight htcount
  have ht' : (∑ P ∈ S, wt P) ≤ 2 * Real.exp (-A / 3) := by
    apply ht.trans
    simpa only [pow_one] using markedSize_thinRatio (C₀ * Real.exp (-A / 2)) A
      (mul_nonneg hC₀ (Real.exp_nonneg _)) hthinHalf hthinA
  have hratio : Real.exp ε * Real.exp (ε - ζ) < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  have hf := markedSize_sum_le_of_fiberBounds S size wf ⌈B⌉₊
    (Real.exp ε) (Real.exp (ε - ζ)) (Real.exp_nonneg _) (Real.exp_nonneg _) hratio
    (fun P hP hn => Nat.ceil_le.mpr (hfsize P hP hn)) hfweight hfcount
  have hf' := hf.trans (markedSize_fatRatio B ε ζ hB hε hζ hζ1 hεζ)
  rw [Finset.sum_add_distrib]
  exact add_le_add ht' hf'

end
end TiltedIsing.Impl.RG
