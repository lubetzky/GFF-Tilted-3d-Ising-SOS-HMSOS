-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellPeriodization
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import Mathlib.Tactic

/-! # Spatial reserve for winding contractions

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. A winding path has a period displacement, even
though its image closes on the quotient. Separating a long contribution
from an absolutely summable image expansion costs a reserved spatial factor.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The reserved path exponent dominates the root-scale exponent of the
whole length, including paths whose line scales are different. -/
theorem finiteVolumeWinding_sqrt_length_le
    {ι : Type*} (I : Finset ι) (s : ℝ) (t u : ι → ℝ)
    (hs : 0 ≤ s) (ht : ∀ i ∈ I, 0 ≤ t i) (hu : ∀ i ∈ I, s ≤ u i)
    (L : ℝ) (hL : L ≤ ∑ i ∈ I, t i) :
    Real.sqrt (s * L) ≤ ∑ i ∈ I, Real.sqrt (u i * t i) := by
  calc
    Real.sqrt (s * L) ≤ Real.sqrt (∑ i ∈ I, s * t i) := by
      rw [← Finset.mul_sum]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL hs)
    _ ≤ ∑ i ∈ I, Real.sqrt (s * t i) := by
      suffices h : ∀ J : Finset ι, (∀ i ∈ J, 0 ≤ s * t i) →
          Real.sqrt (∑ i ∈ J, s * t i) ≤ ∑ i ∈ J, Real.sqrt (s * t i) by
        exact h I (fun i hi => mul_nonneg hs (ht i hi))
      intro J
      induction J using Finset.induction_on with
      | empty => simp
      | @insert i J hi ih =>
        intro h
        have ha := h i (Finset.mem_insert_self i J)
        have hJ (j : ι) (hj : j ∈ J) := h j (Finset.mem_insert_of_mem hj)
        have hb := Finset.sum_nonneg hJ
        simp only [Finset.sum_insert hi]
        apply le_trans _ (add_le_add_right (ih hJ) _)
        apply Real.sqrt_le_left (by positivity) |>.2
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
          mul_nonneg (Real.sqrt_nonneg (s * t i)) (Real.sqrt_nonneg (∑ j ∈ J, s * t j))]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hu i hi) (ht i hi))

/-- A quotient-closed path with nonzero net planar displacement pays a
shortest-period reserve. Line displacements are oriented by the path. -/
theorem finiteVolumeWinding_closed_path_reserve
    {ι : Type*} (I : Finset ι) (Γ : AddSubgroup (ℤ × ℤ))
    (d : ι → ℤ × ℤ) (N s : ℝ) (u : ι → ℝ) (hs : 0 ≤ s)
    (hu : ∀ i ∈ I, s ≤ u i)
    (hperiod : ∀ γ : Γ, γ ≠ 0 → N ≤ ‖jetShellSite γ.val‖)
    (hclosed : (∑ i ∈ I, (d i : (ℤ × ℤ) ⧸ Γ)) = 0)
    (hwinds : (∑ i ∈ I, d i) ≠ 0) :
    Real.sqrt (s * N) ≤ ∑ i ∈ I, Real.sqrt (u i * ‖jetShellSite (d i)‖) := by
  have hmem : (∑ i ∈ I, d i) ∈ Γ := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [show ((∑ i ∈ I, d i : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) =
        ∑ i ∈ I, (d i : (ℤ × ℤ) ⧸ Γ) from map_sum (QuotientAddGroup.mk' Γ) d I]
    exact hclosed
  let γ : Γ := ⟨∑ i ∈ I, d i, hmem⟩
  have hγ : γ ≠ 0 := fun h => hwinds (congrArg Subtype.val h)
  let embed : ℤ × ℤ →+ ℂ :=
    { toFun := jetShellSite
      map_zero' := by apply Complex.ext <;> simp [jetShellSite]
      map_add' := by
        intro x y
        apply Complex.ext <;> simp [jetShellSite] }
  have hlen : ‖jetShellSite γ.val‖ ≤ ∑ i ∈ I, ‖jetShellSite (d i)‖ := by
    change ‖embed (∑ i ∈ I, d i)‖ ≤ _
    rw [map_sum embed]
    exact norm_sum_le I _
  exact finiteVolumeWinding_sqrt_length_le I s _ u hs (fun _ _ => norm_nonneg _) hu N
    ((hperiod γ hγ).trans hlen)

/-- Taking out the finite-size reserve from an absolutely summable
collection of marked terms keeps the remaining spatial weight in the
majorant. `length` is the sum in the path exponent above. -/
theorem finiteVolumeWinding_tsum_norm_le_of_length
    {ι : Type*} (mark : ι → Prop) [DecidablePred mark]
    (f : ι → ℂ) (length : ι → ℝ) (c N s : ℝ) (hc : 0 ≤ c)
    (hmark : ∀ i, mark i → Real.sqrt (N * s) ≤ length i)
    (hf : Summable (fun i => Real.exp (c * length i) * ‖f i‖)) :
    ‖∑' i, if mark i then f i else 0‖ ≤
      Real.exp (-c * Real.sqrt (N * s)) * ∑' i, Real.exp (c * length i) * ‖f i‖ := by
  let E := Real.exp (-c * Real.sqrt (N * s))
  have hmajor := hf.mul_left E
  have hterm (i : ι) : ‖(if mark i then f i else 0)‖ ≤
      E * (Real.exp (c * length i) * ‖f i‖) := by
    split_ifs with hi
    · rw [← mul_assoc]
      apply le_mul_of_one_le_left (norm_nonneg _)
      dsimp only [E]
      rw [← Real.exp_add]
      apply Real.one_le_exp
      linarith [mul_le_mul_of_nonneg_left (hmark i hi) hc]
    · simp only [norm_zero]
      positivity
  have habs := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm habs).trans
    ((habs.tsum_le_tsum hterm hmajor).trans_eq tsum_mul_left)

/-- Once the edge images have been expanded, the quotient closing
constraints split exactly into the planar constraints and configurations
with a nonzero period around at least one cycle. -/
theorem finiteVolumeWinding_split_closing_constraints
    {ι e : Type*} (Γ : AddSubgroup (ℤ × ℤ))
    (net : ι → e → ℤ × ℤ) (f : ι → ℂ) (hf : Summable (fun i => ‖f i‖)) :
    (∑' i, if ∀ a, (net i a : (ℤ × ℤ) ⧸ Γ) = 0 then f i else 0) =
      (∑' i, if ∀ a, net i a = 0 then f i else 0) +
        ∑' i, if (∀ a, (net i a : (ℤ × ℤ) ⧸ Γ) = 0) ∧ (∃ a, net i a ≠ 0)
          then f i else 0 := by
  have hnorm (p : ι → Prop) [DecidablePred p] :
      Summable (fun i => if p i then f i else 0) := by
    apply Summable.of_norm
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    split_ifs <;> simp
  rw [← (hnorm _).tsum_add (hnorm _)]
  apply tsum_congr
  intro i
  by_cases h : ∀ a, net i a = 0
  · simp [h]
  · simp [h, not_forall.mp h]

/-- The periodized weighted ℓ¹ estimate for a selected set of image
contributions. The source factor is extracted before summing over the
quotient row and remains uniform in the number of image terms. -/
theorem finiteVolumeWinding_quotient_norm_le_of_length
    {Q ι : Type*} [Fintype Q] (mark : Q → ι → Prop)
    (f : Q → ι → ℂ) (V : Q → ℝ) (length : Q → ι → ℝ)
    (c N s : ℝ) (hc : 0 ≤ c) (hV : ∀ q, 0 ≤ V q)
    (hlength : ∀ q i, mark q i → Real.sqrt (N * s) ≤ length q i)
    (hf : ∀ q, Summable (fun i => Real.exp (c * length q i) * ‖f q i‖)) :
    (∑ q, V q * ‖∑' i, if mark q i then f q i else 0‖) ≤
      Real.exp (-c * Real.sqrt (N * s)) *
        ∑ q, V q * ∑' i, Real.exp (c * length q i) * ‖f q i‖ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left
    (finiteVolumeWinding_tsum_norm_le_of_length (mark q) (f q) (length q) c N s hc
      (hlength q) (hf q)) (hV q)

/-- A closed self-contraction on the torus and its bulk counterpart have
a difference given exactly by the nonzero images. This is the diagonal
pairing used in an onsite tadpole. -/
theorem finiteVolumeOnsitePairing_eq_bulk_add_images
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖)) :
    infraredTorusImageCovariance Γ τ f 0 =
      f 0 + firstStepImageRemainder Γ (τ.compAddMonoidHom Γ.subtype) f 0 := by
  have hsum : Summable (fun γ : Γ => τ γ.val * f (0 + γ.val)) := by
    apply Summable.of_norm
    have hnorm : Summable (fun γ : Γ => ‖f γ.val‖) :=
      hf.comp_injective Subtype.val_injective
    simpa only [norm_mul, hτ, one_mul, zero_add] using hnorm
  have h := infraredTorusImageCovariance_sub_eq_firstStepImageRemainder Γ τ f 0 hsum
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- At the diagonal the nonzero images pay the root-scale finite-size
factor. The remaining budget is the planar weighted shell mass. -/
theorem finiteVolumeOnsitePairing_image_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (c N s : ℝ) (hc : 0 < c) (hN : 0 ≤ N) (hs : 0 < s)
    (hf : Summable (fun x => firstIntegrationSpatialWeight (c * Real.sqrt s) x * ‖f x‖))
    (hperiod : ∀ γ : Γ, γ ≠ 0 → N ≤ momentumNorm (rgIntegerDisplacement γ.val)) :
    ‖firstStepImageRemainder Γ (τ.compAddMonoidHom Γ.subtype) f 0‖ ≤
      Real.exp (-c * Real.sqrt (N * s)) *
        firstStepPlanarWeightedNorm (c * Real.sqrt s) f := by
  have h := firstStepImageRemainder_norm_le Γ (τ.compAddMonoidHom Γ.subtype)
    (fun γ => hτ γ.val) f (c * Real.sqrt s) 0 N (by positivity) le_rfl hN hf
    (by simpa only [zero_add, rgIntegerDisplacement] using hperiod)
    0 (by simp [momentumNorm])
  have he : -(c * Real.sqrt s) * Real.sqrt N = -c * Real.sqrt (N * s) := by
    rw [Real.sqrt_mul hN]
    ring
  rwa [he] at h

end TiltedIsing.Impl.RG
