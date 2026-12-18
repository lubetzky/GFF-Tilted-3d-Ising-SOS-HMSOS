-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeContactComparison
public import TiltedIsing.Impl.RG.InfraredCovariance
public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
import TiltedIsing.Impl.RG.ReferencePlanarGaussianMarkedLines
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Fixed-depth local polynomial rows with several shell lines -/

public section

open Filter MeasureTheory TiltedIsing.Impl.RG
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters

/-- Replace every differentiated finite shell line in a product by its
plane value. The constant depends on the fixed list of derivative orders,
and is uniform in depth, period, chirality and cell displacements. -/
theorem absorbedTorusShellProduct_sub_planar_largeCell_le
    {ι : Type*} [Fintype ι] (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) (a b : ι → ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ι → ℤˣ) (L : ℝ), 2^j ≤ L →
      ∀ x : ι → ℝ × ℝ, (∀ i, |(x i).1| ≤ L/2 ∧ |(x i).2| ≤ L/2) →
        ‖(∏ i, absorbedTorusShellCoordinate P c L j z (w i) (a i) (b i) (x i)) -
          (∏ i, shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z (w i)))
            (a i,b i) (x i))‖ ≤ K * (2^j/L^2) := by
  classical
  choose C hC hrate using fun i => absorbedTorusShellCoordinate_sub_planar_largeCell_le P hc (a i) (b i)
  choose A d hA hd hsize using fun i => absorbedPlanarShell_coordinateDecay P hc (a i) (b i)
  let B i := A i + C i + 1
  have hB (i : ι) : 1 ≤ B i := by dsimp [B]; linarith [hA i, hC i]
  refine ⟨(∑ i, C i) * ∏ i, B i, mul_nonneg (Finset.sum_nonneg fun i _ => (hC i).le)
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (hB i)), ?_⟩
  intro j z hz w L hL x hx
  let p : ℝ := 2^j
  let e : ℝ := p/L^2
  let t i := absorbedTorusShellCoordinate P c L j z (w i) (a i) (b i) (x i)
  let u i := shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z (w i)))
    (a i,b i) (x i)
  have hp : 1 ≤ p := one_le_pow₀ (by norm_num)
  have hL₁ : 1 ≤ L := hp.trans hL
  have he₀ : 0 ≤ e := by dsimp [e, p]; positivity
  have he₁ : e ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hL₁))).mpr
    nlinarith [sq_nonneg (L - 1)]
  have hu (i : ι) : ‖u i‖ ≤ A i := by
    refine (hsize i j z hz (w i) (x i)).trans ?_
    have hr₀ : 0 ≤ p⁻¹ := inv_nonneg.mpr (zero_le_one.trans hp)
    have hr₁ : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    have hexp : Real.exp (-d i * Real.sqrt (p⁻¹ * ‖x i‖)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd i).le)
        (Real.sqrt_nonneg _))
    exact (mul_le_of_le_one_right (mul_nonneg (hA i).le (pow_nonneg hr₀ _)) hexp).trans
      (mul_le_of_le_one_right (hA i).le (pow_le_one₀ hr₀ hr₁))
  have htu (i : ι) : ‖t i - u i‖ ≤ C i * e :=
    hrate i j z hz (w i) L hL (x i) (hx i).1 (hx i).2
  have ht (i : ι) : ‖t i‖ ≤ B i := calc
    ‖t i‖ = ‖t i - u i + u i‖ := by rw [sub_add_cancel]
    _ ≤ ‖t i - u i‖ + ‖u i‖ := norm_add_le _ _
    _ ≤ C i * e + A i := add_le_add (htu i) (hu i)
    _ ≤ B i := by dsimp [B]; linarith [mul_le_of_le_one_right (hC i).le he₁]
  have H := referencePlanar_norm_prod_sub_le_sum_marked Finset.univ t u B (fun i => C i * e)
    (fun i _ => mul_nonneg (hC i).le he₀) (fun i _ => ht i)
    (fun i _ => (hu i).trans (by dsimp [B]; linarith [hC i]))
    (fun i _ => (htu i).trans (le_mul_of_one_le_right (mul_nonneg (hC i).le he₀) (hB i)))
  change ‖(∏ i, t i) - ∏ i, u i‖ ≤ _ * e
  rw [← Finset.sum_mul] at H
  exact H.trans_eq (by ring)

/-- A signed contact with a common amplitude has the same inverse-square
comparison for the full product, in the norm of either source sector. -/
theorem nativeJetMass_contact_productReplacement_le
    {ι : Type*} [Fintype ι] (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) (a b : ι → ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ι → ℤˣ) (L : ℝ), 2^j ≤ L →
      ∀ x : ι → ℝ × ℝ, (∀ i, |(x i).1| ≤ L/2 ∧ |(x i).2| ≤ L/2) →
      ∀ {f m : ℕ} (_h : Nonempty (Fin f ⊕ Fin m)) (T κ ρ s r : ℝ) [Fact (0 < r*T)]
        (dirs : Fin f → List (Fin 2)) (α : ℂ),
        let t := ∏ i, absorbedTorusShellCoordinate P c L j z (w i) (a i) (b i) (x i)
        let u := ∏ i, shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z (w i)))
          (a i,b i) (x i)
        nativeJetMass (m := m) T κ ρ s r dirs (VectorMeasure.dirac 0 (α*t - α*u)) ≤
          ENNReal.ofReal (ρ^f * (Real.sqrt s)^f * s^(ordinaryJetOrder dirs+m) / s^2) *
            (‖α‖ₑ * ENNReal.ofReal (K * (2^j/L^2))) := by
  obtain ⟨K, hK, H⟩ := absorbedTorusShellProduct_sub_planar_largeCell_le P hc a b
  refine ⟨K, hK, ?_⟩
  intro j z hz w L hL x hx f m h T κ ρ s r _ dirs α t u
  exact nativeJetMass_contact_lineReplacement_le h T κ ρ s r dirs α t u (H j z hz w L hL x hx)

/-- Summable signed histories give fixed-depth contact convergence.
The uniform line budget gives the inverse-square part. A changing
endpoint amplitude contributes its own dominated-convergence error. -/
theorem contact_tsum_tendsto_plane_of_lineRates {I : Type*}
    (a finite : ℝ → I → ℂ) (b plane : I → ℂ) (C A D : I → ℝ) (j : ℕ)
    (hA : Summable A) (hD : Summable D)
    (hP : Summable (fun i => b i * plane i))
    (hamp : ∀ i, Tendsto (fun L => a L i) atTop (𝓝 (b i)))
    (hrows : ∀ᶠ L : ℝ in atTop, ∀ i,
      ‖finite L i - plane i‖ ≤ C i * (2^j/L^2) ∧
      ‖a L i‖ * C i ≤ A i ∧ ‖a L i - b i‖ * ‖plane i‖ ≤ D i) :
    let R L := ∑' i, ‖a L i - b i‖ * ‖plane i‖
    Tendsto R atTop (𝓝 0) ∧
    (∀ᶠ L : ℝ in atTop,
      ‖(∑' i, a L i * finite L i) - ∑' i, b i * plane i‖ ≤ (∑' i, A i) * (2^j/L^2) + R L) ∧
    Tendsto (fun L => ∑' i, a L i * finite L i) atTop (𝓝 (∑' i, b i * plane i)) := by
  intro R
  have hR : Tendsto R atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
      (f := fun L i => ‖a L i - b i‖ * ‖plane i‖) (g := fun _ => (0 : ℝ)) hD
      (fun i => by simpa using (((hamp i).sub (tendsto_const_nhds (x := b i))).norm.mul_const ‖plane i‖))
      (hrows.mono fun L h i => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact (h i).2.2)
    simpa only [R, tsum_zero] using h
  have hbound : ∀ᶠ L : ℝ in atTop,
      ‖(∑' i, a L i * finite L i) - ∑' i, b i * plane i‖ ≤
        (∑' i, A i) * (2^j/L^2) + R L := by
    filter_upwards [hrows] with L hL
    have hδ (i : I) : ‖a L i * finite L i - b i * plane i‖ ≤
        A i * (2^j/L^2) + ‖a L i - b i‖ * ‖plane i‖ := by
      rw [show a L i * finite L i - b i * plane i =
        a L i * (finite L i - plane i) + (a L i - b i) * plane i by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      apply add_le_add_left
      exact (mul_le_mul_of_nonneg_left (hL i).1 (norm_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hL i).2.1 (by positivity))
    have hamps := hD.of_norm_bounded (f := fun i => ‖a L i - b i‖ * ‖plane i‖)
      (fun i => by rw [Real.norm_of_nonneg (by positivity)]; exact (hL i).2.2)
    have hs := (hA.mul_right ((2 : ℝ)^j/L^2)).add hamps
    have hdiff := hs.of_norm_bounded hδ
    have hf : Summable (fun i => a L i * finite L i) := by
      simpa only [sub_add_cancel] using hdiff.add hP
    have hs' := (hA.mul_right ((2 : ℝ)^j/L^2)).hasSum.add hamps.hasSum
    rw [hA.tsum_mul_right] at hs'
    exact (hf.hasSum.sub hP.hasSum).norm_le_of_bounded hs' hδ
  refine ⟨hR, hbound, ?_⟩
  have he : Tendsto (fun L : ℝ => (2 : ℝ)^j/L^2) atTop (𝓝 0) :=
    by simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0) :
        Tendsto (fun L : ℝ => L^2) atTop atTop)).const_mul ((2 : ℝ)^j))
  have hh : Tendsto (fun L => (∑' i, A i) * (2^j/L^2) + R L) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (he.const_mul (∑' i, A i)).add hR
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hh)

end TiltedIsing.Impl.Reference.Packet7R1
