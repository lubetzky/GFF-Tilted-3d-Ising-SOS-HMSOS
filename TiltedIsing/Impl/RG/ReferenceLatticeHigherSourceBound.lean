-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardFiniteSources
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherSourcePolarization
public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianWidth
import Mathlib.Tactic

/-! # Joint source-amplitude bound at the transported Gaussian width -/

public section

open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem projectedSource_coefficient (F : Finset (ℤ × ℤ))
    (A : Bool → (ℤ × ℤ) → ℂ) (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeWardSourceCoefficient (referenceLatticeWardProjectedSource F A) ω p =
      if p ∈ F then A ω p else 0 := by
  unfold referenceLatticeWardSourceCoefficient referenceLatticeWardProjectedSource
  rw [Finset.sum_map]
  change (∑ x ∈ (Finset.univ : Finset Bool) ×ˢ F,
    if x.1 = ω ∧ x.2 = p then A x.1 x.2 else 0) = _
  rw [Finset.sum_product]
  cases ω <;> simp [Fintype.sum_bool, Finset.sum_ite_eq']

private theorem projectedSource_cost_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (F : Finset (ℤ × ℤ))
    {m : ℕ} (A : Fin m → Bool → (ℤ × ℤ) → ℂ) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    referenceLatticeWardSourceCost B
      (referenceLatticeWardProjectedSource F (fun ω p => ∑ i, z i * A i ω p)) ≤
      (∑ p ∈ F, referenceLatticeWardSobolevWeight B p *
        ((∑ i, ‖A i true p‖) ^ 2 + (∑ i, ‖A i false p‖) ^ 2)) /
          referenceLatticeVolume B := by
  let J := referenceLatticeWardProjectedSource F (fun ω p => ∑ i, z i * A i ω p)
  have hF : J.image (fun j => j.momentum) ⊆ F := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨ω, q⟩, hq, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_product.mp hq).2
  have hnorm (ω : Bool) (p : ℤ × ℤ) (hp : p ∈ F) :
      ‖referenceLatticeWardSourceCoefficient J ω p‖ ≤ ∑ i, ‖A i ω p‖ := by
    rw [projectedSource_coefficient, if_pos hp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hz i)
  unfold referenceLatticeWardSourceCost
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ ∑ p ∈ J.image (fun j => j.momentum), referenceLatticeWardSobolevWeight B p *
          ((∑ i, ‖A i true p‖) ^ 2 + (∑ i, ‖A i false p‖) ^ 2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hnorm true p (hF hp)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hnorm false p (hF hp)) 2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hF fun p _ _ => by
      unfold referenceLatticeWardSobolevWeight
      positivity

/-- The annular finite source amplitude polydisc is uniformly bounded in the
ultraviolet cutoff. The coupling disc serves every width above the common
positive lower bound and every shape in the compact family. The finite list
and its transfer set need only be fixed after choosing the period lattice. -/
theorem referenceLatticeWardProjectedSources_bounded_of_gaussianWidth
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ),
      let B := Real.sqrt V • S
      ∀ (hB : B.det ≠ 0) (F : Finset (ℤ × ℤ)) (m : ℕ)
        (A : Fin m → Bool → (ℤ × ℤ) → ℂ),
        ∃ M > (0 : ℝ), ∀ (w : ℝ), δ ≤ w →
          ∀ (N : ℕ) (g : ℂ), ‖g‖ < γ →
          ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ 1) →
          ‖referenceLatticeTorusPartition χ B hB N g
            (fun p => (referenceLatticeWardGaussianWidthWeight w 0
              (referenceLatticePeriodicMomentum B p) : ℂ))
            (referenceLatticeWardProjectedSource F
              (fun ω p => ∑ i, z i * A i ω p))‖ ≤ M := by
  obtain ⟨C, γ, hC, hγ, hbound⟩ :=
    referenceLatticeWardGeneratingPolynomial_norm_le_of_width χ K hK hvol δ hδ
  refine ⟨γ, hγ, fun S hS V hV => ?_⟩
  dsimp only
  intro hB F m A
  let B := Real.sqrt V • S
  obtain ⟨T, _, hT⟩ := hbound S hS V hV hB
  let E := (∑ p ∈ F, referenceLatticeWardSobolevWeight B p *
    ((∑ i, ‖A i true p‖) ^ 2 + (∑ i, ‖A i false p‖) ^ 2)) / referenceLatticeVolume B
  refine ⟨Real.exp (2 * C * E + 2 * C * V + 8 * C * γ * T), Real.exp_pos _, ?_⟩
  intro w hw N g hg z hz
  refine (hT w hw 0 (by norm_num) N g hg _).trans (Real.exp_le_exp.mpr ?_)
  have hc := mul_le_mul_of_nonneg_left (projectedSource_cost_le B F A z hz)
    (show 0 ≤ 2 * C by positivity)
  change 2 * C * referenceLatticeWardSourceCost B
    (referenceLatticeWardProjectedSource F (fun ω p => ∑ i, z i * A i ω p)) +
      2 * C * V + 8 * C * γ * T ≤ 2 * C * E + 2 * C * V + 8 * C * γ * T
  linarith only [hc]

private theorem projectedSource_insertion
    (D : ReferenceLatticeCarrierDatum) (F : Finset (ℤ × ℤ))
    (A : Bool → (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierSourceInsertion D (referenceLatticeWardProjectedSource F A) =
      ∑ ω : Bool, ∑ p ∈ F, A ω p • referenceLatticeCarrierDensityFourier D ω p := by
  rw [referenceLatticeCarrierSourceInsertion, referenceLatticeWardProjectedSource, Finset.sum_map]
  exact Finset.sum_product (Finset.univ : Finset Bool) F
    (fun x => A x.1 x.2 • referenceLatticeCarrierDensityFourier D x.1 x.2)

private theorem sourceInsertion_eq_sum_coefficients
    (D : ReferenceLatticeCarrierDatum) (F : Finset (ℤ × ℤ)) (J : ReferenceDensityTorusSource)
    (hF : ∀ j ∈ J, j.momentum ∈ F) :
    referenceLatticeCarrierSourceInsertion D J =
      ∑ ω : Bool, ∑ p ∈ F, referenceLatticeWardSourceCoefficient J ω p •
        referenceLatticeCarrierDensityFourier D ω p := by
  let f (ω : Bool) (p : ℤ × ℤ) (j : ReferenceDensityTorusSourceTerm) :=
    (if j.chirality = ω ∧ j.momentum = p then j.coefficient else 0) •
      referenceLatticeCarrierDensityFourier D ω p
  symm
  calc
    _ = ∑ ω : Bool, ∑ p ∈ F, ∑ j ∈ J, f ω p j := by
      simp only [referenceLatticeWardSourceCoefficient, Finset.sum_smul, f]
    _ = ∑ ω : Bool, ∑ j ∈ J, ∑ p ∈ F, f ω p j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j ∈ J, ∑ ω : Bool, ∑ p ∈ F, f ω p j := Finset.sum_comm
    _ = _ := by
      unfold referenceLatticeCarrierSourceInsertion
      refine Finset.sum_congr rfl fun j hj => ?_
      calc
        _ = ∑ ω : Bool, if j.chirality = ω then
            j.coefficient • referenceLatticeCarrierDensityFourier D ω j.momentum else 0 := by
          apply Finset.sum_congr rfl
          intro ω _
          by_cases hω : j.chirality = ω
          · simp [f, hω, hF j hj, ite_smul, Finset.sum_ite_eq']
          · simp [f, hω]
        _ = _ := by simp [Finset.sum_ite_eq']

/-- Amplitudes in the projected source polynomial insert exactly the linear
combination of the original finite density tests, even when their supports overlap. -/
theorem referenceLatticeWardProjectedSource_insertion_eq_sum
    (D : ReferenceLatticeCarrierDatum) (F : Finset (ℤ × ℤ))
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource)
    (hF : ∀ i j, j ∈ J i → j.momentum ∈ F) (z : Fin m → ℂ) :
    referenceLatticeCarrierSourceInsertion D
      (referenceLatticeWardProjectedSource F
        (fun ω p => ∑ i, z i * referenceLatticeWardSourceCoefficient (J i) ω p)) =
      ∑ i, z i • referenceLatticeCarrierSourceInsertion D (J i) := by
  have hins (i : Fin m) := sourceInsertion_eq_sum_coefficients D F (J i) (hF i)
  rw [projectedSource_insertion]
  simp_rw [hins, Finset.sum_smul, mul_smul, Finset.smul_sum]
  simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin m)))]

/-- At finite cutoff, the scalar polydisc bounds the unnormalized moment
with one instance of each marked source at the same coupling. -/
theorem referenceLatticeCarrierHigherMoment_norm_le_of_polydisc
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : (ℤ × ℤ) → ℂ)
    (F : Finset (ℤ × ℤ)) {m : ℕ} (J : Fin m → ReferenceDensityTorusSource)
    (hF : ∀ i j, j ∈ J i → j.momentum ∈ F) (M : ℝ)
    (hbound : ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖referenceLatticeCarrierPartition D g v
        (referenceLatticeWardProjectedSource F
          (fun ω p => ∑ i, z i * referenceLatticeWardSourceCoefficient (J i) ω p))‖ ≤ M) :
    let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let X (i : Fin m) : Algebra.even n :=
      ⟨referenceLatticeCarrierSourceInsertion D (J i),
        (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (J i)).1⟩
    let I := referenceLatticeCarrierInteraction D g v
    ‖gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (IsNilpotent.exp I * (↑(∏ i, X i) : Algebra n))‖ ≤ M := by
  intro n X I
  let G := gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
  let E : Algebra n →ₗ[ℂ] ℂ := G.comp (LinearMap.mulLeft ℂ (IsNilpotent.exp I))
  rw [← gaussianExpectationLinearMap_apply]
  change ‖E (∏ i, X i : Algebra.even n)‖ ≤ M
  apply referenceLatticeHigherSourceMoment_norm_le_of_sourceCircles E X
    (fun i => (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (J i)).2)
  intro ε z hz
  let a (i : Fin m) : ℂ := z * referenceLatticeSourceSign (ε i)
  let J' := referenceLatticeWardProjectedSource F (fun ω p =>
    ∑ i, a i * referenceLatticeWardSourceCoefficient (J i) ω p)
  have ha (i : Fin m) : ‖a i‖ ≤ 1 := by
    dsimp only [a]
    rw [norm_mul, hz]
    cases ε i <;> simp [referenceLatticeSourceSign]
  have hJ' := referenceLatticeCarrierSourceInsertion_even_zeroScalar D J'
  have hI := referenceLatticeCarrierInteraction_even_zeroScalar D g v
  have hsource : referenceLatticeCarrierSourceInsertion D J' =
      z • ∑ i, (referenceLatticeSourceSign (ε i) : ℂ) • (X i : Algebra n) := by
    dsimp only [J']
    rw [referenceLatticeWardProjectedSource_insertion_eq_sum D F J hF]
    simp only [Finset.smul_sum, smul_smul, a, X]
  have heq : referenceLatticeCarrierPartition D g v J' =
      E (IsNilpotent.exp (z • ∑ i, (referenceLatticeSourceSign (ε i) : ℂ) •
        (X i : Algebra n))) := by
    rw [referenceLatticeCarrierPartition, grassmannExp_eq_nilpotent_exp,
      referenceLatticeCarrierInsertion, IsNilpotent.exp_add_of_commute (hI.1.commute _)
        (grassmannEven_zeroScalar_isNilpotent _ hI.1 hI.2)
        (grassmannEven_zeroScalar_isNilpotent _ hJ'.1 hJ'.2), hsource,
      ← gaussianExpectationLinearMap_apply]
    rfl
  rw [← heq]
  exact hbound a ha

end TiltedIsing.Impl.RG
