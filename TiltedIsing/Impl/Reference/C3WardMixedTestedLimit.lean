-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardMixedTransfer
import all TiltedIsing.Impl.Reference.C3WardTestedLimit
import Mathlib.Tactic

/-! # Tested opposite-chirality Ward limit on the square tori -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem squarePeriod_mixedTestedRiemannSum
    (u : ℝ) (hu : ‖(u : ℂ)‖ < 4 * Real.pi)
    (φ : (ℝ × ℝ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    let d := ((4 * Real.pi : ℝ) : ℂ)⁻¹
    Tendsto (fun L : Set.Ici (1 : ℝ) =>
      let B := Real.sqrt (L.val^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
        (let p := referenceLatticePeriodicMomentum B k
         φ p * gmt20WardSymbol d u p))
      atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
        ∫ p, φ p * gmt20WardSymbol d u p)) := by
  intro d
  have hd : ‖d * (u : ℂ)‖ < 1 := by
    have hp : 0 < 4 * Real.pi := by positivity
    rw [norm_mul, show ‖d‖ = (4 * Real.pi)⁻¹ by
      rw [show d = ((4 * Real.pi : ℝ) : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hp], mul_comm, ← div_eq_mul_inv]
    exact (div_lt_one hp).mpr hu
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {S}
  have hvol : ∀ T ∈ K, referenceLatticeVolume T = 1 := by
    intro T hT
    rw [show T = S from hT]
    simp [S, referenceLatticeVolume]
  have ht : Tendsto (fun L : Set.Ici (1 : ℝ) => L.val) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c =>
      ⟨⟨max c 1, le_max_right _ _⟩, fun L h => (le_max_left c 1).trans h⟩
  have ht' : Tendsto (fun L : Set.Ici (1 : ℝ) => Real.sqrt (L.val^2)) atTop atTop :=
    ht.congr (fun L => (Real.sqrt_sq (zero_le_one.trans L.property)).symm)
  have hS : ∀ᶠ _ : Set.Ici (1 : ℝ) in atTop, S ∈ K := Eventually.of_forall fun _ => rfl
  obtain ⟨A,hA⟩ := hc.bddAbove_image hφ.norm.continuousOn
  let C := ‖d‖ * ‖d * (u : ℂ)‖ / (1 - ‖d * (u : ℂ)‖ ^ 2)
  have hC : 0 ≤ C := by
    have hden : 0 < 1 - ‖d * (u : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (d * (u : ℂ))]
    exact div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hden.le
  refine referenceLatticePeriodicRiemannSum_tendsto_of_continuousAt_ne_zero
    (fun _ : Set.Ici (1 : ℝ) => S) (fun L => Real.sqrt (L.val^2)) K isCompact_singleton hvol hS ht'
    (fun p => φ p * gmt20WardSymbol d u p)
    (fun p _ => hφ.continuousAt.mul (gmt20WardSymbol_continuous d u hd).continuousAt)
    (C := max A 0 * C) (c := 1 / 4) (mul_nonneg (le_max_right _ _) hC) (by norm_num) ?_
  intro p
  rw [norm_mul, mul_assoc]
  refine mul_le_mul ?_ (gmt20WardSymbol_norm_le d u hd p) (norm_nonneg _) (le_max_right _ _)
  by_cases hp : p ∈ tsupport φ
  · exact (hA ⟨p,hp,rfl⟩).trans (le_max_left _ _)
  · have hz : φ p = 0 := by
      by_contra h
      exact hp (subset_closure h)
    rw [hz, norm_zero]
    exact le_max_right _ _

/-- The opposite-label full cutoff limit against a compact Fourier test
vanishing at the origin. The inner limit uses a finite weighted sum of
nonzero transfers and the outer limit uses one inverse area. -/
theorem packet7C3WardMixedMultiplier_testedNestedLimit
    (P : GMT20WardTorusParameters) (hP : ReferenceLatticeWardHasGaussianWidth P 1)
    (hZ : P.wavefunction.val = 1) (hΔ : P.discriminant.val = 1)
    (χ : ReferenceLatticeProfile) :
    ∃ ε > (0 : ℝ), ∀ (u : ℝ), ‖(u : ℂ)‖ < ε →
      ∀ (ω : Bool) (φ : (ℝ × ℝ) → ℂ), Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let B (L : Set.Ici (1 : ℝ)) := Real.sqrt (L.val^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        let hL (L : Set.Ici (1 : ℝ)) : (0 : ℝ) < L.val := zero_lt_one.trans_le L.property
        let hB L := referenceLattice_smul_one_det_ne_zero
          (Real.sqrt_pos.mpr (pow_pos (hL L) 2)).ne'
        let p L := referenceLatticePeriodicMomentum (B L)
        let W L N := packet7C3WardTransferCoefficient (referenceLatticeDatum χ (B L) (hB L) N)
          (u : ℂ) (fun k => P.adaptedPotentialFourier (p L k)) (!ω) ω
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ L, Tendsto (fun N => ∑' k, φ (p L k) * W L N k) atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
            ∫ p, φ p * gmt20WardSymbol (((4 * Real.pi : ℝ) : ℂ)⁻¹) u p)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {S}
  have hvol : ∀ A ∈ K, referenceLatticeVolume A = 1 := by
    intro A hA
    rw [show A = S from hA]
    simp [S, referenceLatticeVolume]
  obtain ⟨ε,hε,H⟩ := packet7C3WardMixedTransfer_tendsto P hP zero_lt_one le_rfl hZ hΔ χ K
    isCompact_singleton hvol
  refine ⟨min ε (4 * Real.pi), lt_min hε (by positivity), ?_⟩
  intro u hu ω φ hφ hc hzero B hL hB p W
  let d := ((4 * Real.pi : ℝ) : ℂ)⁻¹
  let U (L : Set.Ici (1 : ℝ)) :=
    (referenceLatticeVolume (B L) : ℂ)⁻¹ * ∑' k, φ (p L k) * gmt20WardSymbol d u (p L k)
  refine ⟨U, ?_, squarePeriod_mixedTestedRiemannSum u (hu.trans_le (min_le_right _ _)) φ hφ hc⟩
  intro L
  obtain ⟨T,hT,hvanish⟩ := squarePeriod_puncturedTest_finite L.val (hL L) φ hc hzero
  have hgrid : B L = L.val • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change Real.sqrt (L.val^2) • _ = _
    rw [Real.sqrt_sq (hL L).le]
  have hφzero (k : ℤ × ℤ) (hk : k ∉ T) : φ (p L k) = 0 := by
    change φ (referenceLatticePeriodicMomentum (B L) k) = 0
    rw [hgrid]
    exact hvanish k hk
  have hU : U L = ∑ k ∈ T, φ (p L k) *
      ((referenceLatticeVolume (B L) : ℂ)⁻¹ * gmt20WardSymbol d u (p L k)) := by
    unfold U
    rw [tsum_eq_sum (s := T) (fun k hk => by rw [hφzero k hk, zero_mul]), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hU]
  refine (tendsto_finsetSum T fun k hk => ?_).congr fun N =>
    (tsum_eq_sum (s := T) fun k hk => by rw [hφzero k hk, zero_mul]).symm
  have hl := H u (hu.trans_le (min_le_left _ _)) S (by rfl) (L.val^2) (one_le_pow₀ L.property)
    (hB L) k (hT k hk) ω
  simpa only [one_smul] using hl.const_mul (φ (p L k))

end TiltedIsing.Impl.Reference
