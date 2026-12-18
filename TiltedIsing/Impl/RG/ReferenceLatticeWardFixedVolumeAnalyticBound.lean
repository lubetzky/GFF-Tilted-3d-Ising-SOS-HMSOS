-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianAnalyticBound
public import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalEvaluation
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardGaussian
import Mathlib.Tactic

/-! # Route-X input (U) in the actual Ward normalization -/

public section

open Classical PowerSeries

namespace TiltedIsing.Impl.RG

/-- The fixed-volume route-X input (U) for the actual Ward vacuum and unnormalized mixed
insertion. Both are finite series evaluated at complex bare coupling. -/
@[expose] noncomputable def ReferenceLatticeWardFixedVolumeAnalyticBound
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (γ M a : ℝ) : Prop :=
  let vol := referenceLatticeVolume B
  let hvol := (referenceLatticeVolume_pos B hB).ne'
  let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  ∀ (N : ℕ) (g : ℂ), ‖g‖ < γ →
    let D := referenceLatticeDatum χ B hB N
    let W := referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v
    ‖∑' n, coeff n (W (fun _ => ∅) ∅) * g ^ n‖ ≤ M ∧
      ∀ (k : ℤ × ℤ) (ω : Bool),
        ‖∑' n, coeff n (W (referenceLatticeWardTransferSources k ω) Finset.univ) * g ^ n‖ ≤
          M * Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))

/-- Statement.
For a shared profile and compact family of unit-area shapes, one positive bare-coupling
threshold precedes every shape and area (V≥1). The prefactor and positive transfer decay rate
may depend on the physical period matrix. The cutoff, complex bare coupling, transfer label
and chirality are universal inside the fixed-volume predicate. The mixed insertion is
unnormalized. The Fourier multiplier has width `ρ ≥ δ > 0` in the current chart.
The radius may depend on the common lower bound `δ`. -/
theorem referenceLatticeWardFixedVolumeAnalyticBound_gaussianWidth
    (P : GMT20WardTorusParameters) {ρ δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P ρ) (hδ : 0 < δ) (hρ : δ ≤ ρ)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ γ > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ),
      let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0, ∃ M a : ℝ, 0 < a ∧
        ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a := by
  obtain ⟨γ, hγ, h⟩ := referenceLatticeWardUnitFixedVolumeAnalyticBound_gaussianWidth χ K hK hvol δ hδ
  let Δ := P.discriminant.val
  have hΔ : 0 < Δ := P.discriminant.property
  let lam : ℂ := ((P.wavefunction.val * Real.sqrt Δ : ℝ) : ℂ)⁻¹
  refine ⟨Δ * γ, mul_pos hΔ hγ, ?_⟩
  intro S hS V hV B hB
  obtain ⟨M, a, hM, ha, hbound⟩ := h S hS V hV hB
  refine ⟨M * (1 + ‖lam ^ 2‖), a, ha, ?_⟩
  unfold ReferenceLatticeWardFixedVolumeAnalyticBound
  dsimp only
  intro N g hg
  let D := referenceLatticeDatum χ B hB N
  let c := lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2 * g
  have hc : ‖c‖ < γ := by
    change ‖(_ * (P.wavefunction.val : ℂ) ^ 2) * g‖ < γ
    rw [referenceLatticeWardCouplingMultiplier_eq P, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, ← div_eq_inv_mul, div_lt_iff₀ hΔ]
    simpa only [mul_comm γ Δ] using hg
  have hvs : (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)) =
      fun p => (referenceLatticeWardGaussianWidthWeight ρ 0 (referenceLatticePeriodicMomentum B p) : ℂ) :=
    funext fun p => hP (referenceLatticePeriodicMomentum B p)
  let vol := referenceLatticeVolume B
  let hv0 := (referenceLatticeVolume_pos B hB).ne'
  have hu := hbound ρ hρ N c hc
  constructor
  · rw [referenceLatticeCarrierWardTwoSourceSeries_tsum_eq_unitCarrier P D vol hv0 rfl]
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, Subalgebra.coe_one,
      referenceLatticeCarrierWardInsertion_one, hvs]
    exact hu.1.trans (by nlinarith [mul_nonneg hM.le (norm_nonneg (lam ^ 2))])
  · intro k ω
    rw [referenceLatticeCarrierWardMixedSeries_tsum_eq_unitCarrier P D vol hv0 rfl, norm_mul, hvs]
    calc
      _ ≤ ‖lam ^ 2‖ * (M * Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) :=
        mul_le_mul_of_nonneg_left (hu.2 k ω) (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg hM.le (Real.exp_pos (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))).le]

/-- The physical analytic bound for the unit-width potential. -/
theorem referenceLatticeWardFixedVolumeAnalyticBound_gaussian
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ γ > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ),
      let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0, ∃ M a : ℝ, 0 < a ∧
        ReferenceLatticeWardFixedVolumeAnalyticBound P χ B hB γ M a := by
  exact referenceLatticeWardFixedVolumeAnalyticBound_gaussianWidth P
    (referenceLatticeWardHasGaussianWidth_one P hP) zero_lt_one le_rfl χ K hK hvol

end TiltedIsing.Impl.RG
