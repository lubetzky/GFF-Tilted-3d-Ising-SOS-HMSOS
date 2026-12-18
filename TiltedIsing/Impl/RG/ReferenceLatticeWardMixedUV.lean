-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardFourierInversion
public import TiltedIsing.Impl.RG.ReferenceLatticeWardMixedSymbol
import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalShift
import Mathlib.Tactic

/-! # The fixed-volume mixed covariance after ultraviolet removal -/

public section

open Classical Filter Topology PowerSeries

namespace TiltedIsing.Impl.RG

open PowerSeriesEval

/-- The positive Fourier character for the physical transfer label. -/
@[expose] noncomputable def referenceLatticeWardFourierCharacter
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (k : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * (momentumPairing (referenceLatticePeriodicMomentum B k) x : ℂ))

private theorem referenceLatticeWardFourierCharacter_norm
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (k : ℤ × ℤ) :
    ‖referenceLatticeWardFourierCharacter B x k‖ = 1 := by
  simp [referenceLatticeWardFourierCharacter, Complex.norm_exp]

/-- The finite Fourier sum written over the entire periodic lattice, inserting
zero at all labels absent at this ultraviolet cutoff. -/
theorem referenceLatticeTwoEdgeCovariance_mixed_eq_tsum
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    let S := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)
    referenceLatticeTwoEdgeCovariance P χ B hB N false (!ω) ω
        (referenceLatticeWardDualPosition P x) =
      (referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
        if -k ∈ S then referenceLatticeWardFourierCharacter B x k *
          referenceLatticeWardCutoffTransfer P χ B hB N k ω else 0 := by
  intro S
  rw [referenceLatticeTwoEdgeCovariance_mixed_eq_fourierSum]
  congr 1
  rw [tsum_eq_sum (s := S.image Neg.neg)]
  · rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [neg_neg, if_pos hk]
    congr 1
    unfold referenceLatticeWardFourierCharacter referenceLatticeDifferencePhase
    rw [referenceLatticeWardPeriodicMomentum_neg]
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  · intro k hk
    exact if_neg fun h => hk (Finset.mem_image.mpr ⟨-k, h, neg_neg k⟩)

/-- From an absolutely convergent reciprocal and a geometric coefficient bound,
the evaluated transfer is bounded by the corresponding geometric sum. -/
theorem referenceLatticeWardCutoffTransfer_norm_le_of_coefficientBound
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (k : ℤ × ℤ) (ω : Bool)
    {R A : ℝ} (hR : ‖(P.bareQuartic : ℂ)‖ < R)
    (hInv : AbsConv (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹ (P.bareQuartic : ℂ))
    (hA : ∀ r, ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * R ^ r ≤ A) :
    ‖referenceLatticeWardCutoffTransfer P χ B hB N k ω‖ ≤
      A * (1 - ‖(P.bareQuartic : ℂ)‖ / R)⁻¹ := by
  have hR0 := (norm_nonneg (P.bareQuartic : ℂ)).trans_lt hR
  let q := ‖(P.bareQuartic : ℂ)‖ / R
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hR0).2 hR
  have hgeo := (hasSum_geometric_of_lt_one hq0 hq1).mul_left A
  refine (referenceLatticeWardCutoffTransfer_hasSum_of_inverse P χ B hB N k ω hInv).2.norm_le_of_bounded
    hgeo fun r => ?_
  rw [norm_mul, norm_pow, show q ^ r = ‖(P.bareQuartic : ℂ)‖ ^ r / R ^ r from div_pow _ _ _]
  calc
    _ = (‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * R ^ r) *
        (‖(P.bareQuartic : ℂ)‖ ^ r / R ^ r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA r) (by positivity)

/-- The ultraviolet limit of the covariance from its actual fixed-volume transfer limits.
The zero transfer remains a separate additive contribution with one inverse area. -/
theorem referenceLatticeTwoEdgeCovariance_mixed_tendsto_of_transferLimits_of_symbol
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (x : ℝ × ℝ)
    (Φ : (ℝ × ℝ) → ℂ) (z : ℂ) {R : ℝ} (hR : ‖(P.bareQuartic : ℂ)‖ < R)
    (A : ℤ × ℤ → ℝ) (hA : Summable A)
    (hInv : ∀ᶠ N in atTop, AbsConv (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹
      (P.bareQuartic : ℂ))
    (hcoeff : ∀ᶠ N in atTop, ∀ k r,
      ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * R ^ r ≤ A k)
    (hlim : ∀ k, Tendsto (fun N => referenceLatticeWardCutoffTransfer P χ B hB N k ω)
      atTop (𝓝 (if k = 0 then z else Φ (referenceLatticePeriodicMomentum B k)))) :
    Tendsto (fun N => referenceLatticeTwoEdgeCovariance P χ B hB N false (!ω) ω
      (referenceLatticeWardDualPosition P x)) atTop
      (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
        referenceLatticeWardFourierCharacter B x k *
          (if k = 0 then z else Φ (referenceLatticePeriodicMomentum B k)))) := by
  let S N := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)
  let c := referenceLatticeWardFourierCharacter B x
  let Q := (1 - ‖(P.bareQuartic : ℂ)‖ / R)⁻¹
  have hA0 (k : ℤ × ℤ) : 0 ≤ A k := by
    obtain ⟨N, hN⟩ := hcoeff.exists
    exact (by positivity : 0 ≤ ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω 0‖ *
      R ^ (0 : ℕ)).trans (hN k 0)
  have hQ : 0 ≤ Q := by
    apply inv_nonneg.mpr
    have hR0 := (norm_nonneg (P.bareQuartic : ℂ)).trans_lt hR
    exact sub_nonneg.mpr ((div_lt_one hR0).2 hR).le
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun N k => if -k ∈ S N then c k * referenceLatticeWardCutoffTransfer P χ B hB N k ω else 0)
    (hA.mul_right Q)
    (fun k => ((hlim k).const_mul (c k)).congr' (by
      filter_upwards [referenceLatticeCarrierDifferenceSet_eventually_mem χ B hB (-k)] with N hN
      exact (if_pos hN).symm))
    (by
      filter_upwards [hInv, hcoeff] with N hI hC k
      split_ifs
      · rw [norm_mul, referenceLatticeWardFourierCharacter_norm, one_mul]
        exact referenceLatticeWardCutoffTransfer_norm_le_of_coefficientBound P χ B hB N k ω
          hR hI (hC k)
      · rw [norm_zero]
        exact mul_nonneg (hA0 k) hQ)
  exact (ht.const_mul (referenceLatticeVolume B : ℂ)⁻¹).congr fun N =>
    (referenceLatticeTwoEdgeCovariance_mixed_eq_tsum P χ B hB N ω x).symm

/-- The fixed-volume Fourier reconstruction for the unit-width symbol. -/
theorem referenceLatticeTwoEdgeCovariance_mixed_tendsto_of_transferLimits
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (x : ℝ × ℝ)
    (d a z : ℂ) {R : ℝ} (hR : ‖(P.bareQuartic : ℂ)‖ < R)
    (A : ℤ × ℤ → ℝ) (hA : Summable A)
    (hInv : ∀ᶠ N in atTop, AbsConv (referenceLatticeWardVacuumSeries P χ B hB N)⁻¹
      (P.bareQuartic : ℂ))
    (hcoeff : ∀ᶠ N in atTop, ∀ k r,
      ‖referenceLatticeWardTransferCoefficient P χ B hB N k ω r‖ * R ^ r ≤ A k)
    (hlim : ∀ k, Tendsto (fun N => referenceLatticeWardCutoffTransfer P χ B hB N k ω)
      atTop (𝓝 (if k = 0 then z else gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k)))) :
    Tendsto (fun N => referenceLatticeTwoEdgeCovariance P χ B hB N false (!ω) ω
      (referenceLatticeWardDualPosition P x)) atTop
      (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
        referenceLatticeWardFourierCharacter B x k *
          (if k = 0 then z else gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k)))) := by
  exact referenceLatticeTwoEdgeCovariance_mixed_tendsto_of_transferLimits_of_symbol P χ B hB ω x
    (gmt20WardSymbol d a) z hR A hA hInv hcoeff hlim

/-- The physical Gaussian mixed multiplier is in its geometric-series domain
when the bare coupling has norm below `4πΔ`. -/
theorem referenceLatticeWardSymbol_coupling_norm_lt_one
    (P : GMT20WardTorusParameters)
    (hg : ‖(P.bareQuartic : ℂ)‖ < 4 * Real.pi * P.discriminant.val) :
    ‖(referenceLatticeWardBubbleScale P / ((4 * Real.pi : ℝ) : ℂ)) *
      ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)‖ < 1 := by
  let Z := P.wavefunction.val
  let Δ := P.discriminant.val
  have hZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.wavefunction.property.ne'
  have hΔ : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.discriminant.property.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt Δ : ℂ) ^ 2 = Δ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt P.discriminant.property.le]
  have he : (referenceLatticeWardBubbleScale P / ((4 * Real.pi : ℝ) : ℂ)) *
      ((P.bareQuartic * Z ^ 2 : ℝ) : ℂ) =
      (P.bareQuartic : ℂ) / ((4 * Real.pi * Δ : ℝ) : ℂ) := by
    unfold referenceLatticeWardBubbleScale
    change (((Z * Real.sqrt Δ : ℝ) : ℂ)⁻¹ ^ 2 / ((4 * Real.pi : ℝ) : ℂ)) * _ = _
    push_cast
    rw [inv_pow, mul_pow, hsq]
    field_simp
  rw [show P.wavefunction.val = Z by rfl, he, norm_div, Complex.norm_real (4 * Real.pi * Δ), Real.norm_eq_abs,
    abs_of_pos (show 0 < 4 * Real.pi * Δ by exact mul_pos (by positivity) P.discriminant.property)]
  exact (div_lt_one (mul_pos (by positivity) P.discriminant.property)).2 hg

/-- Statement (fixed-volume part).
For the Gaussian potential on compact unit-area shapes, a single bare-coupling
threshold precedes all shapes and physical areas. At every fixed torus the actual
mixed covariance has a UV limit. All nonzero transfers are sampled values of the
same physical Ward symbol. The shape-dependent zero transfer is bounded by a
constant common to the entire shape and area family. -/
theorem referenceLatticeMixedDensity_fixedVolumeLimit_of_gaussianWidth
    (P : GMT20WardTorusParameters) {ρ δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P ρ) (hδ : 0 < δ) (hρ : δ ≤ ρ)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ g : ℝ, ‖(g : ℂ)‖ < ε →
      let P' := { P with bareQuartic := g }
      ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0,
        ∀ ω : Bool, ∃ z : ℂ, ‖z‖ ≤ C ∧
          (∀ᶠ N in atTop, referenceLatticeGMT20WardInsertion P' χ B hB N 1 ≠ 0) ∧
          ∀ x : ℝ × ℝ,
            let d := referenceLatticeWardBubbleScale P' / ((4 * Real.pi : ℝ) : ℂ)
            let a : ℂ := ((P'.bareQuartic * P'.wavefunction.val ^ 2 : ℝ) : ℂ)
            Tendsto (fun N => referenceLatticeTwoEdgeCovariance P' χ B hB N false (!ω) ω
              (referenceLatticeWardDualPosition P' x)) atTop
              (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
                referenceLatticeWardFourierCharacter B x k *
                  (if k = 0 then z else gmt20WardSymbol d a (ρ • referenceLatticePeriodicMomentum B k)))) := by
  obtain ⟨R, C, hR, hC, h⟩ := referenceLatticeWardFixedVolume_inputs_of_routeX_of_gaussianWidth P hP hδ hρ χ K hK hvol
  let ε := min R (4 * Real.pi * P.discriminant.val)
  have hε : 0 < ε := lt_min hR (mul_pos (by positivity) P.discriminant.property)
  refine ⟨ε, C, hε, hC, ?_⟩
  intro g hg P' S hS V hV B hB ω
  have hgR : ‖(P'.bareQuartic : ℂ)‖ < R := hg.trans_le (min_le_left _ _)
  have hd := referenceLatticeWardSymbol_coupling_norm_lt_one P' (hg.trans_le (min_le_right _ _))
  obtain ⟨A, b, _, hA, _, hI, _, hcoeff, hb, hlim, hz⟩ := h g hgR S hS V hV hB
  let z := ∑' r, b ω 0 r * (P'.bareQuartic : ℂ) ^ r
  refine ⟨z, hz ω, hI.mono (fun N hN =>
    (referenceLatticeWardCutoffTransfer_hasSum_of_inverse P' χ B hB N 0 ω hN).1), ?_⟩
  intro x d a
  apply referenceLatticeTwoEdgeCovariance_mixed_tendsto_of_transferLimits_of_symbol P' χ B hB ω x
    (fun p => gmt20WardSymbol d a (ρ • p)) z hgR A hA hI (hcoeff.mono fun N hN k r => hN k ω r)
  intro k
  by_cases hk : k = 0
  · subst k
    simpa only [ite_true] using hlim 0 ω
  · have ht := hlim k ω
    simp_rw [hb k hk ω] at ht
    have hPot : ReferenceLatticeWardHasGaussianWidth P' ρ := hP
    rw [(referenceLatticeWardExplicitChain_hasSum_symbol_of_gaussianWidth P' hPot B hB k hk ω hd).tsum_eq] at ht
    simpa only [if_neg hk] using ht

/-- The fixed-volume mixed limit for the unit-width potential. -/
theorem referenceLatticeMixedDensity_fixedVolumeLimit
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0, ‖(P.bareQuartic : ℂ)‖ < ε →
        ∀ ω : Bool, ∃ z : ℂ, ‖z‖ ≤ C ∧
          (∀ᶠ N in atTop, referenceLatticeGMT20WardInsertion P χ B hB N 1 ≠ 0) ∧
          ∀ x : ℝ × ℝ,
            let d := referenceLatticeWardBubbleScale P / ((4 * Real.pi : ℝ) : ℂ)
            let a : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)
            Tendsto (fun N => referenceLatticeTwoEdgeCovariance P χ B hB N false (!ω) ω
              (referenceLatticeWardDualPosition P x)) atTop
              (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ * ∑' k : ℤ × ℤ,
                referenceLatticeWardFourierCharacter B x k *
                  (if k = 0 then z else gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k)))) := by
  obtain ⟨ε, C, hε, hC, h⟩ := referenceLatticeMixedDensity_fixedVolumeLimit_of_gaussianWidth P
    (referenceLatticeWardHasGaussianWidth_one P hP) zero_lt_one le_rfl χ K hK hvol
  refine ⟨ε, C, hε, hC, fun S hS V hV hB hg => ?_⟩
  simpa only [one_smul] using (h P.bareQuartic hg S hS V hV hB)

end TiltedIsing.Impl.RG
