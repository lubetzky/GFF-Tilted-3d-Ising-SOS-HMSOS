-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairDensityChain
public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairTaylorQuotient
import TiltedIsing.Impl.RG.ReferenceLatticeWardChainLimit
import TiltedIsing.Impl.RG.SharpTwoEdgeChainLimit
import Mathlib.Tactic

/-! # Evaluated ultraviolet limit for a fixed nonzero density transfer -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Topology Metric PowerSeries Grassmann
open scoped Polynomial

private theorem sameDensityChain_tsum
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (k : ℤ × ℤ) (hk : k ≠ 0)
    (w v g : ℂ) (ω : Bool)
    (hg : ‖((1 : ℂ) / ((4 * Real.pi : ℝ) : ℂ)) * (v * g)‖ < 1) :
    let β a := -referenceLatticeExplicitBubble B a k
    let τ := ((v * g) / ((4 * Real.pi : ℝ) : ℂ)) ^ 2
    (∑' r, referenceDensityAlternatingChain (fun a => -(w⁻¹ * referenceLatticeExplicitBubble B a k))
      (w * v) r ω ω * g ^ r) = w⁻¹ * (β ω + β ω * τ / (1 - τ)) := by
  intro β τ
  let f r := referenceDensityAlternatingChain β (v * g) r ω ω
  have htail : HasSum (fun r => f (r + 1)) (β ω * τ / (1 - τ)) := by
    have h := referenceLatticeExplicitBubble_sameChain_correction_hasSum B hB k hk 1 (v * g) ω hg
    dsimp only [f, β, τ] at *
    simpa only [one_div, one_mul, neg_one_mul, div_eq_mul_inv, mul_comm (↑(4 * Real.pi) : ℂ)⁻¹ (v * g)] using h
  have hsum : Summable f := (summable_nat_add_iff 1).mp htail.summable
  have hzero : f 0 = β ω := by simp [f, referenceDensityAlternatingChain]
  have hfactor (r : ℕ) :
      referenceDensityAlternatingChain (fun a => -(w⁻¹ * referenceLatticeExplicitBubble B a k))
        (w * v) r ω ω * g ^ r = w⁻¹ * f r := by
    by_cases hw : w = 0
    · subst w
      cases r <;> simp [referenceDensityAlternatingChain]
    have hβ : (fun a => -(w⁻¹ * referenceLatticeExplicitBubble B a k)) =
        fun a => w⁻¹ * β a := by funext a; simp [β]
    have hf : f r = g ^ r * referenceDensityAlternatingChain β v r ω ω := by
      simpa only [f, mul_comm v g, one_mul, one_pow] using
        referenceDensityAlternatingChain_smul β v 1 g r ω ω
    rw [hβ, referenceDensityAlternatingChain_smul β v, hf]
    simp only [pow_succ _ r, inv_pow]
    field_simp
    <;> ring
  simp_rw [hfactor]
  rw [tsum_mul_left, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hzero, htail.tsum_eq]

/-- The equal-chirality connected Fourier transfer at fixed nonzero label has its
evaluated ultraviolet limit on a common coupling disc. The full readout includes
the free term; subtracting that term leaves the Gaussian correction in the chain
formula. The two labels are exact Fourier sources on the adapted carrier. -/
theorem referenceLatticeSameDensityTransfer_tendsto_of_gaussianWidth
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
      ∀ (hB : B.det ≠ 0) (k : ℤ × ℤ), k ≠ 0 → ∀ (ω : Bool) (g : ℂ), ‖g‖ < ε →
        let D := referenceLatticeDatum χ B hB
        let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
        let J : Fin 2 → ReferenceDensityTorusSource :=
          fun i => if i = 0 then {⟨ω, k, 1⟩} else {⟨ω, -k, 1⟩}
        let W N A := referenceLatticeCarrierWardInsertion (D N) g v
          (referenceLatticeCarrierHigherSourceProduct (D N) J A)
        let β := -referenceLatticeExplicitBubble B ω k
        let τ := ((v k * g) / ((4 * Real.pi : ℝ) : ℂ)) ^ 2
        Tendsto (fun N => referenceTorus_terminalCoefficient (W N) (W N ∅)) atTop
          (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ * (β + β * τ / (1 - τ)))) := by
  obtain ⟨γ, hγ, hsource⟩ := referenceLatticeWardProjectedSources_bounded_of_gaussianWidth
    χ K hK hvol δ hδ
  obtain ⟨η, hη, hvac⟩ := referenceLatticeWardVacuum_unitCarrier_eventually_norm_ge_of_gaussianWidth
    P hP hδ hw χ K hK hvol
  let R := min η γ
  let s := R / 2
  let ε := min s (4 * Real.pi)
  have hR : 0 < R := lt_min hη hγ
  have hs : 0 < s := half_pos hR
  have hsR : s < R := by dsimp [s]; linarith
  refine ⟨ε, lt_min hs (by positivity), ?_⟩
  intro S hS V hV B hB k hk ω g hg D v J W β τ
  have hsγ : s < γ := hsR.trans_le (min_le_right _ _)
  have hRη : R ≤ η := min_le_left _ _
  have hdet (T : Matrix (Fin 2) (Fin 2) ℝ) (hT : T ∈ K) : T.det ≠ 0 := by
    intro hz
    simpa [referenceLatticeVolume, hz] using hvol T hT
  obtain ⟨C, hC, hbubble⟩ := referenceLattice_compact_torusBubble_uniformBound χ K hK hdet hvol
  obtain ⟨d, hd, hVac⟩ := hvac S hS V hV hB
  let p N A := referenceLatticeCarrierInsertionPolynomial (D N) v
    (referenceLatticeCarrierHigherSourceProduct (D N) J A)
  let F : ℕ → ℂ[X] := fun N => referenceLatticeSourceMomentNumerator (p N)
  let Q : ℕ → ℂ[X] := fun N => (p N ∅) ^ 2
  have hVacPoly : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ < R →
      d ^ 2 ≤ ‖(Q N).eval z‖ := by
    filter_upwards [hVac] with N hN z hz
    have he := hN z (hz.le.trans hRη)
    rw [show (Q N).eval z = ((p N ∅).eval z) ^ 2 by simp [Q], norm_pow]
    apply pow_le_pow_left₀ hd.le
    simpa only [p, referenceLatticeCarrierInsertionPolynomial_eval,
      referenceLatticeCarrierHigherSourceProduct, Finset.prod_empty, Subalgebra.coe_one,
      referenceLatticeCarrierWardInsertion_one, referenceLatticeTorusPartition, D, v, B] using he
  have hp0 (N : ℕ) : (p N ∅).coeff 0 = 1 := by
    rw [referenceLatticeCarrierInsertionPolynomial_coeff]
    simp [referenceLatticeCarrierHigherSourceProduct, gaussianExpectationLinearMap_apply,
      gaussianExpectation_one]
  have hQ0 (N : ℕ) : (Q N).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change ((p N ∅) ^ 2).eval 0 = 1
    rw [Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hp0, one_pow]
  let G := Finset.univ.biUnion fun i => (J i).image fun j => j.momentum
  have hG (i : Fin 2) (j : ReferenceDensityTorusSourceTerm) (hj : j ∈ J i) :
      j.momentum ∈ G := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hj⟩
  have hmoment (A : Finset (Fin 2)) : ∃ M > (0 : ℝ),
      ∀ (N : ℕ) (z : ℂ), ‖z‖ = s → ‖(p N A).eval z‖ ≤ M := by
    let l := Fintype.card (↥A)
    let e : (↥A) ≃ Fin l := Fintype.equivFin _
    let X (i : Fin l) := J (e.symm i).val
    obtain ⟨M, hM, hMpoly⟩ := hsource S hS V hV hB G l
      (fun i => referenceLatticeWardSourceCoefficient (X i))
    refine ⟨M, hM, fun N z hz => ?_⟩
    have hn := referenceLatticeCarrierHigherMoment_norm_le_of_polydisc (D N) z v G X
      (fun i j hj => hG (e.symm i).val j hj) M (fun a ha => by
        have he : v = (fun p => (referenceLatticeWardGaussianWidthWeight w 0
            (referenceLatticePeriodicMomentum B p) : ℂ)) := funext fun p => hP _
        rw [he]
        exact hMpoly w hw N z (hz ▸ hsγ) a ha)
    let Y (i : Fin 2) : Algebra.even (Fintype.card (ReferenceLatticeCarrierFieldMode (D N))) :=
      ⟨referenceLatticeCarrierSourceInsertion (D N) (J i),
        (referenceLatticeCarrierSourceInsertion_even_zeroScalar (D N) (J i)).1⟩
    have hprod : (∏ i : Fin l, Y (e.symm i).val) = ∏ i ∈ A, Y i := by
      rw [Finset.prod_subtype A (fun _ => Iff.rfl)]
      exact e.symm.prod_comp (fun i : ↥A => Y i.val)
    rw [referenceLatticeCarrierInsertionPolynomial_eval, referenceLatticeCarrierWardInsertion,
      grassmannExp_eq_nilpotent_exp]
    dsimp only at hn
    rw [hprod] at hn
    exact hn
  choose M hM using hmoment
  let T := ∑ A : Finset (Fin 2), M A
  have hT : 0 ≤ T := Finset.sum_nonneg (fun A _ => (hM A).1.le)
  have hFeval (N : ℕ) (z : ℂ) : (F N).eval z =
      referenceLatticeSourceMomentNumerator (fun A => (p N A).eval z) :=
    referenceLatticeSourceMomentNumerator_map _ (Polynomial.aeval z)
  have hF N z (hz : ‖z‖ = s) :
      ‖(F N).eval z‖ ≤ (∑ l ∈ (Finset.range (2 + 1)).erase 0,
        ‖(((-1 : ℂ) ^ (l - 1)) / (l : ℂ))‖ * (l : ℝ) ^ 2) * T ^ 2 := by
    rw [hFeval]
    refine referenceLatticeSourceMomentNumerator_norm_le _ hT fun A => ?_
    exact ((hM A).2 N z hz).trans (Finset.single_le_sum
      (fun A _ => (hM A).1.le) (Finset.mem_univ A))
  let b r := referenceDensityAlternatingChain
    (fun ω => -((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeExplicitBubble B ω k))
    ((referenceLatticeVolume B : ℂ) * v k) r ω ω
  have hb r : Tendsto (fun N => referenceLatticeCarrierPolarizedCoefficient (D N) v J r)
      atTop (𝓝 (b r)) := by
    have hev : v (-k) = v k := by
      dsimp only [v]
      rw [referenceLatticeWardPeriodicMomentum_neg, hP.even]
    simpa only [b, J, D, add_neg_cancel, ite_true] using
      referenceLatticeTorusPolarizedCoefficient_twoSource_tendsto_chain χ B hB C hC
        (hbubble S hS _ (Real.sqrt_pos.mpr (by linarith)) hB)
        v (hP.summable (hδ.trans_le hw) B hB) r ω ω k (-k) hk hev
  have hQcoeff (N : ℕ) : (F N : ℂ⟦X⟧) * (Q N : ℂ⟦X⟧)⁻¹ =
      PowerSeries.mk (fun r => referenceLatticeCarrierPolarizedCoefficient (D N) v J r) := by
    let A := PowerSeries.mk (fun r => referenceLatticeCarrierPolarizedCoefficient (D N) v J r)
    have hFQ : (F N : ℂ⟦X⟧) = A * (Q N : ℂ⟦X⟧) := by
      rw [mul_comm]
      ext r
      rw [PowerSeries.coeff_mul]
      simpa only [A, coeff_mk, Polynomial.coeff_coe, Q] using
        referenceLatticeCarrierHigherNumerator_coeff (D N) v (by decide : 0 < 2) J r
    have hQ0' : constantCoeff (Q N : ℂ⟦X⟧) ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ0]
      exact one_ne_zero
    rw [hFQ, mul_assoc, PowerSeries.mul_inv_cancel _ hQ0', mul_one]
  have h := referenceLatticePolynomialQuotient_tendsto_of_coeff F Q b hs hsR (pow_pos hd 2)
    hQ0 hF hVacPoly (fun n => by simp only [hQcoeff, coeff_mk]; exact hb n)
    g (hg.trans_le (min_le_left _ _))
  have hsmall : ‖((1 : ℂ) / ((4 * Real.pi : ℝ) : ℂ)) * (v k * g)‖ < 1 := by
    rw [one_div, norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    calc
      _ ≤ (4 * Real.pi)⁻¹ * ‖g‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hP.norm_le_one _)) (by positivity)
      _ < 1 := by rw [← div_eq_inv_mul, div_lt_one (by positivity)]; exact hg.trans_le (min_le_right _ _)
  rw [sameDensityChain_tsum B hB k hk _ _ _ ω hsmall] at h
  refine h.congr' ?_
  filter_upwards [hVac] with N hN
  have heval (A : Finset (Fin 2)) : (p N A).eval g = W N A :=
    referenceLatticeCarrierInsertionPolynomial_eval _ _ _ _
  have hwc : (p N ∅).eval g ≠ 0 := by
    apply norm_pos_iff.mp
    apply hd.trans_le
    have hzη : ‖g‖ ≤ η := ((hg.trans_le (min_le_left _ _)).trans hsR).le.trans hRη
    simpa only [p, referenceLatticeCarrierInsertionPolynomial_eval,
      referenceLatticeCarrierHigherSourceProduct, Finset.prod_empty, Subalgebra.coe_one,
      referenceLatticeCarrierWardInsertion_one, referenceLatticeTorusPartition, D, v, B] using hN g hzη
  rw [hFeval, show (Q N).eval g = ((p N ∅).eval g) ^ 2 by simp [Q],
    referenceLatticeSourceMomentNumerator_div _ hwc]
  simp only [heval]

/-! ### Statement

The radius is chosen before the shape, area, nonzero transfer and chirality.
The first limit holds at fixed actual adapted periods and uses the unit-carrier
source and interaction normalization. It is a single Fourier transfer of the
equal-chirality channel, with the free term shown explicitly. Reconstruction
of the separated position readout needs additional estimates on the transfers.
-/

end TiltedIsing.Impl.RG
