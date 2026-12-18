-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardFourierPair
public import TiltedIsing.Impl.RG.ReferenceLatticeWardMixedUV
import TiltedIsing.Impl.RG.ReferenceLatticeWardDensityTransport

/-! # Fixed-period transfer for the two opposite C.3 Ward labels -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem wardMixedTransfer_eq_volume_mul
    (P : GMT20WardTorusParameters) (hZ : P.wavefunction.val = 1) (hΔ : P.discriminant.val = 1)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (k : ℤ × ℤ) (ω : Bool) :
    let D := referenceLatticeDatum χ B hB N
    let v k := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B k)
    referenceLatticeWardCutoffTransfer P χ B hB N (-k) ω =
      (referenceLatticeVolume B : ℂ) *
        packet7C3WardTransferCoefficient D (P.bareQuartic : ℂ) v (!ω) ω k := by
  intro D v
  rw [referenceLatticeWardCutoffTransfer, packet7C3WardTransferCoefficient,
    referenceLatticeTerminalCoefficient_two]
  simp only [referenceLatticeCarrierHigherSourceProduct, referenceLatticeWardTransferSources, neg_neg,
    Finset.prod_empty, Finset.prod_singleton, Subalgebra.coe_one, Fin.prod_univ_two,
    Subalgebra.coe_mul, Fin.isValue, ite_true,
    ite_eq_right (show (1 : Fin 2) ≠ 0 from by decide)]
  have hW := funext (referenceLatticeGMT20WardInsertion_eq_unit_normalization P hZ hΔ χ B hB N)
  rw [hW]
  rfl

/-- At fixed period the actual opposite-label transfer tends to the
mixed Gaussian Ward multiplier at every nonzero periodic momentum.
The coupling radius precedes the shape, area and both label choices.
The area appears once because the carrier coefficient is unscaled. -/
theorem packet7C3WardMixedTransfer_tendsto
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (hZ : P.wavefunction.val = 1) (hΔ : P.discriminant.val = 1)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ (u : ℝ), ‖(u : ℂ)‖ < ε →
      ∀ S ∈ K, ∀ V ≥ (1 : ℝ), let B := Real.sqrt V • S
        ∀ (hB : B.det ≠ 0) (k : ℤ × ℤ), k ≠ 0 → ∀ ω : Bool,
          let v k := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B k)
          Tendsto (fun N => packet7C3WardTransferCoefficient
            (referenceLatticeDatum χ B hB N) (u : ℂ) v (!ω) ω k) atTop
            (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ *
              gmt20WardSymbol (((4 * Real.pi : ℝ) : ℂ)⁻¹) (u : ℂ)
                (w • referenceLatticePeriodicMomentum B k))) := by
  obtain ⟨ε, C, hε, hC, H⟩ :=
    referenceLatticeWardFixedVolume_inputs_of_routeX_of_gaussianWidth P hP hδ hw χ K hK hvol
  refine ⟨min ε (4 * Real.pi), lt_min hε (by positivity), ?_⟩
  intro u hu S hS V hV B hB k hk ω v
  let Q : GMT20WardTorusParameters := { P with bareQuartic := u }
  have hQ : ReferenceLatticeWardHasGaussianWidth Q w := hP
  have hZQ : Q.wavefunction.val = 1 := hZ
  have hΔQ : Q.discriminant.val = 1 := hΔ
  have huQ : ‖(Q.bareQuartic : ℂ)‖ < 4 * Real.pi * Q.discriminant.val := by
    rw [hΔQ, mul_one]
    exact hu.trans_le (min_le_right _ _)
  have hsmall := referenceLatticeWardSymbol_coupling_norm_lt_one Q huQ
  obtain ⟨A,b,z,hA,hz,hInv,hInvLim,hBound,hCoeff,hLim,hZero⟩ :=
    H u (hu.trans_le (min_le_left _ _)) S hS V hV hB
  have hl := hLim (-k) ω
  simp_rw [hCoeff (-k) (neg_ne_zero.mpr hk) ω] at hl
  have hs := referenceLatticeWardExplicitChain_hasSum_symbol_of_gaussianWidth
    Q hQ B hB (-k) (neg_ne_zero.mpr hk) ω hsmall
  rw [hs.tsum_eq] at hl
  have hsym (d a : ℂ) (p : ℝ × ℝ) : gmt20WardSymbol d a (-p) = gmt20WardSymbol d a p := by
    simp only [gmt20WardSymbol, Prod.fst_neg, Prod.snd_neg, neg_sq]
  have hd : referenceLatticeWardBubbleScale Q = 1 := by
    simp [referenceLatticeWardBubbleScale, hZQ, hΔQ]
  have ha : ((Q.bareQuartic * Q.wavefunction.val ^ 2 : ℝ) : ℂ) = (u : ℂ) := by
    simp [Q, hZ]
  rw [hd, one_div, ha, referenceLatticeWardPeriodicMomentum_neg, smul_neg, hsym] at hl
  have harea : (referenceLatticeVolume B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  refine (hl.const_mul (referenceLatticeVolume B : ℂ)⁻¹).congr fun N => ?_
  rw [wardMixedTransfer_eq_volume_mul Q hZQ hΔQ, ← mul_assoc, inv_mul_cancel₀ harea, one_mul]
  rfl

end TiltedIsing.Impl.Reference
