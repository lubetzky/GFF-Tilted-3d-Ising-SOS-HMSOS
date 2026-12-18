-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import all TiltedIsing.Impl.Sector.FreeCentralSectorSignedGrid
import TiltedIsing.Impl.Sector.FreeCentralSectorFourTerms
import TiltedIsing.Impl.Sector.FreeCentralSectorWindingParity
import Mathlib.Tactic

/-! # Four-character reconstruction on the native torus shapes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped Classical

/-- The four characters reconstruct the weighted matching sum on a
general quotient lattice with injective neighbours (the proof of Theorem 5.39 [`thm:canonical-local-limit`]).
The coefficients use winding parity and absorb the orientation-zero
gauge phase before the signed sums are combined. -/
theorem rgFourCharacterReconstruction_of_windingParity
    (hparity : HoneycombTorusParitySignInput) {T : RGTorusShape} (w : LiquidHoneycombWeights)
    (hinj : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    RgFourCharacterReconstruction T w := by
  let parity (M : RGTorusPerfectEdgeMatching T) := hmsosWindingParity (freeSectorMatchingWinding M)
  let sign (h : TorusParityClass) : ℂ :=
    if hh : ∃ M, parity M = h then rgBerezinMatchingSign hh.choose else 1
  have hsign (M : RGTorusPerfectEdgeMatching T) : sign (parity M) = rgBerezinMatchingSign M := by
    have hh : ∃ A, parity A = parity M := ⟨M, rfl⟩
    rw [show sign (parity M) = rgBerezinMatchingSign hh.choose by simp only [sign, dite_eq_left hh]]
    have he := hh.choose_spec
    exact freeSectorMatchingSign_eq_of_windingParity hparity hinj hh.choose M
      ((torusIntegerParity_eq_iff _ _).mp (congrArg Prod.fst he))
      ((torusIntegerParity_eq_iff _ _).mp (congrArg Prod.snd he))
  have hsignNorm (h : TorusParityClass) : ‖sign h‖ = 1 := by
    by_cases hh : ∃ M, parity M = h
    · rw [show sign h = rgBerezinMatchingSign hh.choose by simp only [sign, dite_eq_left hh]]
      rcases hmsosMatchingSign_cases hh.choose with hs | hs <;> simp [hs]
    · simp only [sign, dite_eq_right hh, norm_one]
  let a (τ : TorusParityClass) : ℂ :=
    (∑ h : TorusParityClass, sign h * (torusParityCharacter τ h : ℂ)) / 4
  have ha (τ : TorusParityClass) : ‖a τ‖ ≤ 1 := by
    rw [show a τ = _ from rfl, norm_div]
    have hterm (h : TorusParityClass) : ‖sign h * (torusParityCharacter τ h : ℂ)‖ = 1 := by
      rw [norm_mul, hsignNorm, hmsosNorm_parityCharacter, mul_one]
    apply (div_le_iff₀ (by norm_num : 0 < ‖(4 : ℂ)‖)).mpr
    refine (norm_sum_le _ _).trans ?_
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    norm_num [TorusParityClass]
  let z (τ : TorusParityClass) := freeSectorReciprocalCellCenter T (freeSectorParityTwist τ) 1
  have hz (τ : TorusParityClass) : freeSectorPeriodCharacter T (z τ) = freeSectorParityTwist τ :=
    mem_freeSectorCharacterGrid.mp (freeSectorReciprocalCellCenter_mem T _ 1)
  let g (τ : TorusParityClass) : Circle := freeSectorLatticeCharacter (z τ) (honeycombOffset 0)
  let y (τ : TorusParityClass) (d : Fin 3) : ℂ :=
    (freeSectorLatticeCharacter (z τ) (honeycombOffset d) * (g τ)⁻¹ : Circle)
  let V := Fintype.card (RGTorusBlackVertex T)
  let phase (τ : TorusParityClass) : ℂ := ((g τ ^ V : Circle) : ℂ)
  let a' (τ : TorusParityClass) := a τ * phase τ
  have hy (τ : TorusParityClass) : IsUnitTwist (y τ) :=
    ⟨by simp [y, g], Circle.norm_coe _, Circle.norm_coe _⟩
  have ha' (τ : TorusParityClass) : ‖a' τ‖ ≤ 1 := by
    simpa only [a', norm_mul, phase, Circle.norm_coe, mul_one] using ha τ
  have hphase_ne (τ : TorusParityClass) : phase τ ≠ 0 := Circle.coe_ne_zero _
  have hphase (τ : TorusParityClass) (M : RGTorusPerfectEdgeMatching T) :
      rgBerezinMatchingEdgeWeight w (y τ) M =
        (_root_.TiltedIsing.Impl.Transfer.liquidEdgeWeightProduct w M : ℂ) *
          ((torusParityCharacter τ (parity M) : ℂ) * (phase τ)⁻¹) := by
    simp only [rgBerezinMatchingEdgeWeight, rgBerezinEdgeCoefficient, Finset.prod_mul_distrib]
    congr 1
    · simp only [_root_.TiltedIsing.Impl.Transfer.liquidEdgeWeightProduct, Complex.ofReal_prod,
        rgBerezinLiquidEdgeWeight]
      apply Finset.prod_congr rfl
      intro e _
      split_ifs <;> rfl
    · have hcard : M.1.card = V := by
        rw [← Fintype.card_coe, ← Fintype.card_congr (freeSectorEdgeEquiv M)]
      simp only [y, Circle.coe_mul, Circle.coe_inv, Finset.prod_mul_distrib,
        Finset.prod_const, hcard, phase, Circle.coe_pow, inv_pow]
      congr 1
      let ψ := Circle.coeHom.comp (freeSectorLatticeCharacter (z τ)).toMonoidHom
      change (∏ e ∈ M.1, ψ (Multiplicative.ofAdd (honeycombOffset e.2))) = _
      rw [← map_prod ψ, ← ofAdd_sum, ← freeSectorDisplacement_eq_sum]
      change (freeSectorLatticeCharacter (z τ)
        (freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M)) : ℂ) = _
      rw [latticeCharacter_displacement, hz]
      exact hmsosParityTwist_eval τ _
  have hinvert (h : TorusParityClass) :
      ∑ τ, a τ * (torusParityCharacter τ h : ℂ) = sign h := by
    have hchar (k : TorusParityClass) :
        ∑ τ : TorusParityClass, (torusParityCharacter τ k : ℂ) *
          (torusParityCharacter τ h : ℂ) = if k = h then 4 else 0 := by
      exact_mod_cast hmsosSum_parityCharacter k h
    calc
      _ = (∑ τ : TorusParityClass, ∑ k : TorusParityClass,
          sign k * ((torusParityCharacter τ k : ℂ) * (torusParityCharacter τ h : ℂ))) / 4 := by
        simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, mul_assoc]
      _ = (∑ k : TorusParityClass, sign k *
          ∑ τ : TorusParityClass, (torusParityCharacter τ k : ℂ) * (torusParityCharacter τ h : ℂ)) / 4 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = sign h := by
        simp only [hchar, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
  let e : Fin 4 ≃ TorusParityClass := (finProdFinEquiv (m := 2) (n := 2)).symm
  refine ⟨y ∘ e, a' ∘ e, fun j => hy (e j), fun j => ha' (e j), ?_⟩
  intro U
  let term (τ : TorusParityClass) : ℂ := a' τ *
    ∑ M, rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w (y τ) M * (U M : ℂ)
  change _ = ∑ j, term (e j)
  rw [e.sum_comp term]
  dsimp only [term]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hcancel : sign (parity M) * rgBerezinMatchingSign M = 1 := by
    rw [hsign]
    rcases hmsosMatchingSign_cases M with hs | hs <;> simp [hs]
  have hterm (τ : TorusParityClass) :
      a' τ * (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w (y τ) M *
        (U M : ℂ)) = (a τ * (torusParityCharacter τ (parity M) : ℂ)) *
        (rgBerezinMatchingSign M * ((_root_.TiltedIsing.Impl.Transfer.liquidEdgeWeightProduct w M : ℂ) * (U M : ℂ))) := by
    rw [hphase]
    dsimp only [a']
    field_simp [hphase_ne τ]
  simp only [hterm, ← Finset.sum_mul, hinvert, ← mul_assoc, hcancel, one_mul]

end TiltedIsing.Impl.Transfer
