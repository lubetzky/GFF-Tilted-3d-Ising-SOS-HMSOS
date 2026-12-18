-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingSiteMass
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.Tactic

/-! # Joint spatial mass of balanced UV output words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- In a black–white pair, the conversion to shell field units cancels
the quotient cardinalities and the two absolute outgoing colour factors. -/
theorem physicalT3_outerOutgoing_colourPair_norm (T : RGTorusShape)
    (y : Fin 3 → ℂ) {rB rW : ℝ} (hB : rB ≠ 0) (hW : rW ≠ 0) :
    (‖physicalT3OuterOutgoingSiteUnit T y rB rW true‖ * |rB|) *
      (‖physicalT3OuterOutgoingSiteUnit T y rB rW false‖ * |rW|) = 1 := by
  let V := Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T)
  let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : (V : ℝ) = (N : ℝ) :=
    congrArg (fun k : ℕ => (k : ℝ)) (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hf : ‖f‖ ≠ 0 := by
    change ‖(Real.sqrt (V : ℝ) : ℂ)‖ ≠ 0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  have hGauge : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    exact_mod_cast Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  change (‖f * ((N : ℂ)⁻¹ * (rB : ℂ)⁻¹)‖ * |rB|) *
    (‖-((V : ℂ) * (f⁻¹ * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))‖ * |rW|) = _
  simp only [norm_mul, norm_inv, norm_neg, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, hGauge, one_mul, hV]
  field_simp [hn, hf, abs_ne_zero.mpr hB, abs_ne_zero.mpr hW]

/-- At a fixed balanced UV word, keep one outgoing site and one period
image for each labelled occurrence. The joint absolute spatial mass of
these lines, including their conversion to shell field units, is the
planar weighted line norm to the power of the number of emitted slots.
The equality holds with coincident inputs and with arbitrary representatives
of the quotient output sites. It includes the empty outgoing word. -/
theorem physicalT3_outerOutgoingWord_mass_of_weightedSummable
    (cut : TorusFirstStepCutoff) (a : ℝ)
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0 x‖)) :
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (r : ℝ), r ≠ 0 →
      ∀ (d : ℕ) (x : Fin d → HexCoord) (colour : Fin d → Fin 2)
        (_hbal : (Finset.univ.filter (fun i => colour i = 0)).card =
          (Finset.univ.filter (fun i => colour i ≠ 0)).card)
        (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
        (_ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice T.basis) = q),
      let Γ := torusFirstStepModePeriodLattice T
      let Q := HexCoord ⧸ rgPeriodLattice T.basis
      let R := torusFirstStepModeCoordinates
      let rB := r / Real.sqrt cut.cutoff.d.val
      let rW := r * Real.sqrt cut.cutoff.d.val
      let unit (c : Fin 2) := physicalT3OuterOutgoingSiteUnit T y rB rW (decide (c = 0))
      let row (i : Fin d) (p : Q × Γ) :=
        ‖unit (colour i)‖ * (firstIntegrationSpatialWeight a
          (R (if colour i = 0 then o p.1 - x i else x i - o p.1) + p.2.val) *
          ‖physicalTorusOuterOutgoingImage cut y r (colour i) (x i) (o p.1, colour i = 0) p.2‖)
      let mass (p : Fin d → Q × Γ) := ∏ i, row i (p i)
      let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
      Summable mass ∧ (∑' p, mass p) = firstStepPlanarWeightedNorm a f ^ d := by
  have hmass := physicalT3_outerOutgoingSiteImage_mass_of_weightedSummable cut a hf
  intro T y r hr d x colour hbal o ho Γ Q R rB rW unit row mass f
  let M := firstStepPlanarWeightedNorm a f
  let factor (c : Fin 2) := ‖unit c‖ * (if c = 0 then |rB| else |rW|)
  have hRow (i : Fin d) : Summable (row i) ∧ (∑' p, row i p) = factor (colour i) * M := by
    obtain ⟨hs, he⟩ := hmass T y r (colour i) (x i) o ho
    refine ⟨hs.mul_left _, ?_⟩
    change (∑' p, ‖unit (colour i)‖ * _) = _
    rw [tsum_mul_left, he]
    exact (mul_assoc _ _ _).symm
  have hnon (i : Fin d) (p : Q × Γ) : 0 ≤ row i p :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  obtain ⟨hs, he⟩ := Interface.interfaceGas_tsum_finPi_prod d (fun _ => Q × Γ) row
    (fun i => (hRow i).1.congr fun p => (Real.norm_of_nonneg (hnon i p)).symm)
  refine ⟨hs.congr (fun p => Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => hnon i (p i)))), ?_⟩
  have hpair : factor 0 * factor 1 = 1 := by
    have hd := Real.sqrt_pos.mpr cut.cutoff.d.property
    change (‖physicalT3OuterOutgoingSiteUnit T y rB rW true‖ * |rB|) *
      (‖physicalT3OuterOutgoingSiteUnit T y rB rW false‖ * |rW|) = 1
    exact physicalT3_outerOutgoing_colourPair_norm T y (div_ne_zero hr hd.ne') (mul_ne_zero hr hd.ne')
  have hfactor (i : Fin d) : factor (colour i) = if colour i = 0 then factor 0 else factor 1 := by
    have h (c : Fin 2) : factor c = if c = 0 then factor 0 else factor 1 := by fin_cases c <;> simp
    exact h (colour i)
  have hprod : (∏ i : Fin d, factor (colour i)) = 1 := by
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hbal, ← mul_pow, hpair, one_pow]
  change (∑' p : Fin d → Q × Γ, ∏ i, row i (p i)) = M ^ d
  have hm (i : Fin d) := (hRow i).2
  simp only [he, hm, Finset.prod_mul_distrib, hprod, one_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end TiltedIsing.Impl.RG.Packet3
