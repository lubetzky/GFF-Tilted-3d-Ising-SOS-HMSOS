-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusPeriodGeometry
import TiltedIsing.Impl.RG.InfraredTorusRemainderGram
import Mathlib.Tactic

/-! # Small spectral mass of the change of native vacuum cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- On the original shifted Berezin spectrum the two-cutoff difference
has normalized Fourier mass of order the outer chart scale. The
common ultraviolet multiplier cancels before taking absolute values.
The bound charges two cutoffs and the two shifted flavour grids. -/
theorem physicalVacuumFirstChange_nativeFast_spectralMass_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (H a I E : ℝ) (hH : 0 < H) (ha : 0 < a) (hI : 0 < I) (hE : 0 ≤ E)
    (hshape : rgTorusShapeNorm T ≤ H)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2*I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1+4*I) * O.shell.dStar.val ≤ 1/16)
    (hsize : a ≤ (T.scale : ℝ) * (Real.sqrt 2 * I * O.shell.dStar.val)) :
    let s := O.shell.dStar.val
    let Γ := torusFirstStepModePeriodLattice T
    let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O
    let point := torusFirstStepActualModeMomentum G.twist
    (Fintype.card (HexCoord ⧸ Γ) : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, ‖m 1 (point χ) - m 0 (point χ)‖) ≤
        (128 * I^2 * (4 / (H⁻¹)^2) * (2*H/Real.pi + a⁻¹)^2) * s := by
  classical
  intro s Γ m point
  let P := sourceFastSetup S.family S.member
  let g := physicalTorusUVLocalCorrection P O
  let v : ℝ := (Fintype.card (HexCoord ⧸ Γ) : ℝ)⁻¹
  let R := Real.sqrt 2 * I * s
  let N : ℝ := T.scale
  let K := (4 / (H⁻¹)^2) * (2*H/Real.pi+a⁻¹)^2
  have hs : 0 < s := O.shell.dStar.property
  have hN : 0 < N := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.property
  have hparam : physicalChartParameterNorm P.y ≤ s := by
    change physicalChartParameterNorm S.member.val ≤ O.shell.dStar.val
    rw [hO.1]
    exact S.member.property.trans (mul_le_of_le_one_left S.family.s₀.property.le
      (S.family.bStar_small.trans (dressedSourceFastScale_spec S.family.source).2.2.2.2))
  have hctrl (j w : Fin 2) :=
    physicalTorusUVLocalCorrection_control_of_chartBounds P O hO.1.symm hparam I E hI hE
      hmap hderiv hcapD hcapJ j w
  have hz (j w : Fin 2) (q : ℝ × ℝ) (hq : 2 * R < momentumNorm q) : g j w q = 0 := by
    by_contra hn
    have hq' : momentumNorm (O.A q) ≤ 2*s := ((hctrl j w).2.1 hn).2
    apply hq.not_ge
    calc
      _ ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm q
      _ ≤ Real.sqrt 2 * (I * (2*s)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [← O.A.symm_apply_apply q]
        exact (O.A.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul hmap ((momentumProductNorm_le _).trans hq') (norm_nonneg _) hI.le)
      _ = 2 * R := by dsimp only [R]; ring
  have hmass (j w : Fin 2) : v * (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ,
      ‖g j w (physicalTorusChartDifference (point χ) (O.shell.p w))‖) ≤ K * R^2 * (16/s) := by
    let τ := G.flavorTwist O w
    have hq (χ : AddChar (HexCoord ⧸ Γ) ℂ) :
        infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ) =
          physicalTorusChartDifference (point χ⁻¹) (O.shell.p w) := by
      have h := physicalTorusUVGridMomentum_eq_chartDifference G O (G.grid.symm (w,χ))
      simp only [Equiv.apply_symm_apply] at h
      change finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (w,χ) = _
      exact h
    have hh := infraredTorus_basis_symbol_mass Γ (physicalTorusPeriodBasis T) H H⁻¹ N R a (16/s)
      hH.le (inv_pos.mpr hH) hN (by positivity) ha (by positivity) hsize
      (physicalTorusPeriodBounds T H hH hshape).1
      (physicalTorusPeriodBounds T H hH hshape).2
      τ (finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p
        (torusFirstStepOrientationCharacter G.twist)⁻¹
        (fun x => by simp [torusFirstStepOrientationCharacter_norm]) w)
      (g j w) (hctrl j w).2.2.1 (hz j w)
    simp_rw [hq] at hh
    let f (χ : AddChar (HexCoord ⧸ Γ) ℂ) :=
      ‖g j w (physicalTorusChartDifference (point χ) (O.shell.p w))‖
    change v * (∑ χ, f ((Equiv.inv _) χ)) ≤ _ at hh
    rw [Equiv.sum_comp] at hh
    exact hh
  have hm (χ : AddChar (HexCoord ⧸ Γ) ℂ) :
      ‖m 1 (point χ) - m 0 (point χ)‖ ≤
      (∑ w : Fin 2, ‖g 1 w (physicalTorusChartDifference (point χ) (O.shell.p w))‖) +
      (∑ w : Fin 2, ‖g 0 w (physicalTorusChartDifference (point χ) (O.shell.p w))‖) := by
    dsimp only [m]
    rw [physicalTorusUVNativeFast_eq_add_localCorrections S.family S.member O hO 1,
        physicalTorusUVNativeFast_eq_add_localCorrections S.family S.member O hO 0,
        add_sub_add_left_eq_sub]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  change v * (∑ χ, ‖m 1 (point χ) - m 0 (point χ)‖) ≤ _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hm χ) (by positivity)).trans ?_
  simp only [Finset.sum_add_distrib, Fin.sum_univ_two, mul_add]
  have h := add_le_add (add_le_add (hmass 1 0) (hmass 1 1))
    (add_le_add (hmass 0 0) (hmass 0 1))
  refine h.trans_eq ?_
  have hs' : R^2 = 2 * I^2 * s^2 := by
    dsimp only [R]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← show 128 * I^2 * K * s =
      128 * I^2 * (4/(H⁻¹)^2) * (2*H/Real.pi+a⁻¹)^2 * s by
    dsimp only [K]
    ring]
  rw [hs']
  have hunit : s^2 * (16/s) = 16*s := by
    field_simp
  rw [show K * (2*I^2*s^2) * (16/s) = K * (2*I^2) * (s^2 * (16/s)) by ring, hunit]
  ring

end TiltedIsing.Impl.RG.Packet3

