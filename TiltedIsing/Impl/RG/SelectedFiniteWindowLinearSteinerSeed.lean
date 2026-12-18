-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerWords
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySteinerSeedEnvelope
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftPrice
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
import all TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # Linear activity price for the lifted ordinary input -/

public section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

private theorem seed_free (w : Window) (B : ℝ) : seed w 0 B = 0 := by
  classical
  unfold seed
  apply Finset.sum_eq_zero
  intro S _
  have h₀ : seedCoeff w B 0 S = 0 := by
    by_cases h : 0 < S.card
    · have hLift (β : Fin S.card → Bool × Bool) :
          (lift w 0 Fin.elim0 β (.inl ⟨0,h⟩)).plane = 0 :=
        finiteWindow_ordinaryLift_eq_zero_of_degree_gt w 0 (by simpa using h) _ _
      simp only [seedCoeff, dite_eq_left h, hLift, VectorMeasure.integral_zero_vectorMeasure,
        integral_zero, Finset.sum_const_zero]
    · simp only [seedCoeff, dite_eq_right h]
  rw [tsum_eq_single 0, Complex.ofReal_zero, pow_zero, one_mul, h₀, zero_smul]
  intro r hr
  simp [zero_pow hr]

/-- At zero coupling the finite-window seed selects exactly zero incoming ratio. -/
theorem finiteWindow_zAt_zero_at_zero_coupling (w : Window) : zAt w 0 0 = 0 := by
  have h : ordinary w 0 0 = fun _ => 0 := funext (seed_free w)
  rw [zAt, localAt, h]
  exact scalarRatio_zero_potential _ _

/-- The actual auxiliary seed has a common price linear in the bare coupling.
This includes both signed counterterms used to prepare the ordinary input. -/
theorem selectedFiniteWindowCalibratedOrdinarySteinerMass_le_linear
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ κ C d : ℝ, 0 < κ ∧ 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∃ E : AuxiliaryCompensatedWord → ℝ≥0∞,
        (∑' q, E q) ≤ ENNReal.ofReal (C*|g|) ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨D,L,hL,N⟩
          let z := zAt w g 0
          ‖z‖ ≤ 1/2 ∧
          ∀ (T : ℝ) [Fact (0 < T)], ∀ q,
            ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) *
              (∫⁻ y, referenceUV_torusSteinerWeight T κ y
                ∂(auxiliaryCompensatedMeasure w g T z q).variation) ≤ E q := by
  classical
  rcases isEmpty_or_nonempty (W.weights × DressedSourceParameter s.val b) with hI | hI
  · exact ⟨1,1,1,one_pos,one_pos,one_pos,fun i => (hI.false i).elim⟩
  let i₀ := hI.some
  have hs2 : 0 < s.val^2 := pow_pos s.property 2
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨κb,δ,Cb,hκb,hδ,hCb,hBare⟩ := finiteWindow_auxiliaryPositiveWord_steinerEnvelope_on_compact
    K hK hpos A (zero_lt_one.trans_le hA)
  obtain ⟨γ,hγ,hRatio⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  obtain ⟨d₀,C₀,hd₀,hC₀,hNative⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨Ck₀,κk,hCk₀,hκk,hComp⟩ := nativeCenteredC3KineticCoefficient_weightedMass
    (packet7C3Parameters (packet7C3SelectedChart P i₀))
  let κ := min κb κk
  let Ck := 2*Ck₀
  have hCk : 0 < Ck := by unfold Ck; positivity
  let Z := C₀+1
  have hZ : 0 < Z := by unfold Z; positivity
  let C := Cb/s.val^2 + 4*A^2*Ck*Z
  have hC : 0 < C := by
    unfold C
    exact add_pos_of_pos_of_nonneg (div_pos hCb hs2) (by positivity)
  let d := min (min δ γ * s.val^2) (min d₀ (1/(2*Z)))
  have hd : 0 < d := lt_min (mul_pos (lt_min hδ hγ) hs2) (lt_min hd₀ (by positivity))
  refine ⟨κ,C,d,lt_min hκb hκk,hC,hd,?_⟩
  intro i g hg D
  let c := packet7InitialRadius D
  have hW : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let y := ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖
  have hy : y ≤ |g| / s.val^2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_selected_div_discriminant_le P i (g : ℂ)
  have hymin : y < min δ γ := hy.trans_lt ((div_lt_iff₀ hs2).mpr (hg.trans_le (min_le_left _ _)))
  have hgd₀ : ‖(g : ℂ)‖ < d₀ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hNativeBound : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ C₀*|g| := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (hNative i (g : ℂ) hgd₀).1
  have hRatioBound : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      ‖zAt ⟨D,L,hL,N⟩ g 0‖ ≤ Z*|g| := by
    rcases eq_or_ne g 0 with rfl | hg0
    · exact Filter.Eventually.of_forall fun L hL => Filter.Eventually.of_forall fun N => by
        simp [finiteWindow_zAt_zero_at_zero_coupling]
    · filter_upwards [hRatio D hW g (hymin.trans_le (min_le_right _ _)) |g| (abs_pos.mpr hg0)] with L hL
      intro hLp
      exact (hL hLp).mono fun N hN => calc
        _ ≤ ‖zAt ⟨D,L,hLp,N⟩ g 0 - nativeStepRatio D (g : ℂ) 0‖ +
              ‖nativeStepRatio D (g : ℂ) 0‖ := norm_le_norm_sub_add _ _
        _ ≤ |g| + C₀*|g| := add_le_add hN.le hNativeBound
        _ = Z*|g| := by unfold Z; ring
  obtain ⟨E₀,hTotal,hPrice⟩ := hBare D hW g (hymin.trans_le (min_le_left _ _))
  let E : AuxiliaryCompensatedWord → ℝ≥0∞
    | .inl q => E₀ q.1 q.2.1
    | .inr _ => ENNReal.ofReal (2*A^2*Ck*Z*|g|)
  refine ⟨E,?_,?_⟩
  · rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    have hPos : (∑' q, E (.inl q)) ≤ ENNReal.ofReal (Cb*y) := by
      refine le_trans ?_ hTotal
      rw [ENNReal.tsum_sigma']
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [ENNReal.tsum_prod']
      simp only [E,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      norm_num only [Nat.reduceMul,Nat.cast_ofNat]
      rw [pow_mul,show (4 : ℝ≥0∞)^2 = 16 by norm_num,ENNReal.tsum_mul_left]
    have hKin : (∑' q, E (.inr q)) = ENNReal.ofReal (4*A^2*Ck*Z*|g|) := by
      simp only [E,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_units_int,two_nsmul]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [hKin]
    refine (add_le_add hPos le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by unfold y; positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold C
    calc
      _ ≤ Cb*(|g|/s.val^2) + 4*A^2*Ck*Z*|g| :=
        add_le_add (mul_le_mul_of_nonneg_left hy hCb.le) le_rfl
      _ = _ := by ring
  · filter_upwards [hPrice,hRatioBound] with L hPriceL hRatioL
    intro hL
    filter_upwards [hPriceL hL,hRatioL hL] with N hPriceN hRatioN
    intro w z
    have hz : ‖z‖ ≤ 1/2 := hRatioN.trans (by
      have hg' := hg.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc
        _ ≤ Z*(1/(2*Z)) := mul_le_mul_of_nonneg_left hg' hZ.le
        _ = _ := by field_simp)
    have hzInv : ‖(1+z)⁻¹‖ ≤ 2 := (norm_inv_one_add_le z hz).trans (by linarith)
    refine ⟨hz,?_⟩
    intro T hT q
    let U := auxiliaryCompensatedMeasure w g T z
    cases q with
    | inl q =>
      let : Nonempty (Slots (auxiliaryCompensatedDegree (.inl q)) 0) :=
        ⟨.inl ⟨0,by change 0 < 2*(q.1+1); omega⟩⟩
      exact (mul_le_mul' le_rfl (lintegral_mono
        (referenceTorus_torusSteinerWeight_mono T (min_le_left κb κk)))).trans
        (hPriceN T z hzInv q)
    | inr v =>
      change ENNReal.ofReal (A^2) *
        (∫⁻ y : Pos 2 0, referenceUV_torusSteinerWeight T κ y ∂(U (.inr v)).variation) ≤ _
      let : Nonempty (Slots 2 0) := ⟨.inl 0⟩
      let Q := packet7C3Parameters D
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let V := nativeCenteredC3KineticCoefficient Q (c/2) T 0 z a v
      have h := hComp Q rfl (c/2) T (packet7InitialRadius_half_pos D) Fact.out 0 z v
      simp only [pow_zero, div_one] at h
      have hV : (∫⁻ y, referenceUV_torusSteinerWeight T κ y ∂V.variation) ≤
          ENNReal.ofReal (Ck * ‖z‖) := by
        have hPoint (x : Pos 2 0) : referenceUV_torusSteinerWeight T κ x ≤ ENNReal.ofReal
            (referenceUV_steinerEdgeWeight κk ((2 : ℝ) • (x (.inl 0) - x (.inl 1))) 0) :=
          (referenceTorus_torusSteinerWeight_mono T (min_le_right κb κk) x).trans
            ((referencePlanar_torusSteinerWeight_le_planar T κk hκk.le x).trans
              (kineticPair_spatialWeight_le κk hκk.le x))
        exact (lintegral_mono hPoint).trans (h.trans_eq (congrArg ENNReal.ofReal (by unfold Ck; ring)))
      change ENNReal.ofReal (A^2) * (∫⁻ y, referenceUV_torusSteinerWeight T κ y
        ∂((-(1+z)⁻¹) • V).variation) ≤ _
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        ← enorm_eq_nnnorm, enorm_neg]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hV)).trans ?_
      rw [← ofReal_norm,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ A^2 * (2 * (Ck*(Z*|g|))) := mul_le_mul_of_nonneg_left
          (mul_le_mul hzInv (mul_le_mul_of_nonneg_left hRatioN hCk.le)
            (by positivity) (by positivity)) (sq_nonneg _)
        _ = 2*A^2*Ck*Z*|g| := by ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
