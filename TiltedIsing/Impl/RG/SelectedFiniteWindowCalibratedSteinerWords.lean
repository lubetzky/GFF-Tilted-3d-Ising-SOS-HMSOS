-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryWords
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySteinerSeedEnvelope
import all TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
import all TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # A common positive spatial price for the calibrated ordinary words -/

public section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

/-- The actual calibrated ordinary words pay one positive Steiner
exponent on the common cutoff-first tail, including the compensated
kinetic terms at the incoming ratio. -/
theorem selectedFiniteWindowCalibratedOrdinarySteinerMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ κ > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∃ M : AuxiliaryCompensatedWord → ℝ≥0∞,
        (∑' q, M q) < ⊤ ∧ ENNReal.ofReal B * (∑' q, M q) ≤ 2⁻¹ ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨D,L,hL,N⟩
          let z := zAt w g 0
          ∀ (T : ℝ) [Fact (0 < T)], ‖z‖ ≤ 1/2 ∧
            ∀ q, ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) *
              (∫⁻ y, referenceUV_torusSteinerWeight T κ y
                ∂(auxiliaryCompensatedMeasure w g T z q).variation) ≤ M q := by
  classical
  rcases isEmpty_or_nonempty (W.weights × DressedSourceParameter s.val b) with hI | hI
  · exact ⟨1,one_pos,1,one_pos,fun i => (hI.false i).elim⟩
  let i₀ := hI.some
  have hs2 : 0 < s.val^2 := pow_pos s.property 2
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨κb,δ,C,hκb,hδ,hC,hBare⟩ := finiteWindow_auxiliaryPositiveWord_steinerEnvelope_on_compact K hK hpos A
    (zero_lt_one.trans_le hA)
  obtain ⟨γ,hγ,hRatio⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  obtain ⟨d₀,C₀,hd₀,hC₀,hNative⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨Ck₀,κk,hCk₀,hκk,hComp⟩ := nativeCenteredC3KineticCoefficient_weightedMass
    (packet7C3Parameters (packet7C3SelectedChart P i₀))
  let κ := min κb κk
  have hκ : 0 < κ := lt_min hκb hκk
  let Ck := 2*Ck₀
  have hCk : 0 < Ck := by unfold Ck; positivity
  let η := min (1/8) (1/(16*B*A^2*Ck))
  have hη : 0 < η := lt_min (by norm_num) (by positivity [zero_lt_one.trans_le hA])
  let d := min (δ*s.val^2) (min (γ*s.val^2)
    (min d₀ (min (s.val^2/(4*B*C)) (η/(2*C₀)))))
  have hd : 0 < d := lt_min (mul_pos hδ hs2) (lt_min (mul_pos hγ hs2)
    (lt_min hd₀ (lt_min (div_pos hs2 (by positivity)) (div_pos hη (by positivity)))))
  refine ⟨κ,hκ,d,hd,?_⟩
  intro i g hg D
  let c := packet7InitialRadius D
  have hW : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let y := ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖
  have hy : y ≤ |g| / s.val^2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_selected_div_discriminant_le P i (g : ℂ)
  have hD0 : |g| < d₀ := (hg.trans_le (min_le_right _ _)).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hyδ : y < δ := hy.trans_lt ((div_lt_iff₀ hs2).mpr
    (hg.trans_le (min_le_left _ _)))
  have hyγ : y < γ := hy.trans_lt ((div_lt_iff₀ hs2).mpr
    (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hySmall : y ≤ 1/(4*B*C) := by
    have h := hg.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    exact hy.trans ((div_le_iff₀ hs2).2 (by
      convert h.le using 1 <;> ring))
  have hgSmall : |g| ≤ η/(2*C₀) :=
    (hg.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))).le
  have hNativeSmall : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ η/2 := by
    have hgC : ‖(g : ℂ)‖ < d₀ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hD0
    refine (hNative i (g : ℂ) hgC).1.trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ C₀ * (η/(2*C₀)) := mul_le_mul_of_nonneg_left hgSmall hC₀.le
      _ = _ := by field_simp
  obtain ⟨E₀,hTotal,hPrice⟩ := hBare D hW g hyδ
  let M : AuxiliaryCompensatedWord → ℝ≥0∞
    | .inl q => E₀ q.1 q.2.1
    | .inr _ => ENNReal.ofReal (2*A^2*Ck*η)
  have hM : (∑' q, M q) ≤ ENNReal.ofReal (C*y+4*A^2*Ck*η) := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
      ENNReal.ofReal_add (by unfold y; positivity) (by positivity)]
    apply add_le_add
    · refine le_trans ?_ hTotal
      rw [ENNReal.tsum_sigma']
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [ENNReal.tsum_prod']
      simp only [M,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      norm_num only [Nat.reduceMul,Nat.cast_ofNat]
      rw [pow_mul,show (4 : ℝ≥0∞)^2 = 16 by norm_num,ENNReal.tsum_mul_left]
    · simp only [M,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_units_int,two_nsmul]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have hSmall : ENNReal.ofReal B * (∑' q, M q) ≤ 2⁻¹ := by
    refine (mul_le_mul' le_rfl hM).trans ?_
    rw [← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_inv_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : B*(C*y) ≤ 1/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4*B*C)).mp hySmall
      linarith only [h]
    have h₂ : B*(4*A^2*Ck*η) ≤ 1/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 16*B*A^2*Ck)).mp
        (show η ≤ 1/(16*B*A^2*Ck) from min_le_right _ _)
      linarith only [h]
    linarith only [h₁,h₂]
  have hMfin : (∑' q, M q) < ⊤ := hM.trans_lt ENNReal.ofReal_lt_top
  refine ⟨M,hMfin,hSmall,?_⟩
  filter_upwards [hPrice,hRatio D hW g hyγ (η/2) (half_pos hη),eventually_ge_atTop (1 : ℝ)]
    with L hPriceL hRatioL hLarge
  intro hL
  filter_upwards [hPriceL hL,hRatioL hL] with N hPriceN hRatioN
  let w : Window := ⟨D,L,hL,N⟩
  let z := zAt w g 0
  have hz : ‖z‖ ≤ η := by
    have h := norm_add_le (z-nativeStepRatio D (g : ℂ) 0) (nativeStepRatio D (g : ℂ) 0)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add hRatioN.le hNativeSmall).trans_eq (by ring))
  have hzHalf : ‖z‖ ≤ 1/2 := hz.trans ((min_le_left _ _).trans (by norm_num))
  have hzInv : ‖(1+z)⁻¹‖ ≤ 2 := (norm_inv_one_add_le z hzHalf).trans (by linarith)
  intro _ _ T hT
  let U := auxiliaryCompensatedMeasure w g T z
  have hWord (q : AuxiliaryCompensatedWord) :
      ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) *
        (∫⁻ y, referenceUV_torusSteinerWeight T κ y ∂(U q).variation) ≤ M q := by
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
        _ ≤ A^2 * (2 * (Ck*η)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hzInv (mul_le_mul_of_nonneg_left hz hCk.le)
            (by positivity) (by positivity)) (sq_nonneg _)
        _ = 2*A^2*Ck*η := by ring
  exact ⟨hzHalf, hWord⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
