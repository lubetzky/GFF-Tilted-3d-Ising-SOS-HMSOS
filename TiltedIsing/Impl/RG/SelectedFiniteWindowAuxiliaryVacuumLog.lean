-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticOrderCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumExpansion
import all TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import Mathlib.Tactic

/-! # Absolute summability of the actual auxiliary vacuum logarithm -/

public section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

private theorem smallCompensatedInputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∃ M : AuxiliaryCompensatedWord → ℝ≥0∞,
        (∑' q, M q) < ⊤ ∧ ENNReal.ofReal B * (∑' q, M q) ≤ 2⁻¹ ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨D,L,hL,N⟩
          let z := zAt w g 0
          ∀ (T : ℝ) [Fact (0 < T)], ‖z‖ ≤ 1/2 ∧
            ∀ q, ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) *
              (∫⁻ y, referenceUV_torusSteinerWeight T 0 y
                ∂(auxiliaryCompensatedMeasure w g T z q).variation) ≤ M q := by
  classical
  rcases isEmpty_or_nonempty (W.weights × DressedSourceParameter s.val b) with hI | hI
  · exact ⟨1,one_pos,fun i => (hI.false i).elim⟩
  let i₀ := hI.some
  have hs2 : 0 < s.val^2 := pow_pos s.property 2
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨δ,C,hδ,hC,hBare⟩ := finiteWindow_auxiliaryPositiveWord_smallEnvelope_on_compact K hK hpos A
    (zero_lt_one.trans_le hA)
  obtain ⟨γ,hγ,hRatio⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  obtain ⟨d₀,C₀,hd₀,hC₀,hNative⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨Ck,hCk,hComp⟩ := nativeCenteredC3KineticCoefficient_auxiliaryPolynomialMass
    (packet7C3Parameters (packet7C3SelectedChart P i₀))
  let η := min (1/8) (1/(16*B*A^2*Ck))
  have hη : 0 < η := lt_min (by norm_num) (by positivity [zero_lt_one.trans_le hA])
  let d := min (δ*s.val^2) (min (γ*s.val^2)
    (min d₀ (min (s.val^2/(4*B*C)) (η/(2*C₀)))))
  have hd : 0 < d := lt_min (mul_pos hδ hs2) (lt_min (mul_pos hγ hs2)
    (lt_min hd₀ (lt_min (div_pos hs2 (by positivity)) (div_pos hη (by positivity)))))
  refine ⟨d,hd,?_⟩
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
        (∫⁻ y, referenceUV_torusSteinerWeight T 0 y ∂(U q).variation) ≤ M q := by
    cases q with
    | inl q => exact hPriceN T z hzInv q
    | inr v =>
      change ENNReal.ofReal (A^2) *
        (∫⁻ y : Pos 2 0, referenceUV_torusSteinerWeight T 0 y ∂(U (.inr v)).variation) ≤ _
      have h := hComp (packet7C3Parameters D) rfl (c/2) T
        (packet7InitialRadius_half_pos D) z v
      refine (mul_le_mul' le_rfl h).trans ?_
      rw [← ofReal_norm,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ A^2 * (2 * (Ck*η)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hzInv (mul_le_mul_of_nonneg_left hz hCk.le)
            (by positivity) (by positivity)) (sq_nonneg _)
        _ = 2*A^2*Ck*η := by ring
  exact ⟨hzHalf, hWord⟩

private theorem vacuumTuplePrice_le {n : ℕ} (d : Fin (n+1) → ℕ)
    (Γ θ : ℝ) (hΓ : 1 ≤ Γ) (hθ : 0 ≤ θ)
    (area : ℝ≥0∞) (m : Fin (n+1) → ℝ≥0∞) :
    let A := 4 * Real.sqrt Γ
    ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
      ((area * ∏ k, m k) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees d) : ℝ≥0∞) *
          ENNReal.ofReal (θ^n * (Real.sqrt Γ)^(∑ k, d k)))) ≤
      area * (ENNReal.ofReal θ)^n * ∏ k, ENNReal.ofReal (A^(d k)) * m k := by
  intro A
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCount : (Nat.card (JetKernelOneStepAssignedWickTrees d) : ℝ≥0∞) ≤
      ENNReal.ofReal ((n+1).factorial : ℝ) * ENNReal.ofReal (4^(∑ k, d k) : ℝ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← Finset.prod_pow_eq_pow_sum]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast assigned_count_le_factorial_four d)
  have hPow : ENNReal.ofReal (4^(∑ k, d k) : ℝ) *
      ENNReal.ofReal ((Real.sqrt Γ)^(∑ k, d k)) = ∏ k, ENNReal.ofReal (A^(d k)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hA _),
      Finset.prod_pow_eq_pow_sum]
  have hCancel : ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
      ENNReal.ofReal ((n+1).factorial : ℝ) = 1 := by
    have hPos : (0 : ℝ) < (n+1).factorial := by positivity
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hPos.le), inv_mul_cancel₀ hPos.ne',
      ENNReal.ofReal_one]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (mul_le_mul' hCount le_rfl))).trans ?_
  rw [ ENNReal.ofReal_mul (pow_nonneg hθ _),
    ENNReal.ofReal_pow hθ]
  calc
    _ = (ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
          ENNReal.ofReal ((n+1).factorial : ℝ)) *
        ((area * (ENNReal.ofReal θ)^n) *
          ((ENNReal.ofReal (4^(∑ k, d k) : ℝ) *
            ENNReal.ofReal ((Real.sqrt Γ)^(∑ k, d k))) * ∏ k, m k)) := by ac_rfl
    _ ≤ _ := by rw [hCancel, one_mul, hPow, ← Finset.prod_mul_distrib]

private theorem auxiliaryVacuumLog_summable_of_coordinates
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ A θ : ℝ, 1 ≤ A ∧ 0 < θ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (V : ℝ)
      (hVp : 0 < V) (hV : 1 ≤ V) (hz : ‖z‖ ≤ 1/2),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let T := c/2*V
      let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
      let f := auxiliaryCompensatedDegree
      let β := auxiliaryCompensatedColors
      ∀ [Fact (0 < T)] (U : ∀ q, VM (f q) 0) [∀ q, IsFiniteMeasure (U q).variation]
        (X : Alg (irDim c V)) (M : AuxiliaryCompensatedWord → ℝ≥0∞),
        (∑' q, M q) < ⊤ → ENNReal.ofReal θ * (∑' q, M q) ≤ 2⁻¹ →
        (∀ q, ENNReal.ofReal (A^(f q)) * (U q).variation univ ≤ M q) →
        (∀ u, HasSum (fun q => (basis _).coord u (nativeCenteredPairedWord c V T a (β q) (U q)))
          ((basis _).coord u X)) →
        Summable (fun n => ‖scalarPart
          (stepLogCoefficient (Q.shellCovariance c V 0 z) (substitute X) n)‖) := by
  classical
  obtain ⟨Γ,B,hΓ,hB,hTuple⟩ := selectedAuxiliaryVacuum_wordIntegral_le P
  let A := 4 * Real.sqrt Γ
  let θ := B/Γ
  have hA : 1 ≤ A := by
    have h := Real.one_le_sqrt.mpr hΓ
    dsimp only [A]
    linarith
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨A, θ, hA, hθ, ?_⟩
  intro i z V hVp hV hz D c Q T a f β _ U _ X M hM hSmall hWord hCoord
  let C := Q.shellCovariance c V 0 z
  let area := (volume : Measure (ReferenceUVSquareTorus T)) univ
  have hArea : area ≠ ⊤ := (measure_lt_top _ _).ne
  apply (summable_nat_add_iff 1).mp
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  let E (n : ℕ) (p : Fin (n+1) → AuxiliaryCompensatedWord) :=
    area * (ENNReal.ofReal θ)^n * ∏ k, M (p k)
  have hE : (∑' n, ∑' p, E n p) < ⊤ :=
    (auxiliaryCompensatedTuples_geometricEnvelope M area (ENNReal.ofReal θ) hArea hM.ne hSmall).2
  refine ((ENNReal.tsum_le_tsum fun n => ?_).trans_lt hE).ne
  have hSum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
    f c V T a β U C scalarPart X (n+1) (fun u => (hCoord u).summable.norm) hCoord
  apply hSum.enorm_le_of_bounded ENNReal.summable.hasSum
  intro p
  rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
  have hRaw := hTuple i z hVp hz hV n (f ∘ p) (fun k => β (p k))
    (fun k => auxiliaryCompensatedDegree_even (p k)) (fun k => U (p k))
  refine (mul_le_mul' le_rfl hRaw).trans ?_
  refine (vacuumTuplePrice_le (f ∘ p) Γ θ hΓ hθ.le area
    (fun k => (U (p k)).variation univ)).trans ?_
  exact mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hWord (p k))

/-- The actual first auxiliary vacuum logarithm is absolutely summable
on a common coupling disc, after the physical period and cutoff thresholds. -/
theorem selectedFiniteWindowFirstAuxiliaryVacuumLog_summable_of_period_ge_one
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        let z := zAt w g 0
        ∀ V : ℝ, 1 ≤ V →
          Summable (fun r => ‖scalarPart (stepLogCoefficient
            ((packet7C3Parameters D).shellCovariance (packet7InitialRadius D) V 0 z)
            (substitute (gmt20NativeShellInput (packet7C3Parameters D)
              (packet7InitialRadius D) V z (ordinary w g 0 V))) r)‖) := by
  classical
  obtain ⟨A,θ,hA,hθ,hVac⟩ := auxiliaryVacuumLog_summable_of_coordinates P
  obtain ⟨d,hd,H⟩ := smallCompensatedInputMass P A θ hA hθ
  refine ⟨d,hd,?_⟩
  intro i g hg D
  obtain ⟨M,hM,hSmall,hMass⟩ := H i g hg
  filter_upwards [hMass,eventually_ge_atTop (1 : ℝ)] with L hL' hLarge
  intro hL
  filter_upwards [hL' hL] with N hN
  intro _ _ V hV
  have hVp : 0 < V := zero_lt_one.trans_le hV
  let w : Window := ⟨D,L,hL,N⟩
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  let T := c/2*V
  let z := zAt w g 0
  let U := auxiliaryCompensatedMeasure w g T z
  let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
  let C := Q.shellCovariance c V 0 z
  let X := gmt20NativeShellInput Q c V z (ordinary w g 0 V)
  let f := auxiliaryCompensatedDegree
  let β := auxiliaryCompensatedColors
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hVp⟩
  obtain ⟨hz,hPrice⟩ := hN T
  have hWord (q : AuxiliaryCompensatedWord) :
      ENNReal.ofReal (A^(f q)) * (U q).variation univ ≤ M q := by
    letI : Nonempty (Slots (f q) 0) := by
      cases q <;> exact ⟨.inl ⟨0,by simp [f,auxiliaryCompensatedDegree]⟩⟩
    refine (mul_le_mul' le_rfl ?_).trans (hPrice q)
    rw [← lintegral_one]
    exact lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le T 0 le_rfl y
  have hUniv (q : AuxiliaryCompensatedWord) : (U q).variation univ ≤ M q := by
    refine (le_mul_of_one_le_left' ?_).trans (hWord q)
    exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ hA)
  have hTotal := (ENNReal.tsum_le_tsum hUniv).trans_lt hM
  letI : ∀ q, IsFiniteMeasure (U q).variation := fun q =>
    ⟨(ENNReal.le_tsum (f := fun l => (U l).variation univ) q).trans_lt hTotal⟩
  apply hVac i z V hVp hV hz U X M hM hSmall hWord
  intro v
  have h := finiteWindow_auxiliaryCompensatedWord_coord_hasSum_of_mass w hLarge g ⟨V,hVp⟩ hTotal v
  change HasSum (fun q => (basis _).coord v
    (nativeOrdinaryPairedJetWord c V T a (β q) (fun _ => []) (U q))) ((basis _).coord v X) at h
  simp_rw [nativeOrdinaryPairedJetWord_nil] at h
  exact h

/-- The auxiliary-period tail carries the absolute vacuum logarithm at
the actual incoming ratio of every selected window on a common disc. -/
theorem selectedFiniteWindowFirstAuxiliaryVacuumLog_summable
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        finiteWindowFirstAuxiliaryVacuumLogSummable ⟨D,L,hL,N⟩ g := by
  obtain ⟨d,hd,H⟩ := selectedFiniteWindowFirstAuxiliaryVacuumLog_summable_of_period_ge_one P
  refine ⟨d,hd,?_⟩
  intro i g hg D
  filter_upwards [H i g hg] with L hL
  intro hLp
  filter_upwards [hL hLp] with N hN
  exact (eventually_ge_atTop (1 : ℝ)).mono hN

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
