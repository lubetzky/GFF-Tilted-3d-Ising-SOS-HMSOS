-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioTorusLine
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
import TiltedIsing.Impl.RG.SelectedMovingRatioResidual
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledSection
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass

/-! # Weighted central section at the finite-window ratio -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The differentiated torus covariance at a supplied ratio, in occurrence units. -/
@[expose] noncomputable def torusCovarianceAtRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (L : ℝ) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    Matrix (Fin q) (Fin q) ℂ :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c / 2
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let E : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
  Matrix.of fun i k => ∑ l,
    nativeOrdinaryOccurrenceJet c L (s*L) a (χ i, true) ((d i).map E) (u i) (phiIdx l false) *
      P.shellCovariance c L j z l *
      nativeOrdinaryOccurrenceJet c L (s*L) a (ψ k, false) ((e k).map E) (v k) (phiIdx l true)

/-- Each differentiated torus entry is continuous in its endpoint positions. -/
theorem continuous_torusCovarianceAtRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L) {q : ℕ}
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) (h k : Fin q) :
    Continuous (fun p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) =>
      torusCovarianceAtRatio D z j L χ ψ p.1 p.2 d e h k) := by
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  let a := (-(Q.sqrtDisc : ℂ)/(s : ℂ)) *
    (((s : ℂ)⁻¹)^((d h).length+(e k).length) * (-1 : ℂ)^(d h).length)
  let diff (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := s⁻¹ • (p.2 k - p.1 h)
  let K := absorbedTorusShellCoordinate Q c L j z
    (if χ h then 1 else -1) ((d h).count 0+(e k).count 0) ((d h).count 1+(e k).count 1)
  have hEq (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :
      torusCovarianceAtRatio D z j L χ ψ p.1 p.2 d e h k =
        if χ h = ψ k then a * K (diff p) else 0 :=
    nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j (χ h) (ψ k) (p.1 h) (p.2 k) (d h) (e k)
  by_cases hh : χ h = ψ k
  · simp_rw [hEq, if_pos hh]
    have hK : Continuous K := by
      unfold K absorbedTorusShellCoordinate
      exact continuous_torusProbeKernel c L (fun p =>
        infraredMomentumPower ((d h).count 0+(e k).count 0) ((d h).count 1+(e k).count 1) p *
          Q.shellMultiplier c j z (if χ h then 1 else -1) p)
    have hdiff : Continuous diff := by unfold diff; fun_prop
    exact continuous_const.mul (hK.comp hdiff)
  · simp_rw [hEq, ite_eq_right hh]
    exact continuous_const

private theorem enorm_torusMarkedDensity_le_atRatio
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖z‖ ≤ 1/2)
    {q n m : ℕ} (A : GaussianOccurrenceFamily V (q+q+n)) (E : Fin n → GeneratorSpace m)
    (a : Finset (Fin (2*m))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length)
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    let C := torusCovarianceAtRatio D z j L χ ψ u v d e
    let r := ((2 : ℝ)^j)⁻¹
    let N := q - S.toList.length
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖referenceUV_markedDensity A id id E C a S H‖ₑ ≤
      ‖contractionCovarianceProduct C H‖ₑ *
        ENNReal.ofReal (((384/Real.pi^2)*r)^N * (2*r)^k) *
        ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ n E)‖ₑ := by
  intro C r N k
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have finiteCube : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have hres : ‖∫ t in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det‖ ≤
      ((384/Real.pi^2)*r)^N * (2*r)^k := by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Filter.Eventually.of_forall fun t =>
        norm_selectedTorusWickResidualDet_le_atRatio D z j hL hz χ ψ u v d e
          S A.blackVertex A.whiteVertex t H)
    simpa [C, torusCovarianceAtRatio, r, N, k, I, Real.volume_Icc_pi, Measure.real] using h
  have hsign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, norm_mul, hsign, firstTree_unitSign_norm,
    mul_one, one_mul]
  rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  simp only [ofReal_norm]
  exact mul_le_mul' (mul_le_mul' le_rfl (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hres)) le_rfl

private theorem measurable_weightedCentralLine
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) (b w : Fin q)
    (r κ : ℝ) :
    Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
        ‖torusCovarianceAtRatio D z j L χ ψ (fun _ => 0) (fun _ => x) d e b w‖ₑ) := by
  let v₀ (x : ℝ × ℝ) : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) := (fun _ => 0, fun _ => x)
  have hv₀ : Measurable v₀ := by
    unfold v₀
    exact measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id)
  have hW : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0)) := by
    unfold referenceUV_steinerEdgeWeight
    fun_prop
  have hC := continuous_torusCovarianceAtRatio D z j hL χ ψ d e b w
  exact hW.mul (hC.measurable.comp hv₀).enorm

private theorem selectedTorusPlacement_centralMass_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let r := ((2 : ℝ)^j)⁻¹
      ‖z‖ ≤ 1/2 → ∀ {L : ℝ}, 1 ≤ r * L →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → ∀ {q : ℕ}
        (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
        (h k : Fin q) (hd : (d h).length + (e k).length ≤ 4),
        (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) ((packet7InitialRadius D / 2)*L/2),
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
            ‖torusCovarianceAtRatio D z j L χ ψ (fun _ => 0) (fun _ => x) d e h k‖ₑ)
          ≤ ENNReal.ofReal (B * r^((d h).length + (e k).length) / r) := by
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ :=
    selectedOrdinaryLabelledPlacement_torusDomination_atRatio P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i z j D r hz L hside κ hκ hcap q χ ψ d e h k hd
  obtain ⟨G, _, _, hMass, hPoint⟩ := hLine i j _ hd
  refine (lintegral_mono_ae ?_).trans
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (hMass κ hκ hcap))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ)))
    (s := Metric.closedBall 0 ((packet7InitialRadius D / 2)*L/2))
      Metric.isClosed_closedBall.measurableSet] with x hx
  apply mul_le_mul' le_rfl
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have h₀ := hPoint hside z hz χ ψ (fun _ => 0) (fun _ => x) d e h k
    rfl (by simpa only [sub_zero] using hx)
  change ‖torusCovarianceAtRatio D z j L χ ψ (fun _ => 0) (fun _ => x) d e h k‖ ≤
    G (x - 0) at h₀
  simpa only [sub_zero] using h₀

/-- Once the centre coordinates fix the displacements of the selected
lines, the section of the actual signed density pays all contracted
derivatives, without spending any incoming spatial weight on field
division or trimming. Here the test envelope carries the incoming
vertex weights and the selected-line spatial weights. -/
theorem selectedTorusPlacement_weightedSection_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L → 1 ≤ r * L →
        ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {V : Type} [Fintype V] [LinearOrder V] {q n m : ℕ}
          (A : GaussianOccurrenceFamily V (q+q+n)) (E : Fin n → GeneratorSpace m)
          (a : Finset (Fin (2*m))) (S : Finset (ForestPair V))
          (H : ContractionHistory q S.toList.length)
          (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)),
          let I := Fin S.toList.length
          let Bk := jetKernelOneStepHistoryBlackEmbedding H
          let Wk := jetKernelOneStepHistoryWhiteEmbedding H
          let Wgt (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0)
          let μ := (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 ((c/2)*L/2))
          let k := (∑ h, (d h).length) + (∑ l, (e l).length)
          (∀ h : I, (d (Bk h)).length + (e (Wk h)).length ≤ 4) →
          ∀ (u v : (I → ℝ × ℝ) → Fin q → ℝ × ℝ)
            (_hx : ∀ x h, v x (Wk h) - u x (Bk h) = x h)
            (F : (I → ℝ × ℝ) → ℂ) (M : ENNReal),
          (∀ x, ‖F x‖ₑ ≤ M * ∏ h, Wgt (x h)) →
          (∫⁻ x, ‖F x * referenceUV_markedDensity A id id E
            (torusCovarianceAtRatio D z j L χ ψ (u x) (v x) d e)
            a S H‖ₑ ∂Measure.pi (fun _ : I => μ)) ≤
            (M * ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ n E)‖ₑ) *
              (ENNReal.ofReal (B/r)^S.toList.length *
                ENNReal.ofReal (((384/Real.pi^2)*r)^(q-S.toList.length)) *
                ENNReal.ofReal ((2*r)^k)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedTorusPlacement_centralMass_le_atRatio P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i z j D c r hz L hL hside κ hκ hκ' V _ _ q n m A E a S H χ ψ d e I Bk Wk Wgt μ k hd
    u v hx F M hF
  let C (x : I → ℝ × ℝ) :=
    torusCovarianceAtRatio D z j L χ ψ (u x) (v x) d e
  let ks (h : I) := (d (Bk h)).length + (e (Wk h)).length
  let kr := (∑ h, (d (contractionResidualBlack H h)).length) +
    (∑ l, (e (contractionResidualWhite H l)).length)
  let J := ((384/Real.pi^2)*r)^(q-S.toList.length)
  let U := ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ n E)‖ₑ
  let C₀ (x : ℝ × ℝ) :=
    torusCovarianceAtRatio D z j L χ ψ (fun _ => 0) (fun _ => x) d e
  let G (h : I) (x : ℝ × ℝ) := Wgt x * ‖C₀ x (Bk h) (Wk h)‖ₑ
  have hcoord (x : I → ℝ × ℝ) (h : I) :
      C x (Bk h) (Wk h) = C₀ (x h) (Bk h) (Wk h) := by
    have h₁ := nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j
      (χ (Bk h)) (ψ (Wk h)) (u x (Bk h)) (v x (Wk h)) (d (Bk h)) (e (Wk h))
    have h₂ := nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j
      (χ (Bk h)) (ψ (Wk h)) 0 (x h) (d (Bk h)) (e (Wk h))
    change C x (Bk h) (Wk h) = _ at h₁
    change C₀ (x h) (Bk h) (Wk h) = _ at h₂
    rw [h₁, h₂]
    simp only [hx, sub_zero]
  have hG (h : I) : Measurable (G h) :=
    measurable_weightedCentralLine D z j hL χ ψ d e (Bk h) (Wk h) r κ
  have hbound (x : I → ℝ × ℝ) :
      ‖F x * referenceUV_markedDensity A id id E (C x) a S H‖ₑ ≤
        (∏ h, G h (x h)) * (M * (ENNReal.ofReal (J*(2*r)^kr) * U)) := by
    rw [enorm_mul]
    refine (mul_le_mul' (hF x) (enorm_torusMarkedDensity_le_atRatio
      D z j hL hz A E a S H χ ψ (u x) (v x) d e)).trans_eq ?_
    change (M * ∏ h, Wgt (x h)) *
        (‖contractionCovarianceProduct (C x) H‖ₑ * ENNReal.ofReal (J*(2*r)^kr) * U) = _
    rw [← ofReal_norm, jetKernelOneStep_history_covariance_prod, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm, G, Finset.prod_mul_distrib]
    have hCprod : (∏ h : I, ‖C x (Bk h) (Wk h)‖ₑ) =
        ∏ h : I, ‖C₀ (x h) (Bk h) (Wk h)‖ₑ := by simp_rw [hcoord]
    change _ * ((∏ h : I, ‖C x (Bk h) (Wk h)‖ₑ) * _ * _) = _
    rw [hCprod]
    exact (show ∀ a b c d e : ENNReal, (a*b)*(c*d*e) = (b*c)*(a*(d*e))
      from fun a b c d e => by ac_rfl) _ _ _ _ _
  let hGprod : Measurable (fun x : I → ℝ × ℝ => ∏ h, G h (x h)) :=
    Finset.measurable_prod _ fun h _ => (hG h).comp (measurable_pi_apply h)
  have hr : 0 < r := by dsimp [r]; positivity
  have hk : k = (∑ h : I, ks h) + kr := labelledHistory_contracted_order H d e
  calc
    _ ≤ ∫⁻ x, (∏ h, G h (x h)) * (M * (ENNReal.ofReal (J*(2*r)^kr) * U))
        ∂Measure.pi (fun _ : I => μ) := lintegral_mono hbound
    _ ≤ (∏ h : I, ENNReal.ofReal (B*r^(ks h)/r)) *
        (M * (ENNReal.ofReal (J*(2*r)^kr) * U)) := by
      rw [lintegral_mul_const _ hGprod, referencePlanar_lintegral_pi_prod μ G hG]
      refine mul_le_mul' (Finset.prod_le_prod fun h _ => ?_) le_rfl
      exact hLine i z j hz hside κ hκ hκ' χ ψ d e (Bk h) (Wk h) (hd h)
    _ ≤ _ := by
      have hFactor (h : I) : ENNReal.ofReal (B*r^(ks h)/r) =
          ENNReal.ofReal (B/r) * ENNReal.ofReal (r^(ks h)) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B/r)]
        congr 1
        ring
      let K := ∑ h : I, ks h
      let Cline := ENNReal.ofReal (B/r)^S.toList.length
      have hCard : Fintype.card I = S.toList.length := Fintype.card_fin _
      have hprod : (∏ h : I, ENNReal.ofReal (B*r^(ks h)/r)) =
          Cline * ENNReal.ofReal (r^K) := by
        simp_rw [hFactor]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          ← ENNReal.ofReal_prod_of_nonneg (fun h : I => fun _ => pow_nonneg hr.le (ks h)),
          Finset.prod_pow_eq_pow_sum, hCard]
      have hres : ENNReal.ofReal (J*(2*r)^kr) =
          ENNReal.ofReal J * ENNReal.ofReal ((2*r)^kr) :=
        ENNReal.ofReal_mul (by dsimp [J]; positivity)
      have ht : ENNReal.ofReal ((2*r)^k) =
          ENNReal.ofReal ((2*r)^K) * ENNReal.ofReal ((2*r)^kr) := by
        rw [hk, pow_add, ENNReal.ofReal_mul (by positivity)]
      change _ ≤ (M * U) * (Cline * ENNReal.ofReal J * ENNReal.ofReal ((2*r)^k))
      rw [hprod, hres, ht]
      have hp : ENNReal.ofReal (r^K) ≤ ENNReal.ofReal ((2*r)^K) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le (by linarith) _)
      refine (mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl).trans_eq ?_
      exact (show ∀ a b c d e f : ENNReal, (a*b)*(c*(d*e*f)) = (c*f)*(a*d*(b*e))
        from fun a b c d e f => by ac_rfl) _ _ _ _ _ _

end TiltedIsing.Impl.Reference.Packet7R1
