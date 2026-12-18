-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import TiltedIsing.Impl.Reference.ContinuumTorusResidual
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import all TiltedIsing.Impl.Reference.ContinuumOrientedPlacement
import Mathlib.Tactic

/-! # Absolute mass of a restored projected receiving history -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem measurable_restoredReceivingLine (Q : GMT20Parameters)
    (c L d : ℝ) (j : ℕ) (z : ℂ) (ω : ℤˣ) (a : ℂ) :
    Measurable (fun x : ℝ × ℝ => ‖a * Q.positionPropagator c L j z ω (d⁻¹ • x)‖ₑ) := by
  unfold positionPropagator
  apply Continuous.measurable
  apply Continuous.enorm
  apply continuous_const.mul
  apply continuous_const.mul
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp ((momentumPairingCLM (adaptedMode L n)).continuous.comp
      (continuous_const_smul _)))))

private theorem enorm_restoredReceivingLine_centralMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let d := c/2
      let r := ((2 : ℝ)^j)⁻¹
      let z := nativeStepRatio D g j
      ‖z‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c*r →
      ∀ (ω : ℤˣ) [Fact (0 < d*L)],
        (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (d*L/2),
          ‖(-(Q.sqrtDisc : ℂ)/(d : ℂ)) *
            Q.positionPropagator c L j z ω (d⁻¹ • x)‖ₑ) ≤ ENNReal.ofReal (B/r) := by
  obtain ⟨B, κ, κ₀, hB, _, hκ₀, h⟩ := selectedCenteredRestoredLine_haarMass_le P
  refine ⟨B, hB, ?_⟩
  intro i g j D Q c d r z hz L hL hp ω _
  let G (y : ℝ × ℝ) :=
    ‖(-(Q.sqrtDisc : ℂ)/(d : ℂ)) * Q.positionPropagator c L j z ω (d⁻¹ • y)‖ₑ
  have hG : Measurable G := measurable_restoredReceivingLine Q c L d j z ω _
  rw [← (referenceUV_squareCellLift_preserving (d*L)).lintegral_comp hG]
  have hm := h i g ω ω hL j 0 0 0 le_rfl hκ₀.le hz hp (by simp)
  let H (x : ReferenceUVSquareTorus (d*L)) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 (r • referenceUV_squareCellLift (d*L) x) 0) *
      G (referenceUV_squareCellLift (d*L) x)
  have hmass : (∫⁻ x, H x) ≤ ENNReal.ofReal (B/r) := by
    simpa only [zero_mul, add_zero, H, G, positionPropagator, torusProbeKernel] using hm
  refine (lintegral_mono fun x => ?_).trans hmass
  have hw : 1 ≤ ENNReal.ofReal
      (referenceUV_steinerEdgeWeight 0 (r • referenceUV_squareCellLift (d*L) x) 0) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    let x₀ := r • referenceUV_squareCellLift (d*L) x
    have hdistance : 0 ≤ dist x₀ 0 := dist_nonneg
    change 1 ≤ referenceUV_steinerEdgeWeight 0 x₀ 0
    simp only [referenceUV_steinerEdgeWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact one_le_pow₀ (le_add_of_nonneg_right hdistance)
  exact le_mul_of_one_le_left' hw

private theorem projectedMass_factor (test tree residual wick wedge gram : ℝ≥0∞) :
    test * ((tree * residual) * (wick * (wedge * gram))) =
      (tree * wick) * (test * wedge * (gram * residual)) := by
  ac_rfl

/-- At fixed incoming positions, the absolute mass of the restored
signed projected history pays one restored line mass for each tree
edge and one restored Gram factor for each residual pair. The output
test is bounded in its original retained coordinates. The free Haar
area has already been removed. -/
theorem selectedCenteredProjectedRestoredWordTest_centralMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := c/2
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c*R →
      ∀ [Fact (0 < d*L)],
      ∀ {r q t m : ℕ} {f : Fin (r+1) → ℕ}
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
      (hb : A.blackVertex = fun i => (pick (.inl i)).1)
      (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
      (M : ℝ≥0∞) (_hM : ∀ y, ‖F y‖ₑ ≤ M)
      (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ),
      let T := d*L
      let S := H.1.val
      let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
      let hJ := (wickSpanningTrees_isTree H.1.property).connected
      let I := {i : Fin (r+1) // i ≠ root}
      let p := renormalizedAnchorParent J hJ root
      let k := jetKernelOneStepParentLineIndex S H.1.property root
      let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
      let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
      let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
      let fwd (i : I) : Bool := decide ((b i).1 = i.val)
      let Z (z : I → ℝ × ℝ) :=
        continuumTreeTranslation root (fun i => J.dist i root) p
          (renormalizedAnchorParent_decreases J hJ root) fwd 0 z off
      let C := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))
      let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H.2.val pick χ ψ anchor F
      (∫⁻ z in C, ‖word (fun i l => y i l + Z z i)‖ₑ
        ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))) ≤
          M * ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
            (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r)) := by
  classical
  obtain ⟨B, hB, hLineMass⟩ := enorm_restoredReceivingLine_centralMass_le P
  refine ⟨B,hB,?_⟩
  intro i g j D c d R hz L hL hp _ r q t m f A e u pick χ ψ anchor hb hw H F M hM root y
    T S J hJ I p k b w off fwd Z C word
  let Q := packet7C3Parameters D
  let a : ℂ := -(Q.sqrtDisc : ℂ)/(d : ℂ)
  let z := nativeStepRatio D g j
  let Γ := (192*c / (Real.pi^2*Q.sqrtDisc)) / 2^j
  let K := ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖
  let pos (v : I → ℝ × ℝ) (k : Σ i, Fin (f i)) := y k.1 (.inl k.2) + Z v k.1
  let bp (v : I → ℝ × ℝ) (i : Fin q) := (χ i, d⁻¹ • pos v (pick (.inl i)))
  let wp (v : I → ℝ × ℝ) (i : Fin q) := (ψ i, d⁻¹ • pos v (pick (.inr (.inl i))))
  let E (i : I) (x : ℝ × ℝ) :=
    ‖a * Q.positionPropagator c L j z (χ (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i))) (d⁻¹ • x)‖ₑ
  have hE (i : I) : Measurable (E i) :=
    measurable_restoredReceivingLine Q c L d j z
      (χ (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i))) a
  have hδ (v : I → ℝ × ℝ) (i : I) : pos v (b i) - pos v (w i) = v i := by
    have hEnds : ((b i).1 = i.val ∧ (w i).1 = p i) ∨
        ((b i).1 = p i ∧ (w i).1 = i.val) := by
      have h := Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root
        A.blackVertex A.whiteVertex H.2 i)
      simpa only [hb, hw, b, w] using h
    have he := continuumTreeTranslation_difference root (fun i => J.dist i root) p
      (renormalizedAnchorParent_decreases J hJ root) fwd 0 v off i
    change (if fwd i then Z v i.val + (off i - Z v (p i))
      else Z v (p i) + (off i - Z v i.val)) = _ at he
    rcases hEnds with ⟨hb',hw'⟩ | ⟨hb',hw'⟩
    · have hf : fwd i = true := by simp [fwd, hb']
      simp [hf] at he
      calc
        _ = Z v i.val + (off i - Z v (p i)) := by
          simp only [pos, hb', hw', off]
          abel
        _ = _ := he
    · have hn : (b i).1 ≠ i.val := hb'.trans_ne (renormalizedAnchorParent_adj J hJ root i).ne.symm
      have hf : fwd i = false := decide_eq_false_iff_not.mpr hn
      simp [hf] at he
      calc
        _ = Z v (p i) + (off i - Z v i.val) := by
          simp only [pos, hb', hw', off]
          abel
        _ = _ := he
  let M₀ := M * ENNReal.ofReal K * ENNReal.ofReal ((384 / Real.pi^2)*R)^(q-r)
  have hr : S.toList.length = r := wickSpanningTrees_toList_length S H.1.property
  have hCard : Fintype.card I = r := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (finSuccAboveEquiv root).symm
  have hBounds (v : I → ℝ × ℝ) :
      ‖word (fun i l => y i l + Z v i)‖ₑ ≤ (∏ i, E i (v i)) * M₀ := by
    let out : (Fin t ⊕ Fin 0) → ℝ × ℝ :=
      Sum.elim (fun l => pos v (pick (.inr (.inr l)))) Fin.elim0
    let Cov := nativeReceivingPlacementCovariance D g j L (bp v) (wp v)
    have hWord : word (fun i l => y i l + Z v i) =
        (referenceUV_liftSign (referenceUV_wrapImages T anchor out) *
          F (referenceUV_wrapReanchor T anchor out)) *
          (a^q * referenceUV_markedDensity A id id e Cov u S H.2.val) :=
      projectedRestoredWordTest_congr_covariance D g j L hL A e u S H.2.val pick χ ψ anchor F _
    have hd : 0 < d := half_pos (packet7Radius_pos D)
    have hΓ : ENNReal.ofReal Γ * ‖a‖ₑ = ENNReal.ofReal ((384/Real.pi^2)*R) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by dsimp only [Γ]; positivity [packet7Radius_pos D, Q.sqrtDisc_pos])]
      congr 1
      dsimp only [a, Γ, d, R]
      rw [norm_div, norm_neg, Complex.norm_of_nonneg Q.sqrtDisc_pos.le,
        Complex.norm_of_nonneg hd.le]
      field_simp [Q.sqrtDisc_pos.ne', (packet7Radius_pos D).ne', Real.pi_ne_zero,
        (show (2:ℝ)^j ≠ 0 by positivity)]
      all_goals ring
    have hprod : ‖a‖ₑ^r * ‖contractionCovarianceProduct Cov H.2.val‖ₑ ≤ ∏ i, E i (v i) := by
      rw [← ofReal_norm (contractionCovarianceProduct Cov H.2.val), jetKernelOneStep_history_covariance_prod,
        norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      simp only [ofReal_norm]
      let G (l : Fin S.toList.length) := ‖Cov (jetKernelOneStepHistoryBlackEmbedding H.2.val l)
        (jetKernelOneStepHistoryWhiteEmbedding H.2.val l)‖ₑ
      change ‖a‖ₑ^r * (∏ l, G l) ≤ _
      have hPower : ‖a‖ₑ^r = ∏ _ : I, ‖a‖ₑ := by
        rw [Finset.prod_const, Finset.card_univ, hCard]
      rw [← k.prod_comp G, hPower, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun i _ => ?_
      rw [← enorm_mul]
      simp only [Cov, nativeReceivingPlacementCovariance, Matrix.of_apply, E, bp, wp, ← smul_sub]
      split_ifs
      · have h : pos v (pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))) -
            pos v (pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))) = v i :=
          hδ v i
        rw [h, mul_neg, enorm_neg]
      · rw [neg_zero, mul_zero, enorm_zero]
        exact zero_le
    have hq : q = r + (q-r) := by
      have h : S.toList.length ≤ q := contractionHistory_le H.2.val
      exact (Nat.add_sub_of_le (hr ▸ h)).symm
    rw [hWord, enorm_mul, enorm_mul, referenceUV_liftSign_enorm, one_mul, enorm_mul, enorm_pow]
    refine (mul_le_mul' (hM _) (mul_le_mul' le_rfl
      (enorm_nativeReceiving_markedDensity_le D g j hL hz A e u S H.2.val (bp v) (wp v)))).trans ?_
    change M * (‖a‖ₑ^q *
      (‖contractionCovarianceProduct Cov H.2.val‖ₑ * ENNReal.ofReal (K * Γ^(q-S.toList.length)))) ≤ _
    have hΓ₀ : 0 ≤ Γ := by dsimp only [Γ]; positivity [packet7Radius_pos D, Q.sqrtDisc_pos]
    have hpow : Γ^(q-S.toList.length) = Γ^(q-r) := congrArg (fun k => Γ^(q-k)) hr
    rw [hpow, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow hΓ₀]
    conv_lhs => rw [show ‖a‖ₑ^q = ‖a‖ₑ^r * ‖a‖ₑ^(q-r) by rw [← pow_add, ← hq]]
    have hfactor : ENNReal.ofReal Γ ^ (q-r) * ‖a‖ₑ^(q-r) =
        ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r) := by
      rw [← mul_pow, hΓ]
    calc
      _ = (‖a‖ₑ^r * ‖contractionCovarianceProduct Cov H.2.val‖ₑ) *
          (M * ENNReal.ofReal K * (ENNReal.ofReal Γ ^ (q-r) * ‖a‖ₑ^(q-r))) :=
        projectedMass_factor M (‖a‖ₑ^r) (‖a‖ₑ^(q-r))
          ‖contractionCovarianceProduct Cov H.2.val‖ₑ (ENNReal.ofReal K) (ENNReal.ofReal Γ ^ (q-r))
      _ = (‖a‖ₑ^r * ‖contractionCovarianceProduct Cov H.2.val‖ₑ) * M₀ :=
        congrArg (fun u => (‖a‖ₑ^r * ‖contractionCovarianceProduct Cov H.2.val‖ₑ) *
          (M * ENNReal.ofReal K * u)) hfactor
      _ ≤ _ := mul_le_mul' hprod le_rfl
  have hMeas : Measurable (fun v : I → ℝ × ℝ => ∏ i, E i (v i)) :=
    Finset.measurable_prod _ fun i _ => (hE i).comp (measurable_pi_apply i)
  refine (lintegral_mono hBounds).trans ?_
  rw [lintegral_mul_const _ hMeas]
  change (∫⁻ v, ∏ i, E i (v i) ∂(Measure.pi (fun _ : I => volume)).restrict C) * M₀ ≤ _
  rw [show C = Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2)) from rfl, Measure.restrict_pi_pi,
    referencePlanar_lintegral_pi_prod _ _ hE]
  have hPi : (∏ i, ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (T/2), E i x) ≤
      ENNReal.ofReal (B/R)^r := by
    refine (Finset.prod_le_prod (fun l _ => hLineMass i g j hz hL hp
      (χ (jetKernelOneStepHistoryBlackEmbedding H.2.val (k l))))).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, hCard]
  exact (mul_le_mul' hPi le_rfl).trans_eq (by unfold M₀; rw [ofReal_norm]; ac_rfl)

/-- The actual Haar-restored history paired with the product of its
incoming coefficients pays exactly one variation mass per incoming
word. Removing its free Haar area gives the same line and Gram
factors as the bound on a central section. -/
theorem selectedCenteredProjectedRestoredWordTest_pair_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := c/2
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c*R →
      ∀ [Fact (0 < d*L)],
      ∀ {r q t m : ℕ} {f : Fin (r+1) → ℕ} (_hEven : ∀ i, Even (f i)) (_ht : Even t)
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
      (_hb : A.blackVertex = fun i => (pick (.inl i)).1)
      (_hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) (_hF : Measurable F)
      (M : ℝ) (_hM : ∀ y, ‖F y‖ ≤ M) (root : Fin (r+1))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation],
      let T := d*L
      let word := nativeCenteredProjectedRestoredWordTest D g j L A e u H.1.val H.2.val pick χ ψ anchor F
      let mu := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
      ‖((T : ℂ)^2)⁻¹ * ∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; mu]‖ₑ ≤
        (ENNReal.ofReal M * ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
          (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r))) *
          ∏ i, (U i).variation Set.univ := by
  obtain ⟨B, hB, hSection⟩ := selectedCenteredProjectedRestoredWordTest_centralMass_le P
  refine ⟨B,hB,?_⟩
  intro i g j D c d R hz L hL hp _ r q t m f hEven ht A e u pick χ ψ anchor hb hw H F hF
    M hM root U _ T word mu
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let V := ENNReal.ofReal M * ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
    (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r))
  let I := {i : Fin (r+1) // i ≠ root}
  let G := ReferenceUVSquareTorus T
  let Z (z : I → G) (i : Fin (r+1)) :=
    referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i,hi⟩ else 0)
  let mH := Measure.pi (fun _ : I => (volume : Measure G))
  let S (y : Y) := ∫ z, (T : ℂ)^2 * word (fun i l => y i l + Z z i) ∂mH
  let K := ContinuousLinearMap.mul ℝ ℂ
  let U' := referenceUV_coefficientProduct U
  have hU : U'.variation Set.univ ≤ ∏ i, (U i).variation Set.univ := by
    exact ((Measure.le_iff.mp (referenceUV_coefficientProduct_variation_le U)) _
      MeasurableSet.univ).trans_eq (Measure.pi_univ (fun i => (U i).variation))
  have htest (y : (Fin t ⊕ Fin 0) → ℝ × ℝ) : ‖F y‖ₑ ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM y)
  have hPin : (∫ᵛ y, word y ∂[K; mu]) = ∫ᵛ y, S y ∂[K; U'] :=
    nativeCenteredProjectedRestoredWordTest_pair_eq_pinned hEven ht D g j L hL hz A e u
      H.1.val H.1.property H.2.val pick χ ψ anchor F hF M hM root U
  have hBound (y : Y) : ‖S y‖ₑ ≤ ‖(T : ℂ)^2‖ₑ * V := by
    unfold S
    rw [integral_const_mul, enorm_mul]
    apply mul_le_mul' le_rfl
    have hCentral := nativeCenteredProjectedRestoredWordTest_pinned_eq_central hEven ht
      D g j L hL hz A e u pick χ ψ anchor H F hF M hM root y
    dsimp only at hCentral
    change (∫ z, word (fun i l => y i l + Z z i) ∂mH) = _ at hCentral
    rw [hCentral]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (hSection i g j hz hL hp A e u pick χ ψ anchor hb hw H F (ENNReal.ofReal M) htest root y)
  have hPair : ‖∫ᵛ y, word y ∂[K; mu]‖ₑ ≤
      (‖(T : ℂ)^2‖ₑ * V) * ∏ i, (U i).variation Set.univ := by
    rw [hPin]
    have h := VectorMeasure.enorm_integral_le_of_enorm_le_const (B := K)
      (μ := U') (Filter.Eventually.of_forall hBound)
    simp only [K, ContinuousLinearMap.opENorm_mul, mul_one] at h
    exact h.trans (mul_le_mul' le_rfl hU)
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  let C₀ : ℂ := (T : ℂ)^2
  have hC₀ : C₀ ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hT.ne')
  have hInv : ‖C₀⁻¹‖ₑ * ‖C₀‖ₑ = 1 := by
    rw [← enorm_mul, inv_mul_cancel₀ hC₀, enorm_one]
  change ‖C₀⁻¹ * ∫ᵛ y, word y ∂[K; mu]‖ₑ ≤ V * _
  rw [enorm_mul]
  exact (mul_le_mul' le_rfl hPair).trans_eq (by rw [← mul_assoc, ← mul_assoc, hInv, one_mul])

end TiltedIsing.Impl.Reference.Packet7R1
