-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPinnedMass
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import TiltedIsing.Impl.Reference.ContinuumTorusResidual
import TiltedIsing.Impl.RG.ReferencePlanarTorusInputWeight
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Weighted retained histories of the native ordinary shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem weightedRestoredReceivingLine_centralMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let d := c/2
      let r := ((2 : ℝ)^j)⁻¹
      let z := nativeStepRatio D g j
      ‖z‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c*r →
      ∀ (ω : ℤˣ) [Fact (0 < d*L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (d*L/2),
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
          ‖(-(Q.sqrtDisc : ℂ)/(d : ℂ)) *
            Q.positionPropagator c L j z ω (d⁻¹ • x)‖ₑ) ≤ ENNReal.ofReal (B/r) := by
  obtain ⟨B, κ, κ₀, hB, _, hκ₀, h⟩ := selectedCenteredRestoredLine_haarMass_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D Q c d r z hz L hL hp ω _ κ hκ hk
  let G (x : ℝ × ℝ) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
      ‖(-(Q.sqrtDisc : ℂ)/(d : ℂ)) * Q.positionPropagator c L j z ω (d⁻¹ • x)‖ₑ
  have hweight : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (r • x) 0) := by
    simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
    fun_prop
  have hG : Measurable G := hweight.measurable.ennreal_ofReal.mul
    (measurable_restoredReceivingLine Q c L d j z ω _)
  change (∫⁻ x in _, G x) ≤ _
  rw [← (referenceUV_squareCellLift_preserving (d*L)).lintegral_comp hG]
  simpa only [G, zero_mul, add_zero, positionPropagator, torusProbeKernel] using
    h i g ω ω hL j 0 0 κ hκ hk hz hp (by simp)

/-- The exact signed restored history on its central tree chart admits a
Steiner-weighted retained test. Each input pays its weight on the same
quotient torus, and each selected line pays its weighted absolute mass.
The Gram factor counts only the residual pairs (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem selectedOrdinaryProjectedHistory_weightedSection_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := c/2
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c*R →
      ∀ [Fact (0 < d*L)] [Fact (0 < R * (d*L))] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m : ℕ} {f : Fin (r+1) → ℕ}
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
      (hb : A.blackVertex = fun i => (pick (.inl i)).1)
      (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
      (M : ℝ) (_hM₀ : 0 ≤ M)
      (_hM : ∀ y, ‖F y‖ₑ ≤ ENNReal.ofReal M *
        referenceUV_torusSteinerWeight (R*(d*L)) κ (fun l => R • y l))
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
          (ENNReal.ofReal M * ∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)) *
            ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
            (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hLineMass⟩ := weightedRestoredReceivingLine_centralMass_le P
  refine ⟨B,κ₀,hB,hκ₀,?_⟩
  intro i g j D c d R hz L hL hp _ _ κ hκ hk r q t m f A e u pick χ ψ anchor hb hw H F M hM₀ hM root y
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
  let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0)
  let M' := ENNReal.ofReal M *
    ∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)
  have hW : Measurable W := by unfold W referenceUV_steinerEdgeWeight; fun_prop
  have hweight (v : I → ℝ × ℝ) :
      ‖F (referenceUV_wrapReanchor T anchor
        (Sum.elim (fun l => pos v (pick (.inr (.inr l)))) Fin.elim0))‖ₑ ≤
          M' * ∏ i, W (v i) := by
    let b' (i : Fin q) : Σ k, Fin (f k) ⊕ Fin 0 :=
      ⟨(pick (.inl i)).1, .inl (pick (.inl i)).2⟩
    let w' (i : Fin q) : Σ k, Fin (f k) ⊕ Fin 0 :=
      ⟨(pick (.inr (.inl i))).1, .inl (pick (.inr (.inl i))).2⟩
    have slots := planarHistory_parentLineSlots root S H.1.property
      b' w' A.blackVertex A.whiteVertex hb hw H.2
    dsimp only at slots
    choose a f' fw hblack hwhite using slots
    have hdisplacement (i : I) :
        (if fw i then (y i.val (f' i) + Z v i.val) - (y (p i) (a i) + Z v (p i))
         else (y (p i) (a i) + Z v (p i)) - (y i.val (f' i) + Z v i.val)) = v i := by
      let Fpos (k : Σ k, Fin (f k) ⊕ Fin 0) := y k.1 k.2 + Z v k.1
      have h := hδ v i
      change Fpos (b' (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i))) -
        Fpos (w' (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))) = v i at h
      rw [hblack i, hwhite i] at h
      cases hi : fw i <;> simpa only [hi, Bool.false_eq_true, ite_false, ite_true, Fpos] using h
    let out : Fin t ⊕ Fin 0 → Σ k, Fin (f k) ⊕ Fin 0 :=
      Sum.elim (fun l => ⟨(pick (.inr (.inr l))).1, .inl (pick (.inr (.inr l))).2⟩) Fin.elim0
    have hrank (i : Fin (r+1)) (hi : i ≠ root) : J.dist root root < J.dist i root := by
      rw [SimpleGraph.dist_self]
      exact hJ.pos_dist_of_ne hi
    letI : Nonempty (Fin t ⊕ Fin 0) := ⟨anchor⟩
    have h := referencePlanar_scaledWrappedTest_le_tree_of_torusInputs
      T R κ hκ root (fun i => J.dist i root) hrank p
      (renormalizedAnchorParent_decreases J hJ root) y (Z v) out a f' fw anchor F M hM₀ hM
    dsimp only at h
    simp_rw [hdisplacement] at h
    have hOut : (fun l => y (out l).1 (out l).2 + Z v (out l).1) =
        Sum.elim (fun l => pos v (pick (.inr (.inr l)))) Fin.elim0 := by
      funext l
      cases l with
      | inl l => rfl
      | inr l => exact Fin.elim0 l
    rw [hOut] at h
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (mul_nonneg hM₀
      (Finset.prod_nonneg fun _ _ => by unfold referenceUV_steinerWeight; positivity)),
      ENNReal.ofReal_mul hM₀,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerWeight; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity),
      ofReal_norm] at h'
    exact h'
  let M₀ := M' * ENNReal.ofReal K * ENNReal.ofReal ((384 / Real.pi^2)*R)^(q-r)
  have hr : S.toList.length = r := wickSpanningTrees_toList_length S H.1.property
  have hCard : Fintype.card I = r := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (finSuccAboveEquiv root).symm
  have hBounds (v : I → ℝ × ℝ) :
      ‖word (fun i l => y i l + Z v i)‖ₑ ≤ (∏ i, W (v i) * E i (v i)) * M₀ := by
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
    refine (mul_le_mul' (hweight v) (mul_le_mul' le_rfl
      (enorm_nativeReceiving_markedDensity_le D g j hL hz A e u S H.2.val (bp v) (wp v)))).trans ?_
    change (M' * ∏ i, W (v i)) * (‖a‖ₑ^q *
      (‖contractionCovarianceProduct Cov H.2.val‖ₑ * ENNReal.ofReal (K * Γ^(q-S.toList.length)))) ≤ _
    have hΓ₀ : 0 ≤ Γ := by dsimp only [Γ]; positivity [packet7Radius_pos D, Q.sqrtDisc_pos]
    have hpow : Γ^(q-S.toList.length) = Γ^(q-r) := congrArg (fun k => Γ^(q-k)) hr
    rw [hpow, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow hΓ₀]
    conv_lhs => rw [show ‖a‖ₑ^q = ‖a‖ₑ^r * ‖a‖ₑ^(q-r) by rw [← pow_add, ← hq]]
    have hfactor : ENNReal.ofReal Γ ^ (q-r) * ‖a‖ₑ^(q-r) =
        ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r) := by
      rw [← mul_pow, hΓ]
    rw [Finset.prod_mul_distrib]
    calc
      _ = (∏ i, W (v i)) *
          (‖a‖ₑ^r * ‖contractionCovarianceProduct Cov H.2.val‖ₑ) *
          (M' * ENNReal.ofReal K * (ENNReal.ofReal Γ ^ (q-r) * ‖a‖ₑ^(q-r))) := by ac_rfl
      _ ≤ _ := by
        rw [hfactor]
        exact mul_le_mul' (mul_le_mul' le_rfl hprod) le_rfl
  have hWE (i : I) : Measurable (fun x => W x * E i x) := hW.mul (hE i)
  have hMeas : Measurable (fun v : I → ℝ × ℝ => ∏ i, W (v i) * E i (v i)) :=
    Finset.measurable_prod _ fun i _ => (hWE i).comp (measurable_pi_apply i)
  refine (lintegral_mono hBounds).trans ?_
  rw [lintegral_mul_const _ hMeas]
  change (∫⁻ v, ∏ i, W (v i) * E i (v i) ∂(Measure.pi (fun _ : I => volume)).restrict C) * M₀ ≤ _
  rw [show C = Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2)) from rfl, Measure.restrict_pi_pi,
    referencePlanar_lintegral_pi_prod _ _ hWE]
  have hPi : (∏ i, ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (T/2), W x * E i x) ≤
      ENNReal.ofReal (B/R)^r := by
    refine (Finset.prod_le_prod (fun l _ => hLineMass i g j hz hL hp
      (χ (jetKernelOneStepHistoryBlackEmbedding H.2.val (k l))) κ hκ hk)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, hCard]
  exact (mul_le_mul' hPi le_rfl).trans_eq (by dsimp only [M₀, M']; rw [ofReal_norm]; ac_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
