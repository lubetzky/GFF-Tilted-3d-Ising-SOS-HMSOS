-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNoncentralPlacedHistory
import all TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.PlanePrescribedLineMass
import Mathlib.Tactic

/-! # Absolute plane history mass at the actual window ratio -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The absolute plane density with the retained positions left in their
original chart has the same weighted tree budget as its reanchored row. -/
theorem selectedWindowPlanarPlacedHistory_densityMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (zIn : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖zIn‖ < 1/4 → ∀ (L κ : ℝ), 1 ≤ R*L → 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
        (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
        (hb : A.blackVertex = fun i => (pick (.inl i)).1)
        (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin q → Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
          let Win (i : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation
          let d (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
          let e (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
          let n := H.1.val.toList.length
          let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
            (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
          let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
            (∑ h, (e (contractionResidualWhite H.2.val h)).length)
          let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
          let X := Fin n → ℝ × ℝ
          let Ω := (Fin t ⊕ Fin m) → ℝ × ℝ
          let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
          let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
          let u (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
          let v (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
          let out (p : Y × X) : Ω := Sum.elim (fun h => pos p (pick (.inr (.inr h))))
            (fun l => placed p (keepSource l).1 (.inr (keepSource l).2))
          let μ := Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ))
          let density (p : Y × X) := factor * nativePositionHistoryDensity A
            (nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (u p) (v p) d e) H.1.val H.2.val
          (∫⁻ p, ‖density p‖ₑ * referencePlanar_steinerWeight κ (R • out p)
            ∂(referenceUV_coefficientProduct U).variation.prod μ) ≤
            (∏ i, Win i) * (‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
              ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)) := by
  classical
  obtain ⟨B, δ, hB, hδ, hLine⟩ := selectedWindowPlacedLine_windingEnvelope P
  obtain ⟨J, hJ, hMass⟩ := weightedShellMass_of_decay hδ
  refine ⟨B*J, δ/4, mul_pos hB hJ, by positivity, ?_⟩
  intro i zIn j D R hz L κ hrL hκ hcap r q t m f src A pick hb hw H root χ ψ dirs hdirs hSlots
    keepSource anchor U _ factor Win d e n ks kr Y X Ω placed pos u v out μ density
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let τ := referenceUV_coefficientProduct U
  let Wout (p : Y × X) := referencePlanar_steinerWeight κ (R • out p)
  let Weight (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    referencePlanar_steinerWeight κ (R • y)
  let C := ‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal ((B*J)*R^(ks h)/R)) *
    ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)
  have hMeasPlaced : Measurable placed := nativePositionHistoryPlacement_measurable A pick H root
  have hPos (l : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p l) :=
    (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp
      ((measurable_pi_apply l.1).comp hMeasPlaced)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hPos (pick (.inr (.inr l)))
    | inr l =>
        let a := keepSource l
        exact (measurable_pi_apply (.inr a.2 : Fin (f a.1) ⊕ Fin (src a.1))).comp
          ((measurable_pi_apply a.1).comp hMeasPlaced)
  have hUV : Measurable (fun p : Y × X => (u p, v p)) :=
    (Measurable.of_eval fun l => hPos (pick (.inl l))).prodMk
      (Measurable.of_eval fun l => hPos (pick (.inr (.inl l))))
  let Cov (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) : Matrix (Fin q) (Fin q) ℂ :=
    nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ p.1 p.2 d e
  have hCov : Measurable Cov := measurable_nativeSquarePlanarPlacementCovarianceAtRatio
    D j (z := zIn) (hz.trans (by norm_num)) χ ψ d e
  have hDens : Measurable (fun Q : Matrix (Fin q) (Fin q) ℂ =>
      nativePositionHistoryDensity A Q H.1.val H.2.val) :=
    (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).measurable
  have hRaw : Measurable (fun p : Y × X => nativePositionHistoryDensity A
      (Cov (u p,v p)) H.1.val H.2.val) := hDens.comp (hCov.comp hUV)
  have hDensity : Measurable density := measurable_const.mul hRaw
  have hWout : Measurable Wout :=
    (referencePlanar_steinerWeight_measurable κ).comp
      (Measurable.of_eval fun l => ((measurable_pi_apply l).comp hOut).const_smul R)
  have hWeight (i : Fin (r+1)) : Measurable (Weight i) := by
    let := hSlots i
    exact (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hR : 0 < R := by dsimp [R]; positivity
  let Bd := ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)
  let line (h : Fin n) (x : ℝ × ℝ) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0) *
      ENNReal.ofReal (B*R^(1+ks h)*Real.exp (-δ*Real.sqrt (R*‖x‖)))
  have hLineMeas (h : Fin n) : Measurable (line h) := by
    dsimp only [line, referenceUV_steinerEdgeWeight, dist_zero_right]
    fun_prop
  have hInt (h : Fin n) : (∫⁻ x, line h x) ≤ ENNReal.ofReal ((B*J)*R^(ks h)/R) := by
    have hh := hMass hR (show 0 ≤ B*R^(1+ks h) by positivity) hκ hcap hR.le le_rfl
      (fun x => ENNReal.ofReal (B*R^(1+ks h)*Real.exp (-δ*Real.sqrt (R*‖x‖))))
      (fun _ => le_rfl)
    refine hh.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [pow_add, pow_one]
    field_simp [hR.ne']
  have hSection (y : Y) :
      (∫⁻ x, ‖density (y,x)‖ₑ * Wout (y,x) ∂μ) ≤ (∏ i, Weight i (y i)) * C := by
    as_aux_lemma =>
      let M := ((∏ i, Weight i (y i)) * ‖factor‖ₑ) * Bd
      have hPoint (x : X) : ‖density (y,x)‖ₑ * Wout (y,x) ≤ M * ∏ h, line h (x h) := by
        have hg := nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ
          hR hκ hSlots y x
        let Q := nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (u (y,x)) (v (y,x)) d e
        let Bk := jetKernelOneStepHistoryBlackEmbedding H.2.val
        let Wk := jetKernelOneStepHistoryWhiteEmbedding H.2.val
        have hNorm (h : Fin n) : ‖Q (Bk h) (Wk h)‖ₑ ≤
            ENNReal.ofReal (B*R^(1+ks h)*Real.exp (-δ*Real.sqrt (R*‖x h‖))) := by
          rw [← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          have he := hLine i zIn j (hz.le.trans (by norm_num)) L hrL χ ψ (u (y,x)) (v (y,x)) d e
            (Bk h) (Wk h) (Nat.add_le_add (hdirs _ _) (hdirs _ _))
          exact (hg.1 h) ▸ he.1
        have hProd : ‖contractionCovarianceProduct Q H.2.val‖ₑ =
            ∏ h : Fin n, ‖Q (Bk h) (Wk h)‖ₑ := by
          rw [← ofReal_norm, jetKernelOneStep_history_covariance_prod, norm_prod,
            ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
          simp only [ofReal_norm, Bk, Wk] <;> rfl
        have hDensBound : ‖nativePositionHistoryDensity A Q H.1.val H.2.val‖ₑ ≤
            ‖contractionCovarianceProduct Q H.2.val‖ₑ * Bd :=
          enorm_selectedWindowPlaneHistoryDensity_le P i j zIn hz A χ ψ
            (u (y,x)) (v (y,x)) d e (fun _ => hdirs _ _) (fun _ => hdirs _ _) H.1.val
            H.1.property H.2.val
        change ‖factor * nativePositionHistoryDensity A Q H.1.val H.2.val‖ₑ * _ ≤ _
        rw [enorm_mul]
        refine (mul_le_mul' (mul_le_mul' le_rfl hDensBound) hg.2).trans ?_
        change (‖factor‖ₑ * (‖contractionCovarianceProduct Q H.2.val‖ₑ * Bd)) * _ ≤ _
        rw [hProd]
        refine (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul'
          (Finset.prod_le_prod fun h _ => hNorm h) le_rfl)) le_rfl).trans_eq ?_
        let E := ∏ h : Fin n, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0)
        let F := ∏ h : Fin n, ENNReal.ofReal (B*R^(1+ks h)*Real.exp (-δ*Real.sqrt (R*‖x h‖)))
        let V := ∏ k, Weight k (y k)
        simp only [line, Finset.prod_mul_distrib, M]
        change (‖factor‖ₑ * (F * Bd)) * (V * E) = ((V * ‖factor‖ₑ) * Bd) * (E * F)
        ac_rfl
      refine (lintegral_mono hPoint).trans ?_
      rw [lintegral_const_mul' _ _ (by
        dsimp only [M, Bd, Weight]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
          enorm_ne_top) ENNReal.ofReal_ne_top)]
      rw [show (∫⁻ x, ∏ h, line h (x h) ∂μ) = ∏ h, ∫⁻ x, line h x from
        referencePlanar_lintegral_pi_prod _ _ hLineMeas]
      exact (mul_le_mul' le_rfl (Finset.prod_le_prod fun h _ => hInt h)).trans_eq (by dsimp only [M, C, Bd]; ac_rfl)
  change (∫⁻ p, ‖density p‖ₑ * Wout p ∂τ.variation.prod μ) ≤ _
  calc
    _ ≤ ∫⁻ p, ‖density p‖ₑ * Wout p ∂(Measure.pi fun i => (U i).variation).prod μ :=
      lintegral_mono' (Measure.prod_mono (referenceUV_coefficientProduct_variation_le U) le_rfl) le_rfl
    _ ≤ ∫⁻ y, (∏ i, Weight i (y i)) * C ∂(Measure.pi fun i => (U i).variation) := by
      have hMeas : Measurable (fun p => ‖density p‖ₑ * Wout p) := hDensity.enorm.mul hWout
      rw [lintegral_prod _ hMeas.aemeasurable]
      exact lintegral_mono hSection
    _ = _ := by
      have hMeas : Measurable (fun y : Y => ∏ i, Weight i (y i)) :=
        Finset.measurable_prod _ fun i _ => (hWeight i).comp (measurable_pi_apply i)
      rw [lintegral_mul_const _ hMeas, lintegral_pi_mul _ _ hWeight]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
