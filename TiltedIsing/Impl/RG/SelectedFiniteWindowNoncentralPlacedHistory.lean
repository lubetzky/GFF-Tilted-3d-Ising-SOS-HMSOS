-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNoncentralJetTree
public import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import all TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryHistoryMoment
import TiltedIsing.Impl.Reference.PlanePrescribedLineMass
import Mathlib.Tactic

/-! # The omitted plane history row at the window ratio -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1

/-- The plane density has the same absolute residual budget as the
torus density, by convergence at a constant incoming ratio. -/
theorem enorm_selectedWindowPlaneHistoryDensity_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1/4)
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n))
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (hD : ∀ l, (d l).length ≤ 2) (hE : ∀ k, (e k).length ≤ 2)
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees (V := V))
    (H : ContractionHistory q S.toList.length) :
    let D := packet7C3SelectedChart P i
    let R := ((2 : ℝ)^j)⁻¹
    let C := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v d e
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖nativePositionHistoryDensity A C S H‖ₑ ≤ ‖contractionCovarianceProduct C H‖ₑ *
      ENNReal.ofReal (((384/Real.pi^2)*R)^(q-S.toList.length)*(2*R)^k) := by
  intro D R C k
  let M (L : ℝ) := torusCovarianceAtRatio D z j L χ ψ u v d e
  let B := ((384/Real.pi^2)*R)^(q-S.toList.length)*(2*R)^k
  have hM : Tendsto M atTop (𝓝 C) :=
    selectedTorusWickMatrix_tendsto_of_moving_ratio P i j (fun _ => z) z
      tendsto_const_nhds hz χ ψ u v d e hD hE
  have hDensity := ((continuous_nativePositionHistoryDensity A S hS H).tendsto C).comp hM
  have hProd : Continuous (fun N : Matrix (Fin q) (Fin q) ℂ => contractionCovarianceProduct N H) := by
    simp_rw [jetKernelOneStep_history_covariance_prod]
    exact continuous_finsetProd _ fun _ _ => (continuous_apply _).comp (continuous_apply _)
  have hLim := ((hProd.tendsto C).comp hM).norm.mul_const B
  have hBound : ‖nativePositionHistoryDensity A C S H‖ ≤ ‖contractionCovarianceProduct C H‖ * B := by
    apply le_of_tendsto_of_tendsto hDensity.norm hLim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact norm_torusHistoryDensity_le_atRatio D z j hL (hz.le.trans (by norm_num)) A χ ψ u v d e S H
  simpa only [B, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal hBound

/-- The signed planar coefficient on the omitted translation domain
pays a single noncentral line uniformly in the active shell. The
bound retains the actual incoming coefficient measures and field jets. -/
theorem selectedWindowNoncentralPlacedHistory_weightedMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a κ₀ : ℝ, 0 < C ∧ 0 < a ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (zIn : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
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
          (∀ i, Win i < ⊤) →
          let d (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
          let e (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
          let n := H.1.val.toList.length
          let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
          let X := Fin n → ℝ × ℝ
          let Ω := (Fin t ⊕ Fin m) → ℝ × ℝ
          let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
          let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
          let u (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
          let v (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
          let out (p : Y × X) : Ω := Sum.elim (fun h => pos p (pick (.inr (.inr h))))
            (fun l => placed p (keepSource l).1 (.inr (keepSource l).2))
          let keep (p : Y × X) := referenceUV_reanchor anchor (out p)
          let μ := Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ))
          let central := Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℝ × ℝ) (σ*L/2)
          let density (p : Y × X) := factor * nativePositionHistoryDensity A
            (nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (u p) (v p) d e) H.1.val H.2.val
          let ν := pinnedHistoryPushforward (referenceUV_coefficientProduct U) (μ.restrict centralᶜ) density keep
          let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
            (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
          let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
            (∑ h, (e (contractionResidualWhite H.2.val h)).length)
          let tail := ∑ l : Fin n, ∏ h : Fin n, if h = l then
            ENNReal.ofReal (C*R^(1+ks h)/R^2*Real.exp (-a*Real.sqrt (R*(σ*L/2))))
            else ENNReal.ofReal (C*R^(1+ks h)/R^2)
          IsFiniteMeasure ν.variation ∧
          (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂ν.variation) ≤
            (∏ i, Win i) * (‖factor‖ₑ * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr) * tail) := by
  classical
  obtain ⟨C, a, κ₀, hC, ha, hκ₀, hTail⟩ := selectedWindowPlanarTree_noncentralJetMass_le P
  refine ⟨C, a, κ₀, hC, ha, hκ₀, ?_⟩
  intro i zIn j D R σ hz L κ hrL hκ hcap r q t m f src A pick hb hw H root χ ψ dirs hDirs hSlots
    keepSource anchor U _ factor Win hWin d e n Y X Ω placed pos u v out keep μ central density ν ks kr tail
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let Wout (z : Ω) := referencePlanar_steinerWeight κ (R • z)
  let Weight (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    referencePlanar_steinerWeight κ (R • y)
  let Bk (l : Fin n) := jetKernelOneStepHistoryBlackEmbedding H.2.val l
  let Wk (l : Fin n) := jetKernelOneStepHistoryWhiteEmbedding H.2.val l
  let Res := ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)
  let line (l : Fin n) (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0) *
    ‖nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (fun _ => 0) (fun _ => x) d e (Bk l) (Wk l)‖ₑ
  let K := ‖factor‖ₑ*Res*tail
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have htail : (∫⁻ x in centralᶜ, ∏ l, line l (x l) ∂μ) ≤ tail :=
    hTail i zIn j (hz.le.trans (by norm_num)) L κ hrL hκ hcap χ ψ d e Bk Wk
      (fun l => Nat.add_le_add (hDirs _ _) (hDirs _ _))
  have hMeas : Measurable density ∧ Measurable keep := by
    as_aux_lemma =>
      have hPlaced := nativePositionHistoryPlacement_measurable A pick H root (src := src)
      have hPos (l : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p l) :=
        (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp
          ((measurable_pi_apply l.1).comp hPlaced)
      have hOutMeas : Measurable out := by
        apply Measurable.of_eval
        intro l
        cases l with
        | inl l => exact hPos (pick (.inr (.inr l)))
        | inr l =>
          let a := keepSource l
          exact (measurable_pi_apply (.inr a.2 : Fin (f a.1) ⊕ Fin (src a.1))).comp
            ((measurable_pi_apply a.1).comp hPlaced)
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
      exact ⟨measurable_const.mul hRaw, (referenceUV_reanchor_measurable anchor).comp hOutMeas⟩
  have hWout : Measurable Wout := (referencePlanar_steinerWeight_measurable κ).comp
    (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hWeight (i : Fin (r+1)) : Measurable (Weight i) := by
    letI := hSlots i
    exact (referencePlanar_steinerWeight_measurable κ).comp
      (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hOut (z : Ω) : 1 ≤ Wout z := by
    exact referencePlanar_steinerWeight_one_le κ hκ (R • z)
  have hK : K < ⊤ := by
    dsimp only [K, Res, tail]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) ?_
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.prod_lt_top fun _ _ => by
      split <;> exact ENNReal.ofReal_lt_top
  refine pinnedHistoryPushforward_finiteMass_of_section U (μ.restrict centralᶜ) density hMeas.1 keep
    hMeas.2 Wout hWout hOut Weight hWeight hWin K hK ?_
  intro y
  have hPoint (x : X) :
      ‖density (y,x)‖ₑ*Wout (keep (y,x)) ≤
        ((∏ i, Weight i (y i))*‖factor‖ₑ*Res) * ∏ l, line l (x l) := by
    as_aux_lemma =>
      have hGeom := nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor
        R κ hR hκ hSlots y x
      have hW : Wout (keep (y,x)) ≤ (∏ i, Weight i (y i)) *
          ∏ l, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x l) 0) := by
        have hr : R • keep (y,x) = referenceUV_reanchor anchor (R • out (y,x)) := by
          funext l
          exact smul_sub R _ _
        change referencePlanar_steinerWeight κ (R • keep (y,x)) ≤ _
        rw [hr]
        exact (nativePositionPlanarSteinerWeight_reanchor_le κ hκ anchor _).trans hGeom.2
      let Q := nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (u (y,x)) (v (y,x)) d e
      have hCov (l : Fin n) : Q (Bk l) (Wk l) =
          nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (fun _ => 0) (fun _ => x l) d e (Bk l) (Wk l) := by
        have he : v (y,x) (Wk l) - u (y,x) (Bk l) = x l := hGeom.1 l
        simp only [Q, nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, he, sub_zero]
      change ‖factor * nativePositionHistoryDensity A Q H.1.val H.2.val‖ₑ * _ ≤ _
      rw [enorm_mul]
      have hDens : ‖nativePositionHistoryDensity A Q H.1.val H.2.val‖ₑ ≤
          ‖contractionCovarianceProduct Q H.2.val‖ₑ * Res :=
        enorm_selectedWindowPlaneHistoryDensity_le P i j zIn hz A χ ψ (u (y,x)) (v (y,x))
          d e (fun _ => hDirs _ _) (fun _ => hDirs _ _) H.1.val H.1.property H.2.val
      refine (mul_le_mul' (mul_le_mul' le_rfl hDens) hW).trans_eq ?_
      change (‖factor‖ₑ * (‖contractionCovarianceProduct Q H.2.val‖ₑ * Res)) * _ = _
      have hProd : ‖contractionCovarianceProduct Q H.2.val‖ₑ = ∏ l : Fin n, ‖Q (Bk l) (Wk l)‖ₑ := by
        rw [← ofReal_norm, jetKernelOneStep_history_covariance_prod, norm_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
        simp only [ofReal_norm, Bk, Wk] <;> rfl
      rw [hProd]
      simp_rw [hCov]
      dsimp only [line]
      rw [Finset.prod_mul_distrib]
      ac_rfl
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_const_mul']
  · exact (mul_le_mul' le_rfl htail).trans_eq (by dsimp only [K]; ac_rfl)
  · exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) enorm_ne_top)
      ENNReal.ofReal_ne_top

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
