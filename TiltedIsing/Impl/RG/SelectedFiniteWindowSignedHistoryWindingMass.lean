-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowHistoryWindingSplit
import TiltedIsing.Impl.RG.SelectedFiniteWindowCentralPlacedHistory
import TiltedIsing.Impl.RG.SelectedFiniteWindowNoncentralPlacedHistory
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanarDensityMass
import all TiltedIsing.Impl.Reference.PositionPlacedHistoryVariation
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOccurrenceTest
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
import TiltedIsing.Impl.Reference.PlanePrescribedLineMass
import all TiltedIsing.Impl.RG.WardSignedHistoryWindingMass
import Mathlib.Tactic

/-! # Signed variation of the placed history at the window ratio -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Weak51.WardMerger
open Packet7R1 GMT20Parameters

private theorem windowTorusDensity_integrable
    (D : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ) (j : ℕ) {q : ℕ}
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (u v : Y → Fin q → ℝ × ℝ) (hu : Measurable u) (hv : Measurable v)
    (F : Matrix (Fin q) (Fin q) ℂ → ℂ) (hF : Continuous F) :
    Integrable (fun y => F (torusCovarianceAtRatio D z j L χ ψ (u y) (v y) d e)) μ := by
  let Cov (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    torusCovarianceAtRatio D z j L χ ψ x.1 x.2 d e
  obtain ⟨hc, K, hK, hMem⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded D L z j χ ψ d e
  change Continuous Cov at hc
  change ∀ x, Cov x ∈ K at hMem
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hMeas : Measurable ((F ∘ Cov) ∘ (fun y => (u y, v y))) :=
    (hF.comp hc).measurable.comp (hu.prodMk hv)
  exact Integrable.of_bound hMeas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun y => hC _ (hMem (u y,v y)))

private theorem windowHistoryPlacement_measurable
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (keepSource : Fin m → Σ i, Fin (src i)) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
    let u (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
    let v (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
    let out (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ := Sum.elim
      (fun h => pos p (pick (.inr (.inr h))))
      (fun h => placed p (keepSource h).1 (.inr (keepSource h).2))
    Measurable u ∧ Measurable v ∧ Measurable out := by
  intro Y X placed pos u v out
  have hPlaced : Measurable placed := nativePositionHistoryPlacement_measurable A pick H root
  have hPos (l : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p l) :=
    (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp
      ((measurable_pi_apply l.1).comp hPlaced)
  refine ⟨Measurable.of_eval fun h => hPos (pick (.inl h)),
    Measurable.of_eval fun h => hPos (pick (.inr (.inl h))), ?_⟩
  apply Measurable.of_eval
  rintro (h | h)
  · exact hPos (pick (.inr (.inr h)))
  · let l := keepSource h
    exact (measurable_pi_apply (.inr l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp
      ((measurable_pi_apply l.1).comp hPlaced)

private theorem windowHistoryDensity_measurable
    (D : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ) (j : ℕ) {q : ℕ}
    [Fact (0 < packet7InitialRadius D / 2 * L)] (hz : ‖z‖ < 1)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    {Y : Type*} [MeasurableSpace Y] (u v : Y → Fin q → ℝ × ℝ)
    (hu : Measurable u) (hv : Measurable v)
    (F : Matrix (Fin q) (Fin q) ℂ → ℂ) (hF : Continuous F) :
    Measurable (fun y => F (torusCovarianceAtRatio D z j L χ ψ (u y) (v y) d e)) ∧
    Measurable (fun y => F (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (u y) (v y) d e)) := by
  let Cov (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    torusCovarianceAtRatio D z j L χ ψ x.1 x.2 d e
  have hCov : Continuous Cov :=
    (selectedTorusGeometryAtRatio_covariance_continuous_bounded D L z j χ ψ d e).1
  let CovP (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ x.1 x.2 d e
  have hP : Measurable CovP :=
    measurable_nativeSquarePlanarPlacementCovarianceAtRatio D j (z := z) hz χ ψ d e
  have hUV : Measurable (fun y => (u y, v y)) := hu.prodMk hv
  have hTor : Measurable (fun y => F (Cov (u y,v y))) := (hF.comp hCov).measurable.comp hUV
  have hPlane : Measurable (fun y => F (CovP (u y,v y))) :=
    hF.measurable.comp (hP.comp hUV)
  exact ⟨hTor, hPlane⟩

/-- The signed torus and plane history rows have a common quantitative
variation bound. The polynomial prefactor counts the tree lines that
can carry the defect and the remaining wrap and determinant costs. -/
theorem selectedWindowPlacedHistory_signedRow_windingMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B C a c κ₀ : ℝ, 0 < B ∧ 0 < C ∧ 0 < a ∧ a ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (zIn : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖zIn‖ < 1/4 → ∀ (L κ : ℝ), 1 ≤ R*L → 0 ≤ κ → κ ≤ κ₀ →
        ∀ [Fact (0 < σ*L)] [Fact (0 < R*(σ*L))]
        {r m degree : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin K.pairs → Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin K.degree ⊕ Fin m)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
        let n := H.1.val.toList.length
        K.pairs - n ≤ degree →
        let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
        let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
        let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
          (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
        let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
          ∑ h, (e (contractionResidualWhite H.2.val h)).length
        let Win (i : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight (κ+a) (R • y) ∂(U i).variation
        (∀ i, Win i < ⊤) →
        let tor := nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D zIn j L)
          K.occurrences K.pick H root χ ψ dirs keepSource anchor U factor
        let pla := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j zIn)
          K.occurrences K.pick H root χ ψ dirs keepSource anchor U factor
        ENNReal.ofReal ((4/5 : ℝ)^degree) *
          (∫⁻ z, referenceUV_torusSteinerWeight (R*(σ*L)) κ (R • z) ∂(tor-pla).variation) ≤
          ENNReal.ofReal (((2 : ℝ)*r+C)*Real.exp (-c*Real.sqrt (R*L))) *
            ((∏ i, Win i) * ‖factor‖ₑ * ENNReal.ofReal
              (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr) *
              ∏ h, ENNReal.ofReal (B*R^(1+ks h)/R^2)) := by
  classical
  obtain ⟨BC, aC, cC, kC, hBC, haC, haCap, hcC, hkC, hCentral⟩ :=
    selectedWindowCentralPlacedHistory_windingMass_le P (2*ηmax) (by positivity)
  obtain ⟨BP, kP, hBP, hkP, hPlane⟩ := selectedWindowPlanarPlacedHistory_densityMass_le P
  obtain ⟨BN, aN, kN, hBN, haN, hkN, hNoncentral⟩ :=
    selectedWindowNoncentralPlacedHistory_weightedMass_le P
  let σ₀ := s.val / (4*(1+b*s.val))
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; positivity [s.property, P.hb]
  let a := aC/2
  let reserve := min a (kP/2)
  have ha : 0 < a := half_pos haC
  have hres : 0 < reserve := lt_min ha (half_pos hkP)
  let κ₀ := min (min kC (kP/2)) kN
  let B := max BC (max BP BN)
  let c := min cC (min (2*reserve*Real.sqrt (σ₀/4)) (aN*Real.sqrt (σ₀/2)))
  refine ⟨B, BC+4, a, c, κ₀, hBC.trans_le (le_max_left _ _), by positivity, ha, (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using haCap),
    lt_min hcC (lt_min (by positivity) (by positivity)),
    lt_min (lt_min hkC (half_pos hkP)) hkN, ?_⟩
  intro i zIn j D R σ hz L κ hrL hκ hcap _ _ r m degree f src β K H root χ ψ dirs hDirs hSlots
    keepSource anchor U _ factor n hDegree d e ks kr Win hWin tor pla
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hσ : σ₀ ≤ σ := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have hσpos : 0 < σ := hσ₀.trans_le hσ
  let κ' := κ+reserve
  have hκ' : 0 ≤ κ' := by positivity
  have hκres : κ ≤ κ' := le_add_of_nonneg_right hres.le
  have hκ'a : κ' ≤ κ+a := add_le_add_right (min_le_left _ _) _
  have hκ'P : κ' ≤ kP := by
    have h₁ := hcap.trans ((min_le_left _ _).trans (min_le_right _ _) : κ₀ ≤ kP/2)
    have h₂ : reserve ≤ kP/2 := min_le_right _ _
    dsimp only [κ']
    linarith
  let A := K.occurrences
  let pick := K.pick
  have hb : A.blackVertex = fun h => (pick (.inl h)).1 := rfl
  have hw : A.whiteVertex = fun h => (pick (.inr (.inl h))).1 := rfl
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin n → ℝ × ℝ
  let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
  let u (p : Y × X) (h : Fin K.pairs) := pos p (pick (.inl h))
  let v (p : Y × X) (h : Fin K.pairs) := pos p (pick (.inr (.inl h)))
  let out (p : Y × X) : (Fin K.degree ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun h => pos p (pick (.inr (.inr h))))
      (fun l => placed p (keepSource l).1 (.inr (keepSource l).2))
  let torDensity (p : Y × X) := factor * nativePositionHistoryDensity A
    (torusCovarianceAtRatio D zIn j L χ ψ (u p) (v p) d e) H.1.val H.2.val
  let plaDensity (p : Y × X) := factor * nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (u p) (v p) d e) H.1.val H.2.val
  let μ := referenceUV_coefficientProduct U
  letI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  letI : Nonempty (Fin K.degree ⊕ Fin m) := ⟨anchor⟩
  let ν := Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ))
  let S := Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℝ × ℝ) (σ*L/2)
  let res := ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr)
  let lines (M : ℝ) := ∏ h : Fin n, ENNReal.ofReal (M*R^(1+ks h)/R^2)
  let mass := (∏ i, Win i) * ‖factor‖ₑ * res * lines B
  let wind := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  let Q := ENNReal.ofReal ((4/5 : ℝ)^degree)
  have hQ : Q ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num))
  have hLengths : n = r := wickSpanningTrees_toList_length H.1.val H.1.property
  have hInputs (γ : ℝ) (hγ : γ ≤ κ+a) (i : Fin (r+1)) :
      (∫⁻ y, referencePlanar_steinerWeight γ (R • y) ∂(U i).variation) ≤ Win i := by
    letI := hSlots i
    exact lintegral_mono fun _ => referencePlanar_steinerWeight_mono_parameter _ _ hγ _
  have hLines (M : ℝ) (hM : M ≤ B) : lines M ≤ lines B := by
    apply Finset.prod_le_prod
    intro h _
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (pow_nonneg hR.le _)) (sq_nonneg R))
  have hDecay (z v : ℝ) (hz : 0 ≤ z) (hv : 0 ≤ v) (hc : c ≤ z*Real.sqrt (σ₀*v)) :
      ENNReal.ofReal (Real.exp (-z*Real.sqrt (R*(σ*L*v)))) ≤ wind := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h₁ : c ≤ z*Real.sqrt (σ*v) := hc.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hσ hv)) hz)
    rw [show R*(σ*L*v) = (σ*v)*(R*L) by ring, Real.sqrt_mul (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (R*L))]
  let planeInt := ∫⁻ p, ‖plaDensity p‖ₑ * referencePlanar_steinerWeight κ' (R • out p)
    ∂μ.variation.prod ν
  have hPlaneBudget : planeInt ≤ mass := by
    as_aux_lemma =>
      have hB : BP ≤ B := (le_max_left BP BN).trans (le_max_right _ _)
      have hP : (∏ h : Fin n, ENNReal.ofReal (BP*R^(ks h)/R)) = lines BP := by
        apply Finset.prod_congr rfl
        intro h _
        change ENNReal.ofReal (BP*R^(ks h)/R) = ENNReal.ofReal (BP*R^(1+ks h)/R^2)
        congr 1
        rw [pow_add R 1 (ks h), pow_one]
        field_simp [hR.ne']
      have hPlaneMass := hPlane i zIn j hz L κ' hrL hκ' hκ'P A pick hb hw H root χ ψ dirs hDirs hSlots
        keepSource anchor U factor
      let wi (l : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ' (R • y) ∂(U l).variation
      change planeInt ≤ (∏ l, wi l) * (‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (BP*R^(ks h)/R)) * res) at hPlaneMass
      have hProd : (∏ l, wi l) ≤ ∏ l, Win l := by
        refine Finset.prod_le_prod (s := Finset.univ) (f := wi) (g := Win) ?_
        intro l _
        exact hInputs κ' hκ'a l

      have hLines' : lines BP ≤ lines B := hLines BP hB
      have hBdg := @ward_planeBudget_le planeInt (∏ l, wi l) (∏ l, Win l)
        ‖factor‖ₑ (∏ h : Fin n, ENNReal.ofReal (BP*R^(ks h)/R)) (lines BP) (lines B) res
        hPlaneMass hProd hP hLines'
      change planeInt ≤ (∏ l, Win l) * ‖factor‖ₑ * res * lines B
      exact hBdg
  have hPlacedMeas : Measurable u ∧ Measurable v ∧ Measurable out :=
    windowHistoryPlacement_measurable A pick H root keepSource
  obtain ⟨hu, hv, hOut⟩ := hPlacedMeas
  let dens (Q : Matrix (Fin K.pairs) (Fin K.pairs) ℂ) :=
    factor * nativePositionHistoryDensity A Q H.1.val H.2.val
  have hDens : Continuous dens := continuous_const.mul
    (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val)
  have hMeas : Measurable torDensity ∧ Measurable plaDensity :=
    windowHistoryDensity_measurable D L zIn j (hz.trans (by norm_num))
      χ ψ d e u v hu hv dens hDens
  obtain ⟨hTorM, hPlaM⟩ := hMeas
  have hTorI : Integrable torDensity (μ.variation.prod (ν.restrict S)) := by
    letI : Fact (0 < σ*L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    letI : ∀ _ : Fin n, IsFiniteMeasure
        ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (σ*L/2))) :=
      fun _ => isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
    letI : IsFiniteMeasure (ν.restrict S) := by
      dsimp only [ν, S]
      rw [Measure.restrict_pi_pi]
      infer_instance
    exact windowTorusDensity_integrable D L zIn j χ ψ d e
      (μ.variation.prod (ν.restrict S)) u v hu hv dens hDens
  have hPlaI : Integrable plaDensity (μ.variation.prod ν) := by
    as_aux_lemma =>
      refine ⟨hPlaM.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
      refine (lintegral_mono (fun p => ?_)).trans_lt (hPlaneBudget.trans_lt ?_)
      · exact le_mul_of_one_le_right' (referencePlanar_steinerWeight_one_le κ' hκ' _)
      · exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => hWin i)
            enorm_lt_top) ENNReal.ofReal_lt_top) (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
  let centralInt := ∫⁻ p, ‖torDensity p-plaDensity p‖ₑ *
      referenceUV_torusSteinerWeight (R*(σ*L)) κ (R • referenceUV_wrapReanchor (σ*L) anchor (out p))
    ∂μ.variation.prod (ν.restrict S)
  let outerInt := ∫⁻ z, referencePlanar_steinerWeight κ (R • z)
    ∂(pinnedHistoryPushforward μ (ν.restrict Sᶜ) plaDensity
      (fun p => referenceUV_reanchor anchor (out p))).variation
  let wrap := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(σ*L/4))))
  have hCentralBudget : Q*centralInt ≤ ENNReal.ofReal ((r : ℝ)+BC)*wind*mass := by
    have h := hCentral i zIn j hz L κ hrL hκ
      (hcap.trans ((min_le_left _ _).trans (min_le_left _ _))) K H root χ ψ dirs hDirs hSlots
      keepSource anchor U factor hDegree
    refine h.trans ?_
    change (∏ i, Win i) * (‖factor‖ₑ * ENNReal.ofReal
      ((((n : ℝ)+BC)*Real.exp (-cC*Real.sqrt (R*L))) *
        (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr)) * lines BC) ≤ _
    have hExp : ENNReal.ofReal (Real.exp (-cC*Real.sqrt (R*L))) ≤ wind :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _)))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hLengths]
    have hRes : ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r) * (2*R)^kr) = res := by
      dsimp only [res]
      rw [hLengths]
    rw [hRes]
    calc
      _ ≤ (∏ i, Win i) * (‖factor‖ₑ * (ENNReal.ofReal ((r : ℝ)+BC)*wind*res) * lines B) :=
        mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl hExp) le_rfl)) (hLines BC (le_max_left _ _)))
      _ = _ := by dsimp only [mass]; ac_rfl
  have hWrap : wrap ≤ wind := by
    have hC : c ≤ 2*reserve*Real.sqrt (σ₀/4) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h := hDecay (2*reserve) (1/4) (by positivity) (by norm_num)
      (by rwa [show σ₀*(1/4) = σ₀/4 by ring])
    have hκdiff : κ'-κ = reserve := by dsimp only [κ']; ring
    simpa only [wrap, hκdiff, show σ*L*(1/4) = σ*L/4 by ring, neg_mul] using h
  have hOuterBudget : outerInt ≤ ENNReal.ofReal (r : ℝ)*wind*mass := by
    have h := (hNoncentral i zIn j hz L κ hrL hκ
      (hcap.trans (min_le_right _ _)) A pick hb hw H root χ ψ dirs
      hDirs hSlots keepSource anchor U factor
      (fun i => (hInputs κ (le_add_of_nonneg_right ha.le) i).trans_lt (hWin i))).2
    let tail := ENNReal.ofReal (Real.exp (-aN*Real.sqrt (R*(σ*L/2))))
    have hTail : tail ≤ wind := by
      have hC : c ≤ aN*Real.sqrt (σ₀/2) := (min_le_right _ _).trans (min_le_right _ _)
      have h := hDecay aN (1/2) haN.le (by norm_num)
        (by rwa [show σ₀*(1/2) = σ₀/2 by ring])
      simpa only [tail, show σ*L*(1/2) = σ*L/2 by ring] using h
    have hProd (k : Fin n) :
        (∏ h : Fin n, if h = k then
          ENNReal.ofReal (BN*R^(1+ks h)/R^2*Real.exp (-aN*Real.sqrt (R*(σ*L/2))))
          else ENNReal.ofReal (BN*R^(1+ks h)/R^2)) = lines BN * tail := by
      rw [show lines BN * tail = ∏ h : Fin n, (ENNReal.ofReal (BN*R^(1+ks h)/R^2) *
          (if h = k then tail else 1)) by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k)]]
      apply Finset.prod_congr rfl
      intro h _
      by_cases he : h = k
      · simpa only [ite_eq_left he, tail] using ENNReal.ofReal_mul (by positivity :
          0 ≤ BN*R^(1+ks h)/R^2)
      · simp only [ite_eq_right he, mul_one]
    have hBN' : BN ≤ B := (le_max_right BP BN).trans (le_max_right _ _)
    refine h.trans ?_
    change (∏ i, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) *
      (‖factor‖ₑ * res * (∑ k : Fin n, ∏ h : Fin n, if h = k then
        ENNReal.ofReal (BN*R^(1+ks h)/R^2*Real.exp (-aN*Real.sqrt (R*(σ*L/2))))
        else ENNReal.ofReal (BN*R^(1+ks h)/R^2))) ≤ _
    simp_rw [hProd]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hLengths]
    have hCast : (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_natCast r).symm
    rw [hCast]
    exact (mul_le_mul' (Finset.prod_le_prod fun i _ => hInputs κ (le_add_of_nonneg_right ha.le) i)
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' (hLines BN hBN') hTail)))).trans_eq
        (by dsimp only [mass]; ac_rfl)
  have hSplit := finiteWindowPlacedHistory_winding_split_of_integrable D zIn j L R κ κ' hR hκ hκres
    A pick H root χ ψ dirs keepSource anchor U factor hOut hTorM hPlaM hTorI hPlaI
  have hPlaneCentral : (∫⁻ p, ‖plaDensity p‖ₑ * referencePlanar_steinerWeight κ' (R • out p)
      ∂μ.variation.prod (ν.restrict S)) ≤ mass :=
    (lintegral_mono' (Measure.prod_mono le_rfl Measure.restrict_le_self) le_rfl).trans hPlaneBudget
  calc
    _ ≤ Q*(centralInt + 4*wrap*(∫⁻ p, ‖plaDensity p‖ₑ *
        referencePlanar_steinerWeight κ' (R • out p) ∂μ.variation.prod (ν.restrict S)) + outerInt) :=
      mul_le_mul' le_rfl hSplit
    _ ≤ ENNReal.ofReal ((r : ℝ)+BC)*wind*mass + 4*wind*mass +
        ENNReal.ofReal (r : ℝ)*wind*mass := by
      simp only [mul_add]
      exact add_le_add (add_le_add hCentralBudget
        ((mul_le_mul' hQ (mul_le_mul' (mul_le_mul' le_rfl hWrap) hPlaneCentral)).trans_eq (one_mul _)))
        ((mul_le_mul' hQ hOuterBudget).trans_eq (one_mul _))
    _ = _ := by
      rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 3
      ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
