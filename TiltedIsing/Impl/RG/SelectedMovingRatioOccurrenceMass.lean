-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import TiltedIsing.Impl.Reference.LatticeMixedPlacement
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.LatticeMixedCoefficients
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv

/-! # Actual two-source finite-window occurrence masses -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann TwoBlock
open TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem selectedTorusPlacement_retainedSources_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L → 1 ≤ R * L →
        ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {r q n m s : ℕ} {f src : Fin (r+1) → ℕ}
          (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)) (E : Fin n → GeneratorSpace m)
          (a : Finset (Fin (2*m)))
          (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
          (hb : A.blackVertex = fun i => (pick (.inl i)).1)
          (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
          (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
          (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
          (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin s) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
          (∀ i l, (dirs i l).length ≤ 2) →
          let T := (c/2)*L
          ∀ [Fact (0 < T)] [Fact (0 < R*T)]
          (F : ((Fin n ⊕ Fin s) → ℝ × ℝ) → ℂ) (M : ℝ), 0 ≤ M →
          (∀ z, ‖F z‖ₑ ≤ ENNReal.ofReal M *
            referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)) →
          let S := H.1.val
          let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
            (fun e => e.1.2) S
          let hJ := (wickSpanningTrees_isTree H.1.property).connected
          let I := {i : Fin (r+1) // i ≠ root}
          let p := renormalizedAnchorParent J hJ root
          let k := jetKernelOneStepParentLineIndex S H.1.property root
          let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
          let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
          let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
          let fwd (i : I) : Bool := decide ((b i).1 = i.val)
          let Z (v : I → ℝ × ℝ) :=
            continuumTreeTranslation root (fun i => J.dist i root) p
              (renormalizedAnchorParent_decreases J hJ root) fwd 0 v off
          let pos (v : I → ℝ × ℝ) (k : Σ i, Fin (f i)) := y k.1 (.inl k.2) + Z v k.1
          let input (x : Fin S.toList.length → ℝ × ℝ) (i : I) := -x (k i)
          let out (x : Fin S.toList.length → ℝ × ℝ) : (Fin n ⊕ Fin s) → ℝ × ℝ :=
            Sum.elim (fun l => pos (input x) (pick (.inr (.inr l))))
              (fun l => y (keepSource l).1 (.inr (keepSource l).2) + Z (input x) (keepSource l).1)
          let bk (h : Fin q) := pick (.inl h)
          let wk (h : Fin q) := pick (.inr (.inl h))
          let d (h : Fin q) := dirs (bk h).1 (bk h).2
          let e (h : Fin q) := dirs (wk h).1 (wk h).2
          let μ := (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))
          (∫⁻ x, ‖F (referenceUV_wrapReanchor T anchor (out x)) *
            referenceUV_markedDensity A id id E
              (torusCovarianceAtRatio D z j L χ ψ
                (pos (input x) ∘ bk) (pos (input x) ∘ wk) d e)
              a S H.2.val‖ₑ ∂Measure.pi (fun _ : Fin S.toList.length => μ)) ≤
            ((ENNReal.ofReal M * ∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)) *
              ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ n E)‖ₑ) *
              (ENNReal.ofReal (B/R)^S.toList.length *
                ENNReal.ofReal (((384/Real.pi^2)*R)^(q-S.toList.length)) *
                ENNReal.ofReal ((2*R)^((∑ h, (d h).length) + (∑ h, (e h).length)))) := by
  obtain ⟨B, κ₀, hB, hκ₀, hSection⟩ :=
    selectedTorusPlacement_weightedSection_le_atRatio P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i z j D c R hz L hL hside κ hκ hκ' r q n m s f src A E a pick hb hw H root y keepSource anchor χ ψ dirs hd
    T _ _ F M hM hF S J hJ I p k b w off fwd Z pos input out bk wk d e μ
  have hchart := nativeLabelledPlacementChart_retainedSources T R κ hκ A pick hb hw H root y keepSource anchor
  exact hSection i z j hz hL hside κ hκ hκ' A E a S H.2.val χ ψ d e
    (fun h => by
      have h₁ := hd (bk (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).1
        (bk (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).2
      have h₂ := hd (wk (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).1
        (wk (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).2
      exact Nat.add_le_add h₁ h₂)
    (fun x => pos (input x) ∘ bk) (fun x => pos (input x) ∘ wk) hchart.1
    (fun x => F (referenceUV_wrapReanchor T anchor (out x)))
    (ENNReal.ofReal M * ∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l))
    (hchart.2 F M hM hF)

private theorem measurable_torusCovarianceAtRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) :
    Measurable (fun p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) =>
      torusCovarianceAtRatio D z j L χ ψ p.1 p.2 d e) := by
  apply Measurable.of_eval
  intro h
  apply Measurable.of_eval
  intro l
  exact (continuous_torusCovarianceAtRatio D z j hL χ ψ d e h l).measurable

private theorem scalarPlacedDensity_measurable
    {Y : Type*} [MeasurableSpace Y] {q : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (T : ℝ) [Fact (0 < T)] (anchor : Fin 0 ⊕ Fin 2)
    (A : GaussianOccurrenceFamily V (q+q+0)) (S : Finset (ForestPair V))
    (hS : S ∈ wickSpanningTrees) (H : ContractionHistory q S.toList.length)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (bl wh : Y → Fin q → ℝ × ℝ) (hBl : Measurable bl) (hWh : Measurable wh)
    (retained : Y → (Fin 0 ⊕ Fin 2) → ℝ × ℝ) (hRetained : Measurable retained) :
    Measurable (fun p : Y => referenceUV_liftSign (referenceUV_wrapImages T anchor (retained p)) *
      (1 * nativePositionHistoryDensity A (torusCovarianceAtRatio D z j L χ ψ (bl p) (wh p) d e)
        S H)) := by
  have hMat := (measurable_torusCovarianceAtRatio D z j hL χ ψ d e).comp (hBl.prodMk hWh)
  have hDensity := (continuous_nativePositionHistoryDensity A S hS H).measurable.comp hMat
  exact ((measurable_of_countable (referenceUV_liftSign (f := 0) (q := 2))).comp
    ((referenceUV_wrapImages_measurable T anchor).comp hRetained)).mul
    (measurable_const.mul hDensity)

private theorem variation_pinnedHistoryPushforward_le_of_section
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (U : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (U i).variation]
    (μ : Measure Y) [SigmaFinite μ]
    (G : (∀ i, X i) × Y → ℂ) (hG : Measurable G)
    (keep : (∀ i, X i) × Y → Z) (hKeep : Measurable keep)
    (weight : ∀ i, X i → ℝ≥0∞) (hw : ∀ i, Measurable (weight i))
    (hFin : ∀ i, (∫⁻ y, weight i y ∂(U i).variation) < ⊤)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hSection : ∀ y, (∫⁻ x, ‖G (y,x)‖ₑ ∂μ) ≤ (∏ i, weight i (y i)) * C) :
    (pinnedHistoryPushforward (referenceUV_coefficientProduct U) μ G keep).variation univ ≤
      (∏ i, ∫⁻ y, weight i y ∂(U i).variation) * C := by
  have h := pinnedHistoryPushforward_finiteMass_of_section U μ G hG keep hKeep
    (fun _ => 1) measurable_const (fun _ => le_rfl) weight hw hFin C hC
    (fun y => by simpa only [mul_one] using hSection y)
  simpa only [lintegral_one] using h.2

/-- The signed scalar history has a period-independent price for every
incoming ratio in the guarded disc. -/
theorem selectedPositionTorusTwoSourceHistory_variation_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖z‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → 1 ≤ R * L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q : ℕ} {f src : Fin (r+1) → ℕ}
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
        (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k))
        (hb : A.blackVertex = fun k => (pick (.inl k)).1)
        (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin q → Bool)
        (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
        ∀ (keepSource : Fin 2 → Σ k, Fin (src k))
          (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
          [∀ k, IsFiniteMeasure (U k).variation] (factor : ℂ),
          let T := (packet7InitialRadius D / 2) * L
          let K := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
            ∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length
          let M k := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)
            ∂(U k).variation
          (∀ k, M k < ⊤) →
          (nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
            A pick H root χ ψ dirs keepSource (.inr 1) U factor).variation Set.univ ≤
              (∏ k, M k) * (‖factor‖ₑ * (ENNReal.ofReal (B/R)^r *
                ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) * ENNReal.ofReal ((2*R)^K))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedTorusPlacement_retainedSources_le_atRatio P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i z j D R hz L hL hside _ _ κ hκ hcap r q f src A pick hb hw H root χ ψ dirs
    hDirs _hEven keepSource U _ factor T K M hFin
  let e : Fin 0 → GeneratorSpace 0 := Fin.elim0
  let u : Finset (Fin (2*0)) := ∅
  have hUnit : (monomialBasis 0).coord u (ExteriorAlgebra.ιMulti ℂ 0 e) = 1 := by
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    change (monomialBasis 0).coord ∅ (1 : Algebra 0) = 1
    rw [← monomialBasis_empty 0]
    simp
  let S := H.1.val
  let Y := ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
  let X := Fin S.toList.length → ℝ × ℝ
  let μ := referenceUV_coefficientProduct U
  let mC := Measure.pi (fun _ : Fin S.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  let anchor : Fin 0 ⊕ Fin 2 := .inr 1
  let shift (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let retained (p : Y × X) : (Fin 0 ⊕ Fin 2) → ℝ × ℝ :=
    Sum.elim
      (fun l => shift p (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      (fun l => shift p (keepSource l).1 (.inr (keepSource l).2))
  let keep (p : Y × X) := referenceUV_wrapReanchor T anchor (retained p)
  let mat (p : Y × X) := torusCovarianceAtRatio D z j L χ ψ
    (fun k => shift p (pick (.inl k)).1 (.inl (pick (.inl k)).2))
    (fun k => shift p (pick (.inr (.inl k))).1 (.inl (pick (.inr (.inl k))).2))
    (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
    (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
  let G (p : Y × X) := referenceUV_liftSign (referenceUV_wrapImages T anchor (retained p)) *
    (1 * nativePositionHistoryDensity A (mat p) S H.2.val)
  let C := ENNReal.ofReal (B/R)^r * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) *
    ENNReal.ofReal ((2*R)^K)
  have hRow : nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
      A pick H root χ ψ dirs keepSource anchor U 1 =
        pinnedHistoryPushforward μ mC G keep := rfl
  have hLen : S.toList.length = r := wickSpanningTrees_toList_length S H.1.property
  have hSection (y : Y) : (∫⁻ x, ‖G (y,x)‖ₑ ∂mC) ≤
      (∏ k, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y k l)) * C := by
    as_aux_lemma =>
      have h := hBound i z j hz hL hside κ hκ hcap A e u pick hb hw H root y keepSource
        anchor χ ψ dirs hDirs (fun _ => 1) 1 zero_le_one (fun o => by
          simpa using referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun l => R • o l))
      have hd (x : X) : ‖G (y,x)‖ₑ = ‖referenceUV_markedDensity A id id e
          (mat (y,x)) u S H.2.val‖ₑ := by
        dsimp only [G]
        rw [one_mul, enorm_mul, referenceUV_liftSign_enorm, one_mul,
          referenceUV_markedDensity_eq_nativePositionHistoryDensity, hUnit, mul_one]
      simp_rw [hd]
      dsimp only at h
      simp only [ENNReal.ofReal_one, one_mul, hUnit, enorm_one, mul_one] at h
      refine h.trans_eq ?_
      dsimp only [C, K, R, S, T, D]
      rw [hLen]
  have hShift : Measurable shift := nativePositionHistoryPlacement_measurable A pick H root
  have hRetained : Measurable retained := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact l.elim0
    | inr l =>
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hShift)
  have hkeep : Measurable keep := (referenceUV_wrapReanchor_measurable T anchor).comp hRetained
  let bl (p : Y × X) (k : Fin q) := shift p (pick (.inl k)).1 (.inl (pick (.inl k)).2)
  let wh (p : Y × X) (k : Fin q) :=
    shift p (pick (.inr (.inl k))).1 (.inl (pick (.inr (.inl k))).2)
  have hPos (v : Σ k, Fin (f k)) : Measurable (fun p : Y × X => shift p v.1
      (.inl v.2)) :=
    (measurable_pi_apply (.inl v.2 : Fin (f v.1) ⊕ Fin (src v.1))).comp
      ((measurable_pi_apply v.1).comp hShift)
  have hBlack : Measurable bl := Measurable.of_eval fun k => hPos (pick (.inl k))
  have hWhite : Measurable wh := Measurable.of_eval fun k => hPos (pick (.inr (.inl k)))
  have hG : Measurable G :=
    scalarPlacedDensity_measurable D z j hL T anchor A S H.1.property H.2.val χ ψ
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
      bl wh hBlack hWhite retained hRetained
  have hM (k : Fin (r+1)) : Measurable (fun y : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ =>
      referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)) := by
    cases isEmpty_or_nonempty (Fin (f k) ⊕ Fin (src k))
    · have heq (y : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) : y = 0 := Subsingleton.elim _ _
      simp_rw [heq, measurable_const]
    · exact (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
        (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hC : C < ⊤ := by dsimp only [C]; finiteness
  have hVariation := variation_pinnedHistoryPushforward_le_of_section U mC G hG keep hkeep
    _ hM hFin C hC hSection
  have hFactor := nativePositionPlacedHistoryRow_factor (selectedTorusGeometryAtRatio D z j L)
    A pick H root χ ψ dirs keepSource anchor U factor
  change (nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
      A pick H root χ ψ dirs keepSource anchor U factor).variation univ ≤ _
  rw [hFactor, hRow, VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def]
  refine (mul_le_mul' le_rfl hVariation).trans_eq ?_
  change ‖factor‖ₑ * ((∏ k, M k) * C) = (∏ k, M k) * (‖factor‖ₑ * C)
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann

/-- A period-independent bound on the incoming word masses gives a common price for
every Wick history of the same ordered scalar shape on the actual window. -/
theorem selectedP180FiniteWindowOccurrence_variation_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ), 1 ≤ R*L →
      ‖zAt ⟨D,L,hL,N⟩ g j‖ ≤ 1/2 →
      ∀
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ (d : SelectedPlaneShape (m := 2) (fun k : Fin 0 => k.elim0))
        (H : JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily d).blackVertex
          (selectedPlaneOccurrenceFamily d).whiteVertex)
        (U : SelectedPlaneWords) (col : Fin 2 → Fin 3)
        [∀ k, IsFiniteMeasure (selectedPlaneVertexInput d U col k).variation]
        (M : Fin (d.r + 1) → ℝ≥0∞),
        let T := (packet7InitialRadius D / 2) * L
        let dirs := fun k l => selectedPlaneDirections (d.legs k l)
        let K := (∑ h : Fin d.q, (dirs (d.pick (.inl h)).1 (d.pick (.inl h)).2).length) +
          ∑ h : Fin d.q, (dirs (d.pick (.inr (.inl h))).1 (d.pick (.inr (.inl h))).2).length
        (∀ k, M k < ⊤) →
        (∀ k, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)
          ∂(selectedPlaneVertexInput d U col k).variation) ≤ M k) →
        (selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j U ⟨col,d,H⟩).variation
          univ ≤ (∏ k, M k) * (‖selectedPlaneOccurrenceFactor d‖ₑ *
            (ENNReal.ofReal (B/R)^d.r * ENNReal.ofReal (((384/Real.pi^2)*R)^(d.q-d.r)) *
              ENNReal.ofReal ((2*R)^K))) := by
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionTorusTwoSourceHistory_variation_le_atRatio P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R L hL N hside hz _ κ hκ hcap d H U col _ M T dirs K hMfin hM
  letI : Fact (0 < packet7InitialRadius D / 2 * L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let A := selectedPlaneOccurrenceFamily d
  have hOuter (k : Fin (d.q+d.q)) : (finSumFinEquiv (m := d.q+d.q) (n := 0)).symm k =
      Sum.inl k := finSumFinEquiv_symm_apply_castAdd (n := 0) k
  have hb : A.blackVertex = fun k => (d.pick (.inl k)).1 := by
    funext k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum, hOuter]
  have hw : A.whiteVertex = fun k => (d.pick (.inr (.inl k))).1 := by
    funext k
    have hi : k.addNat d.q = Fin.natAdd d.q k := by
      ext
      simp only [Fin.val_addNat, Fin.val_natAdd]
      omega
    have hs : finSumFinEquiv.symm (k.addNat d.q) = Sum.inr k := by
      rw [hi]
      exact finSumFinEquiv_symm_apply_natAdd k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
    simp only [hOuter, Sum.map_inl, hs, Equiv.sumAssoc_apply_inl_inr]
  have hDirs (k : Fin (d.r + 1)) (l : Fin (d.fields k)) : (dirs k l).length ≤ 2 := by
    simpa only [dirs, selectedPlaneDirections, List.length_append, List.length_replicate,
      Fin.sum_univ_two] using (d.legs k l).2.property
  refine (hBound i (zAt ⟨D,L,hL,N⟩ g j) j hz hL hside κ hκ hcap A d.pick hb hw H 0 (selectedPlaneBlackColour d)
    (selectedPlaneWhiteColour d) dirs hDirs d.fields_even d.sourceSlots
    (selectedPlaneVertexInput d U col) (selectedPlaneOccurrenceFactor d)
    (fun k => (hM k).trans_lt (hMfin k))).trans ?_
  exact mul_le_mul' (Finset.prod_le_prod (fun k _ => hM k)) le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
