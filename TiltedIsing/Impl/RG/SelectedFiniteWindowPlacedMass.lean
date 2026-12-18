-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
import all TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceMass
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass

/-! # Weighted placed histories at the actual finite-window ratio -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Grassmann TwoBlock

/-- A placed history with retained fields and sources is bounded in the
outgoing torus Steiner weight at a prescribed guarded ratio. The
contracted derivative powers are charged before any field division. -/
theorem selectedPositionTorusPlacedHistory_weightedMass_atRatio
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
      ∀ {r q n m : ℕ} {f src : Fin (r+1) → ℕ}
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ k, Fin (f k))
        (hb : A.blackVertex = fun k => (pick (.inl k)).1)
        (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin q → Bool)
        (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ k, Fin (src k)) (anchor : Fin n ⊕ Fin m)
          (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
          [∀ k, IsFiniteMeasure (U k).variation] (factor : ℂ),
          let T := (packet7InitialRadius D / 2) * L
          let K := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
            ∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length
          let M k := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)
            ∂(U k).variation
          let W (x : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
            referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
          let row := nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
            A pick H root χ ψ dirs keepSource anchor U factor
          (∀ k, M k < ⊤) → (∫⁻ x, W x ∂row.variation) ≤
              (∏ k, M k) * (‖factor‖ₑ * (ENNReal.ofReal (B/R)^r *
                ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) * ENNReal.ofReal ((2*R)^K))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedTorusPlacement_retainedSources_le_atRatio P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i z j D R hz L hL hside _ _ κ hκ hcap r q n m f src A pick hb hw H root χ ψ dirs
    hDirs keepSource anchor U _ factor T K M W row hFin
  let u : Finset (Fin (2*n)) :=
    Finset.univ.map ⟨Fin.castLE (by omega : n ≤ 2*n), Fin.castLE_injective _⟩
  have hu : u.card = n := by simp [u]
  let e := fun k : Fin n => Pi.basisFun ℂ (Fin (2*n)) (u.orderEmbOfFin hu k)
  have hUnit : (monomialBasis n).coord u (ExteriorAlgebra.ιMulti ℂ n e) = 1 := by
    have heq : monomialBasis n u = ExteriorAlgebra.ιMulti ℂ n e := by
      change (Pi.basisFun ℂ (Fin (2*n))).ExteriorAlgebra u = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*n))) hu,
        ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    rw [← heq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  let S := H.1.val
  let Y := ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
  let X := Fin S.toList.length → ℝ × ℝ
  let μ := referenceUV_coefficientProduct U
  let mC := Measure.pi (fun _ : Fin S.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  let shift (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let retained (p : Y × X) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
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
  let : Nonempty (Fin n ⊕ Fin m) := ⟨anchor⟩
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
    (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hWone (o) : 1 ≤ W o :=
    referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun l => R • o l)
  let F (o : (Fin n ⊕ Fin m) → ℝ × ℝ) : ℂ := ((W o).toReal : ℂ)
  have hF (o) : ‖F o‖ₑ = W o := by
    rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (show W o ≠ ⊤ from ENNReal.ofReal_ne_top)]
  have hSection (y : Y) : (∫⁻ x, ‖G (y,x)‖ₑ * W (keep (y,x)) ∂mC) ≤
      (∏ k, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y k l)) * C := by
    as_aux_lemma =>
      have h := hBound i z j hz hL hside κ hκ hcap A e u pick hb hw H root y keepSource
        anchor χ ψ dirs hDirs F 1 zero_le_one (fun o => by rw [hF, ENNReal.ofReal_one, one_mul])
      have hd (x : X) : ‖G (y,x)‖ₑ * W (keep (y,x)) = ‖F (keep (y,x)) *
          referenceUV_markedDensity A id id e (mat (y,x)) u S H.2.val‖ₑ := by
        dsimp only [G]
        rw [one_mul, enorm_mul, referenceUV_liftSign_enorm, one_mul,
          enorm_mul, hF, referenceUV_markedDensity_eq_nativePositionHistoryDensity,
          hUnit, mul_one]
        exact mul_comm _ _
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
    | inl l => exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hShift)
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
  have hG : Measurable G := by
    let d (k : Fin q) := dirs (pick (.inl k)).1 (pick (.inl k)).2
    let e (k : Fin q) := dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2
    change Measurable (fun p => referenceUV_liftSign (referenceUV_wrapImages T anchor (retained p)) *
      (1 * nativePositionHistoryDensity A (torusCovarianceAtRatio D z j L χ ψ
        (bl p) (wh p) d e) S H.2.val))
    have hMat := (measurable_torusCovarianceAtRatio D z j hL χ ψ d e).comp
      (hBlack.prodMk hWhite)
    have hDensity := (continuous_nativePositionHistoryDensity A S H.1.property H.2.val).measurable.comp hMat
    exact ((measurable_of_countable (referenceUV_liftSign (f := n) (q := m))).comp
      ((referenceUV_wrapImages_measurable T anchor).comp hRetained)).mul
      (measurable_const.mul hDensity)
  have hM (k : Fin (r+1)) : Measurable (fun y : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ =>
      referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)) := by
    cases isEmpty_or_nonempty (Fin (f k) ⊕ Fin (src k))
    · have heq (y : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) : y = 0 := Subsingleton.elim _ _
      simp_rw [heq, measurable_const]
    · exact (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
        (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hC : C < ⊤ := by dsimp only [C]; finiteness
  have hVariation := (pinnedHistoryPushforward_finiteMass_of_section U mC G hG keep hkeep
    W hW hWone _ hM hFin C hC hSection).2
  have hFactor := nativePositionPlacedHistoryRow_factor (selectedTorusGeometryAtRatio D z j L)
    A pick H root χ ψ dirs keepSource anchor U factor
  change (∫⁻ x, W x ∂(nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
      A pick H root χ ψ dirs keepSource anchor U factor).variation) ≤ _
  rw [hFactor, hRow, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def]
  refine (mul_le_mul' le_rfl hVariation).trans_eq ?_
  change ‖factor‖ₑ * ((∏ k, M k) * C) = (∏ k, M k) * (‖factor‖ₑ * C)
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
