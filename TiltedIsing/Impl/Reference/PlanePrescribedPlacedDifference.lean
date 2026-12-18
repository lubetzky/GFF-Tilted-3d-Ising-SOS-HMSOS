-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedHistoryDifference
import TiltedIsing.Impl.Reference.ContinuumProjectedHistory
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # A changed ratio in a placed signed plane coefficient -/

public section

open MeasureTheory TiltedIsing.Impl.Grassmann
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A guarded difference of prescribed shell ratios charges the same signed
placed history and retains the plane Steiner weight after reanchoring. -/
theorem selectedPositionPlanePlacedHistoryAtRatio_weightedDifference
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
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

          let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
            (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
          let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
            (∑ h, (e (contractionResidualWhite H.2.val h)).length)
          let ν a := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j a)
            A pick H root χ ψ dirs keepSource anchor U factor
          (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(ν z - ν z').variation) ≤
            (∏ i, Win i) * (‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
              ENNReal.ofReal ((5*n+8) * ‖z-z'‖ * (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr))) := by
  classical
  obtain ⟨B, κ₁, hB, hκ₁, hBound⟩ := selectedPositionPlaneHistoryAtRatio_section_sub_le P
  obtain ⟨κ₂, hκ₂, hPlacedMass⟩ := selectedPositionPlanePlacedHistoryAtRatio_weightedCoefficient P
  refine ⟨B, min κ₁ κ₂, hB, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap r q t m f src A pick hb hw H root χ ψ dirs hdirs hSlots
    keepSource anchor U _ factor Win hWin d e n ks kr ν
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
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
  let τ := referenceUV_coefficientProduct U
  let density a (p : Y × X) := factor * nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovarianceAtRatio D a j χ ψ (u p) (v p) d e) H.1.val H.2.val
  let Wout (z : Ω) := referencePlanar_steinerWeight κ (R • z)
  let Weight (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    referencePlanar_steinerWeight κ (R • y)
  let C := ‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
    ENNReal.ofReal ((5*n+8) * ‖z-z'‖ * (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr))
  have hPlaced : Measurable placed :=
    nativePositionHistoryPlacement_measurable A pick H root
  have hPos (l : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p l) :=
    (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp ((measurable_pi_apply l.1).comp hPlaced)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hPos (pick (.inr (.inr l)))
    | inr l =>
      let a := keepSource l
      exact (measurable_pi_apply (.inr a.2 : Fin (f a.1) ⊕ Fin (src a.1))).comp
        ((measurable_pi_apply a.1).comp hPlaced)
  have hKeep : Measurable keep := (referenceUV_reanchor_measurable anchor).comp hOut
  have hDensity (a : ℂ) (ha : ‖a‖ ≤ 1/4) :=
    hPlacedMass i g j a hg ha κ hκ (hcap.trans (min_le_right ..))
      A pick hb hw H root χ ψ dirs hdirs hSlots keepSource anchor U factor hWin
  have hMeas (a : ℂ) (ha : ‖a‖ ≤ 1/4) : Measurable (density a) :=
    measurable_const.mul (hDensity a ha).1
  have hInt (a : ℂ) (ha : ‖a‖ ≤ 1/4) : Integrable (density a) (τ.variation.prod μ) :=
    (hDensity a ha).2.1
  have hWout : Measurable Wout :=
    (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hWeight (i : Fin (r+1)) : Measurable (Weight i) := by
    let := hSlots i
    exact (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hR : 0 < R := by dsimp [R]; positivity
  have hSection (y : Y) :
      (∫⁻ x, ‖density z (y,x) - density z' (y,x)‖ₑ * Wout (keep (y,x)) ∂μ) ≤ (∏ i, Weight i (y i)) * C := by
    as_aux_lemma =>
      let F (x : X) : ℂ := ((Wout (keep (y,x))).toReal : ℂ) * factor
      have hF (x : X) : ‖F x‖ₑ = Wout (keep (y,x)) * ‖factor‖ₑ := by
        have hFinite : Wout (keep (y,x)) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [enorm_mul, ← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hFinite]
      have hBoundF (x : X) : ‖F x‖ₑ ≤ ((∏ i, Weight i (y i)) * ‖factor‖ₑ) *
          ∏ h : Fin n, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0) := by
        rw [hF]
        have he : R • keep (y,x) = referenceUV_reanchor anchor (R • out (y,x)) := by
          funext l
          exact smul_sub R _ _
        have hReanchor : Wout (keep (y,x)) ≤ referencePlanar_steinerWeight κ (R • out (y,x)) := by
          unfold Wout
          rw [he]
          exact nativePositionPlanarSteinerWeight_reanchor_le κ hκ anchor _
        have hg := (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ hR hκ hSlots y x).2
        exact (mul_le_mul' (hReanchor.trans hg) le_rfl).trans_eq (by ac_rfl)
      have hOrder (h : Fin n) : ks h ≤ 4 := Nat.add_le_add (hdirs _ _) (hdirs _ _)
      have hDisp (x : X) (h : Fin n) :
          v (y,x) (jetKernelOneStepHistoryWhiteEmbedding H.2.val h) -
            u (y,x) (jetKernelOneStepHistoryBlackEmbedding H.2.val h) = x h :=
        (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ hR hκ hSlots y x).1 h
      have h := hBound i g j z z' hg hz hz' κ hκ (hcap.trans (min_le_left ..)) A H.1.val H.1.property H.2.val χ ψ d e hOrder
        (fun x => u (y,x)) (fun x => v (y,x)) hDisp
        F ((∏ i, Weight i (y i)) * ‖factor‖ₑ) hBoundF
      refine (le_of_eq ?_).trans (h.trans_eq ?_)
      · apply lintegral_congr
        intro x
        dsimp only [density]
        rw [← mul_sub, enorm_mul, enorm_mul, hF]
        exact (mul_comm (_ * _) _).trans (mul_assoc _ _ _).symm
      · unfold C
        ac_rfl
  let : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite U
  have hν (a : ℂ) : ν a = pinnedHistoryPushforward τ μ (density a) keep := by
    change pinnedHistoryPushforward τ μ (fun p => 1 * density a p) keep = _
    simp only [one_mul]
  rw [hν z, hν z']
  have h := pinnedHistoryPushforward_sub_variation_le_of_sections τ μ
    (density z) (density z') (hMeas z hz) (hMeas z' hz') (hInt z hz) (hInt z' hz')
    keep hKeep Wout hWout (fun y => ∏ i, Weight i (y i))
    (Finset.measurable_prod _ fun k _ => (hWeight k).comp (measurable_pi_apply k)) C hSection
  refine h.trans ?_
  apply mul_le_mul' _ le_rfl
  calc
    _ ≤ ∫⁻ y, (∏ i, Weight i (y i)) ∂Measure.pi (fun i => (U i).variation) :=
      lintegral_mono' (referenceUV_coefficientProduct_variation_le U) le_rfl
    _ = _ := lintegral_pi_mul _ _ hWeight

end TiltedIsing.Impl.Reference.Packet7R1
