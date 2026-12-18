-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import all TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The absolute plane density with the retained positions left in their
original chart has the same weighted tree budget as its reanchored row. -/
theorem selectedWardPlanarPlacedHistory_densityMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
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
            (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
          (∫⁻ p, ‖density p‖ₑ * referencePlanar_steinerWeight κ (R • out p)
            ∂(referenceUV_coefficientProduct U).variation.prod μ) ≤
            (∏ i, Win i) * (‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
              ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionPlaneHistory_section_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r q t m f src A pick hb hw H root χ ψ dirs hdirs hSlots
    keepSource anchor U _ factor Win d e n ks kr Y X Ω placed pos u v out μ density
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let τ := referenceUV_coefficientProduct U
  let Wout (p : Y × X) := referencePlanar_steinerWeight κ (R • out p)
  let Weight (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    referencePlanar_steinerWeight κ (R • y)
  let C := ‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
    ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)
  have hDensity : Measurable density := (nativePositionPlanePlacedHistory_measurable D g j hz A pick H root χ ψ dirs
    keepSource anchor factor).1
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
  have hWout : Measurable Wout :=
    (referencePlanar_steinerWeight_measurable κ).comp
      (Measurable.of_eval fun l => ((measurable_pi_apply l).comp hOut).const_smul R)
  have hWeight (i : Fin (r+1)) : Measurable (Weight i) := by
    let := hSlots i
    exact (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hR : 0 < R := by dsimp [R]; positivity
  have hSection (y : Y) :
      (∫⁻ x, ‖density (y,x)‖ₑ * Wout (y,x) ∂μ) ≤ (∏ i, Weight i (y i)) * C := by
    as_aux_lemma =>
      let F (x : X) : ℂ := ((Wout (y,x)).toReal : ℂ) * factor
      have hF (x : X) : ‖F x‖ₑ = Wout (y,x) * ‖factor‖ₑ := by
        have hFinite : Wout (y,x) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [enorm_mul, ← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hFinite]
      have hBoundF (x : X) : ‖F x‖ₑ ≤ ((∏ i, Weight i (y i)) * ‖factor‖ₑ) *
          ∏ h : Fin n, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0) := by
        rw [hF]
        have hg := (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ hR hκ hSlots y x).2
        exact (mul_le_mul' hg le_rfl).trans_eq (by ac_rfl)
      have hOrder (h : Fin n) : ks h ≤ 4 := Nat.add_le_add (hdirs _ _) (hdirs _ _)
      have hDisp (x : X) (h : Fin n) :
          v (y,x) (jetKernelOneStepHistoryWhiteEmbedding H.2.val h) -
            u (y,x) (jetKernelOneStepHistoryBlackEmbedding H.2.val h) = x h :=
        (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ hR hκ hSlots y x).1 h
      have h := hBound i g j hz κ hκ hcap A H.1.val H.2.val χ ψ d e hOrder
        (fun x => u (y,x)) (fun x => v (y,x)) hDisp
        F ((∏ i, Weight i (y i)) * ‖factor‖ₑ) hBoundF
      refine (le_of_eq ?_).trans (h.trans_eq ?_)
      · apply lintegral_congr
        intro x
        simp only [density, enorm_mul, hF, D]
        exact (mul_comm _ _).trans (mul_assoc _ _ _).symm
      · unfold C
        ac_rfl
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

end TiltedIsing.Impl.RG.Weak51.WardMerger
