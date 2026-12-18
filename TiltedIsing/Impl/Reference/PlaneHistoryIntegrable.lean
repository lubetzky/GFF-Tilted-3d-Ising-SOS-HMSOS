-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
public import TiltedIsing.Impl.Reference.PlaneRowsNeutral
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.Reference.PositionPlaneLineMass
import TiltedIsing.Impl.Reference.LatticeMixedPlacement
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.Reference.LabelledHistoryMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Finite mass of the placed plane history densities

Step (b5), the finite mass premise `hint` of the plane row identities. The weighted plane budget
`selectedPositionPlanePlacedHistory_weightedCoefficient` proves the finiteness of the
variation of a placed history row through the integrability of its density against the product of
the variation of the incoming coefficient product and the line displacements; the integrability is
not exported. `selectedPositionPlaneHistory_integrable` extracts it (the proof is that of the
weighted coefficient, followed by the first step of
`pinnedHistoryPushforward_finiteMass_of_section`), and
`selectedPositionPlaneRetainedSubset_historyMass_of_inputMass` is the premise `PlaneHistoryMass` of
a retained subset. -/

public section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology Classical

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem planeHistoryPlaced_measurable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m) (factor : ℂ) :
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
    let density (p : Y × X) := factor * nativePositionHistoryDensity A
      (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
    Measurable density ∧ Measurable keep := by
  intro d e n Y X Ω placed pos u v out keep density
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
  have hKeep : Measurable keep := (referenceUV_reanchor_measurable anchor).comp hOut
  have hu : Measurable u := Measurable.of_eval fun h => hPos (pick (.inl h))
  have hv : Measurable v := Measurable.of_eval fun h => hPos (pick (.inr (.inl h)))
  have hUV : Measurable (fun p : Y × X => (u p, v p)) := hu.prodMk hv
  let Cov (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) : Matrix (Fin q) (Fin q) ℂ :=
    nativeSquarePlanarPlacementCovariance D g j χ ψ p.1 p.2 d e
  have hCov₀ : Measurable Cov := measurable_nativePositionPlaneCovariance D g j hz χ ψ d e
  have hCov : Measurable (Cov ∘ fun p : Y × X => (u p, v p)) := hCov₀.comp hUV
  have hBBF : Measurable (nativePositionHistoryDensity A · H.1.val H.2.val) :=
    (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).measurable
  have hDensity : Measurable density := by
    unfold density
    exact measurable_const.mul (hBBF.comp hCov)
  exact ⟨hDensity, hKeep⟩

/-- The signed BBF density of a single placed plane history is integrable against the product of
the variation of the incoming coefficient product and the line displacements, when the incoming
blocks have finite mass at the weighted Steiner norm (the finite mass premise `hint` of the plane
row identities). This is the integrability inside the proof of
`selectedPositionPlanePlacedHistory_weightedCoefficient`, which does not export
it. -/
theorem selectedPositionPlaneHistory_integrable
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
        (_hb : A.blackVertex = fun i => (pick (.inl i)).1)
        (_hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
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
          Integrable (fun p : PlacedBlocks f src × (Fin n → ℝ × ℝ) =>
            1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
              (nativePositionHistoryPlacement A pick H root p.1 p.2)))
            ((referenceUV_coefficientProduct U).variation.prod
              (Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ)))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionPlaneHistory_section_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r q t m f src A pick hb hw H root χ ψ dirs hdirs hSlots
    keepSource anchor U _ factor Win hWin d e n ks kr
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
  let density (p : Y × X) := factor * nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
  let Wout (z : Ω) := referencePlanar_steinerWeight κ (R • z)
  let Weight (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    referencePlanar_steinerWeight κ (R • y)
  let C := ‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
    ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr)
  have hMeas : Measurable density ∧ Measurable keep :=
    planeHistoryPlaced_measurable D g j hz A pick H root χ ψ dirs keepSource anchor factor
  obtain ⟨hDensity, hKeep⟩ := hMeas
  have hWout : Measurable Wout :=
    (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hWeight (i : Fin (r+1)) : Measurable (Weight i) := by
    let := hSlots i
    exact (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hR : 0 < R := by dsimp [R]; positivity
  have hSection (y : Y) :
      (∫⁻ x, ‖density (y,x)‖ₑ * Wout (keep (y,x)) ∂μ) ≤ (∏ i, Weight i (y i)) * C := by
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
  have hC : C < ⊤ := by
    unfold C
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top)
        (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
    · exact ENNReal.ofReal_lt_top
  have hOne (z : Ω) : 1 ≤ Wout z := referencePlanar_steinerWeight_one_le κ hκ _
  have hfin : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite U
  have hInt : Integrable density (τ.variation.prod μ) := by
    refine ⟨hDensity.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    calc
      _ ≤ ∫⁻ p, ‖density p‖ₑ * Wout (keep p) ∂(τ.variation.prod μ) :=
        lintegral_mono fun p => le_mul_of_one_le_right' (hOne (keep p))
      _ ≤ ∫⁻ y, (∏ i, Weight i (y i)) * C ∂τ.variation := by
        have hm : Measurable (fun p : Y × X => ‖density p‖ₑ * Wout (keep p)) :=
          hDensity.enorm.mul (hWout.comp hKeep)
        rw [lintegral_prod _ hm.aemeasurable]
        exact lintegral_mono hSection
      _ ≤ ∫⁻ y, (∏ i, Weight i (y i)) * C ∂Measure.pi (fun i => (U i).variation) :=
        lintegral_mono' (referenceUV_coefficientProduct_variation_le U) le_rfl
      _ < ⊤ := by
        have hm : Measurable (fun y : (i : Fin (r+1)) → ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) =>
            ∏ i, Weight i (y i)) :=
          Finset.measurable_prod _ fun i _ => (hWeight i).comp (measurable_pi_apply i)
        rw [lintegral_mul_const _ hm, lintegral_pi_mul _ _ hWeight]
        exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => hWin i) hC
  have hdens : ∀ p : Y × X, 1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val
      H.2.val (nativePositionHistoryPlacement A pick H root p.1 p.2)) = density p := fun p => by
    rw [one_mul]
    rfl
  simp only [hdens]
  exact hInt

/-- The finite mass premise `PlaneHistoryMass` of a retained subset of the selected chart: if the
incoming blocks have finite mass at the weighted Steiner norm of radius `(2 ^ j)⁻¹` and parameter
`κ ≤ κ₀`, then every placed history density of the subset is integrable against the product of the
variation of the incoming coefficient product and the line displacements. The constant `κ₀` and the
hypotheses are those of the weighted coefficient bound
`selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass`. -/
theorem selectedPositionPlaneRetainedSubset_historyMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
        (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
        (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        PlaneHistoryMass D g j K root dirs U factor := by
  obtain ⟨B, κ₀, hB, hκ₀, h⟩ := selectedPositionPlaneHistory_integrable P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r f src β K root dirs hdirs hSlots U _ factor hWin H
  exact h i g j hz κ hκ hcap K.occurrences K.pick rfl rfl H root _ _ dirs hdirs hSlots
    (m := 0) Fin.elim0 (.inl ⟨0, K.degree_pos⟩) U factor hWin

end TiltedIsing.Impl.Reference.Packet7R1
