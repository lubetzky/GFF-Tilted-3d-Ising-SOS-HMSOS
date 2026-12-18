-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarTest
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOccurrenceTest
public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import Mathlib.Tactic

/-! # The signed readout of an actual finite-window scalar occurrence -/

public section

open MeasureTheory Set Metric

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock

private theorem finiteWindowHistoryDensity_integrable {X E : Type*}
    [MeasurableSpace X] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) [IsFiniteMeasure μ]
    (C : X → E) (hC : Measurable C) (F : E → ℂ) (hF : Continuous F)
    (K : Set E) (hK : IsCompact K) (hIn : ∀ p, C p ∈ K) :
    Integrable (F ∘ C) μ := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound (hF.measurable.comp hC).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => hM _ (hIn p))

private theorem finiteWindowTranslations_finite (w : Window) (g : ℝ) (j k : ℕ)
    [Fact (0 < (packet7InitialRadius w.D / 2)*w.L)] :
    IsFiniteMeasure ((selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).translations k) := by
  let T := (packet7InitialRadius w.D / 2)*w.L
  let ν := (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))
  let : IsFiniteMeasure ν := ⟨by
    rw [show ν univ = volume (Metric.closedBall (0 : ℝ × ℝ) (T/2)) by
      simp only [ν, Measure.restrict_apply MeasurableSet.univ, univ_inter]]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  change IsFiniteMeasure (Measure.pi fun _ : Fin k => ν)
  infer_instance

/-- The connected finite-window history pairs with the periodic test
as the signed BBF density against the ordered displacement of its
placed source slots. The covariance and tree translation measure are
those of the finite-window incoming ratio. -/
theorem packet8_finiteWindowConnectedScalar_periodicTest
    {X V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] {q : ℕ}
    (w : Window) (g : ℝ) (j : ℕ)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (A : GaussianOccurrenceFamily V (q+q+0)) (S : Finset (ForestPair V))
    (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → Bool)
    (d e : Fin q → List (Fin 2)) (factor : ℂ)
    (black white : X × (Fin S.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hb : Measurable black) (he : Measurable white)
    (x : X × (Fin S.toList.length → ℝ × ℝ) → (Fin 0 ⊕ Fin 2) → ℝ × ℝ)
    (hx : Measurable x) (φ : (ℝ × ℝ) → ℂ) (C : ℝ)
    (hT : let T := packet8PeriodicShellTest (packet7InitialRadius w.D / 2) w.L φ
      Measurable T ∧ ∀ y, ‖T y‖ ≤ C) :
    let s := packet7InitialRadius w.D / 2
    letI : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let ν := G.translations S.toList.length
    let ρ p := factor * nativePositionHistoryDensity A
      (G.covariance χ ψ (black p) (white p) d e) S H
    (∫ᵛ y, packet8PeriodicShellTest s w.L φ (y (.inr 0) - y (.inr 1))
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativePositionConnectedHistoryRow G A S H χ ψ d e (.inr 1) black white x μ factor]) =
      ∫ p, packet8PeriodicShellTest s w.L φ (x p (.inr 0) - x p (.inr 1)) *
        (ρ p * ComplexMeasure.rnDeriv μ μ.variation p.1) ∂(μ.variation.prod ν) := by
  intro s G ν ρ
  let : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : IsFiniteMeasure ν := finiteWindowTranslations_finite w g j _
  let cov (y : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := G.covariance χ ψ y.1 y.2 d e
  have hbox : Continuous cov ∧ ∃ K, IsCompact K ∧ ∀ x, cov x ∈ K :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L (zAt w g j) j χ ψ d e
  obtain ⟨hCov,K,hK,hIn⟩ := hbox
  let F (M : Matrix (Fin q) (Fin q) ℂ) := factor * nativePositionHistoryDensity A M S H
  have hF : Continuous F := (continuous_nativePositionHistoryDensity A S hS H).const_mul factor
  let xy (p : X × (Fin S.toList.length → ℝ × ℝ)) := cov (black p, white p)
  have hxy : Measurable xy := hCov.measurable.comp (hb.prodMk he)
  have hρ : Measurable ρ := hF.measurable.comp hxy
  have hρI : Integrable ρ (μ.variation.prod ν) :=
    finiteWindowHistoryDensity_integrable _ xy hxy F hF K hK (fun p => hIn (black p, white p))
  exact packet8_finiteWindowPinnedScalar_integral w g j μ ν x hx ρ hρ hρI φ C hT

/-- The same signed readout on placed occurrence labels. The two source
ordinals remain distinct in the placement even when their positions agree. -/
theorem packet8_finiteWindowPlacedScalar_periodicTest
    {r q : ℕ} {f src : Fin (r+1) → ℕ}
    (w : Window) (g : ℝ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin 2 → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (φ : (ℝ × ℝ) → ℂ) (C : ℝ)
    (hT : let T := packet8PeriodicShellTest (packet7InitialRadius w.D / 2) w.L φ
      Measurable T ∧ ∀ y, ‖T y‖ ≤ C) :
    let s := packet7InitialRadius w.D / 2
    letI : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let ν := G.translations H.1.val.toList.length
    let μ := referenceUV_coefficientProduct U
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    let z (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let M (p : Y × X) := G.covariance χ ψ (fun i => z p (b i).1 (.inl (b i).2))
      (fun i => z p (e i).1 (.inl (e i).2))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let x (p : Y × X) (l : Fin 2) := z p (keep l).1 (.inr (keep l).2)
    let V := nativePositionPlacedHistoryRow G A pick H root χ ψ dirs keep (.inr 1) U factor
    (∫ᵛ y, packet8PeriodicShellTest s w.L φ (y (.inr 0) - y (.inr 1))
      ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
      ∫ p, packet8PeriodicShellTest s w.L φ (x p 0 - x p 1) *
        ((factor * nativePositionHistoryDensity A (M p) H.1.val H.2.val) *
          ComplexMeasure.rnDeriv μ μ.variation p.1) ∂(μ.variation.prod ν) := by
  intro s G ν μ Y X z b e M x V
  let : Fact (0 < s*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  have hz : Measurable z := nativePositionHistoryPlacement_measurable A pick H root
  have hm (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :
      Measurable (fun p => z p i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hz)
  let black (p : Y × X) (i : Fin q) := z p (b i).1 (.inl (b i).2)
  let white (p : Y × X) (i : Fin q) := z p (e i).1 (.inl (e i).2)
  let retained (p : Y × X) : (Fin 0 ⊕ Fin 2) → ℝ × ℝ := Sum.elim Fin.elim0 (x p)
  have hb : Measurable black := Measurable.of_eval fun i => hm (b i).1 (.inl (b i).2)
  have he : Measurable white := Measurable.of_eval fun i => hm (e i).1 (.inl (e i).2)
  have hr : Measurable retained := Measurable.of_eval fun i => by
    rcases i with i | i
    · exact Fin.elim0 i
    · exact hm (keep i).1 (.inr (keep i).2)
  have hS : H.1.val ∈ wickSpanningTrees := H.1.property
  have h := packet8_finiteWindowConnectedScalar_periodicTest w g j μ A H.1.val hS H.2.val
    χ ψ (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2) factor
    black white hb he retained hr φ C hT
  have hRow : nativePositionConnectedHistoryRow G A H.1.val H.2.val χ ψ
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
      (.inr 1) black white retained μ factor = V := by
    have hRet (p : Y × X) :
        Sum.elim (fun i : Fin 0 => z p (pick (.inr (.inr i))).1
          (.inl (pick (.inr (.inr i))).2)) (x p) = retained p := by
      funext i
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => rfl
    have hfun := funext hRet
    unfold V nativePositionPlacedHistoryRow
    dsimp only
    rw [← hfun]
  dsimp only at h
  rw [hRow] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
