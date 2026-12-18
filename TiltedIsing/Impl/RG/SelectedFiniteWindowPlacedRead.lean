-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.PositionShellPlacement
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure

/-! # Signed tests of finite-window placed rows with retained fields -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Evaluate a bounded read of a connected row on the placed, wrapped
outgoing slots. The field lift character stays in the signed density. -/
theorem packet8_finiteWindowConnectedHistory_integral
    {X V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] {q n m : ℕ}
    (w : Window) (g : ℝ) (j : ℕ)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (A : GaussianOccurrenceFamily V (q+q+n)) (S : Finset (ForestPair V))
    (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → Bool)
    (d e : Fin q → List (Fin 2)) (factor : ℂ) (anchor : Fin n ⊕ Fin m)
    (black white : X × (Fin S.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (hb : Measurable black) (hw : Measurable white)
    (x : X × (Fin S.toList.length → ℝ × ℝ) → (Fin n ⊕ Fin m) → ℝ × ℝ)
    (hx : Measurable x) (F : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let ν := G.translations S.toList.length
    let ρ p := G.phase anchor (x p) * (factor * nativePositionHistoryDensity A
      (G.covariance χ ψ (black p) (white p) d e) S H)
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativePositionConnectedHistoryRow G A S H χ ψ d e anchor black white x μ factor]) =
      ∫ p, F (G.reanchor anchor (x p)) * (ρ p * ComplexMeasure.rnDeriv μ μ.variation p.1)
        ∂(μ.variation.prod ν) := by
  intro T G ν ρ
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : IsFiniteMeasure ν := finiteWindowTranslations_finite w g j _
  let cov (y : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := G.covariance χ ψ y.1 y.2 d e
  obtain ⟨hCov, K, hK, hIn⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L (zAt w g j) j χ ψ d e
  let xy (p : X × (Fin S.toList.length → ℝ × ℝ)) := cov (black p, white p)
  let density (M : Matrix (Fin q) (Fin q) ℂ) := factor * nativePositionHistoryDensity A M S H
  have hxy : Measurable xy := hCov.measurable.comp (hb.prodMk hw)
  have hd : Continuous density := (continuous_nativePositionHistoryDensity A S hS H).const_mul factor
  have hdI := finiteWindowHistoryDensity_integrable (μ.variation.prod ν) xy hxy density hd K hK
    (fun p => hIn (black p, white p))
  have hphase : Measurable (fun p => G.phase anchor (x p)) := by
    change Measurable (referenceUV_liftSign ∘ referenceUV_wrapImages T anchor ∘ x)
    exact ((measurable_of_countable (fun a : (Fin n ⊕ Fin m) → ℤ × ℤ =>
      referenceUV_liftSign a)).comp (referenceUV_wrapImages_measurable T anchor)).comp hx
  have hphaseNorm (p) : ‖G.phase anchor (x p)‖ ≤ 1 := by
    change ‖referenceUV_liftSign (referenceUV_wrapImages T anchor (x p))‖ ≤ 1
    have h := congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm (referenceUV_wrapImages T anchor (x p)))
    exact le_of_eq (by simpa only [toReal_enorm, ENNReal.toReal_one] using h)
  have hρ : Measurable ρ := hphase.mul (hd.measurable.comp hxy)
  have hρI : Integrable ρ (μ.variation.prod ν) :=
    hdI.bdd_mul hphase.aestronglyMeasurable (Filter.Eventually.of_forall hphaseNorm)
  let keep (p : X × (Fin S.toList.length → ℝ × ℝ)) := G.reanchor anchor (x p)
  have hkeep : Measurable keep := (referenceUV_wrapReanchor_measurable T anchor).comp hx
  have hFI : Integrable (fun p => F (keep p) * ρ p) (μ.variation.prod ν) :=
    hρI.bdd_mul (hF.comp hkeep).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC (keep p))
  exact pinnedHistoryPushforward_integral_eq μ ν ρ hρ hρI keep hkeep F hF hFI

/-- Pair the concrete placed row with a bounded test. The retained field
and source slots are read in their existing order. -/
theorem packet8_finiteWindowPlacedHistory_integral
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ}
    (w : Window) (g : ℝ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (F : ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let ν := G.translations H.1.val.toList.length
    let μ := referenceUV_coefficientProduct U
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin H.1.val.toList.length → ℝ × ℝ
    let z (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let pos (p : Y × X) (l : Σ i, Fin (f i)) := z p l.1 (.inl l.2)
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let x (p : Y × X) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun i => pos p (pick (.inr (.inr i))))
        (fun i => z p (keep i).1 (.inr (keep i).2))
    let M (p : Y × X) := G.covariance χ ψ (fun i => pos p (b i)) (fun i => pos p (e i))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let V := nativePositionPlacedHistoryRow G A pick H root χ ψ dirs keep anchor U factor
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
      ∫ p, F (G.reanchor anchor (x p)) *
        ((G.phase anchor (x p) * (factor * nativePositionHistoryDensity A (M p) H.1.val H.2.val)) *
          ComplexMeasure.rnDeriv μ μ.variation p.1) ∂(μ.variation.prod ν) := by
  intro T G ν μ Y X z pos b e x M V
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  have hz : Measurable z := nativePositionHistoryPlacement_measurable A pick H root
  have hslot (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :
      Measurable (fun p => z p i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hz)
  have hp (l : Σ i, Fin (f i)) : Measurable (fun p => pos p l) := hslot l.1 (.inl l.2)
  have hx : Measurable x := Measurable.of_eval fun slot => by
    cases slot with
    | inl i => exact hp (pick (.inr (.inr i)))
    | inr i => exact hslot (keep i).1 (.inr (keep i).2)
  exact packet8_finiteWindowConnectedHistory_integral w g j μ A H.1.val H.1.property H.2.val
    χ ψ (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2) factor anchor
    (fun p i => pos p (b i)) (fun p i => pos p (e i))
    (Measurable.of_eval fun i => hp (b i)) (Measurable.of_eval fun i => hp (e i))
    x hx F hF C hC

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
