-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePlacedHistoryEngineering
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
public import TiltedIsing.Impl.Reference.PlaneTrimEngineering
import Mathlib.Tactic

/-! # Signed engineering transport for a retained subset -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The finite signed sum of Wick histories for a retained subset
commutes with dilation at equal prescribed incoming ratios. -/
theorem NativePositionRetainedSubset.coefficient_half_engineering
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    {β : ∀ i : Fin (r+1), Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ)
    (hsrc : ∑ i, src i = m)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ < 1) :
    let A := K.occurrences
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let E : Y ≃ᵐ Y := MeasurableEquiv.piCongrRight fun _ =>
      (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).toMeasurableEquiv
    let d (i : Fin K.pairs) := dirs (K.pick (.inl i)).1 (K.pick (.inl i)).2
    let e (i : Fin K.pairs) := dirs (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2
    let c := (1/2 : ℂ)^(K.pairs + (∑ i, ((d i).count 0 + (d i).count 1)) +
      ∑ i, ((e i).count 0 + (e i).count 1))
    let density (k : ℕ) (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (p : Y × (Fin H.1.val.toList.length → ℝ × ℝ)) :=
      let placed := nativePositionHistoryPlacement A K.pick H root p.1 p.2
      let pos (l : Σ i, Fin (f i)) := placed l.1 (.inl l.2)
      nativePositionHistoryDensity A
        ((nativePositionShellGeometryPAtRatio D k z).covariance χ ψ
          (fun i => pos (K.pick (.inl i))) (fun i => pos (K.pick (.inr (.inl i)))) d e)
        H.1.val H.2.val
    let μ := referenceUV_coefficientProduct U
    let weight (n k : ℕ) : ℝ := (Real.sqrt (1/2))^n * (1/2 : ℝ)^k / (1/2 : ℝ)^2
    (∀ H, Measurable (density (j+1) H) ∧ Measurable (density j H) ∧
      Integrable (fun p => factor * density (j+1) H p) (μ.variation.prod volume) ∧
      Integrable (fun p => (factor*c) * density j H p) ((μ.map E).variation.prod volume)) →
    weight K.degree (ordinaryJetOrder (K.directions dirs) + m) •
      (K.coefficient (nativePositionShellGeometryPAtRatio D (j+1) z) root dirs
        keepSource U inputScale orderFactor).map (fun x => (1/2 : ℝ) • x) =
      K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource
        (fun i => weight (f i) (ordinaryJetOrder (dirs i) + src i) •
          (U i).map (fun x => (1/2 : ℝ) • x)) inputScale orderFactor := by
  classical
  intro A χ ψ factor Y E d e c density μ weight hInt
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let G (k : ℕ) := nativePositionShellGeometryPAtRatio D k z
  let row (k : ℕ) (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :=
    nativePositionPlacedHistoryRow (G k) A K.pick H root χ ψ dirs keepSource anchor V factor
  let half (x : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) := (1/2 : ℝ) • x
  let V (i : Fin (r+1)) := weight (f i) (ordinaryJetOrder (dirs i) + src i) •
    (U i).map (fun x => (1/2 : ℝ) • x)
  change weight K.degree (ordinaryJetOrder (K.directions dirs) + m) •
    (VectorMeasure.mapGm half) (∑ H, row (j+1) U H) = ∑ H, row j V H
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro H _
  obtain ⟨hNew, hOld, hNewInt, hOldInt⟩ := hInt H
  exact nativePositionPlacedHistoryRow_half_engineering_atRatio A K.pick H root χ ψ dirs
    keepSource anchor U factor hsrc D z j hz hNew hOld hNewInt hOldInt

/-- Transport of the signed untrimmed measure implies transport of the
normalized Wick branch, with the factor for its new derivative labels. -/
theorem NativePositionRetainedSubset.trimmedCoefficient_half_of_coefficient_half
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    {β : ∀ i : Fin (r+1), Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (hm : m ≤ 1)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ)
    (G G' : NativePositionShellGeometry) (b : (K.trim dirs hm).Branch) :
    let raw := K.coefficient G' root dirs keepSource U inputScale orderFactor
    let raw' := K.coefficient G root dirs keepSource V inputScale orderFactor
    let half := fun x : (Fin K.degree ⊕ Fin m) → ℝ × ℝ => (1/2 : ℝ) • x
    let weight (k : ℕ) := (Real.sqrt (1/2))^K.degree * (1/2 : ℝ)^(k+m) / (1/2 : ℝ)^2
    ∀ [IsFiniteMeasure raw.variation],
    (∀ (pin : Fin K.degree ⊕ Fin m) (i : Fin K.degree) (a : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a) raw.variation) →
    (∀ (pin : Fin K.degree ⊕ Fin m) (i : Fin K.degree) (a c : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a *
        nativePositionQuadraticComponent (x (.inl i) - x pin) c) raw.variation) →
    weight (ordinaryJetOrder (K.directions dirs)) • raw.map half = raw' →
    weight (ordinaryJetOrder ((K.trim dirs hm).directions b)) •
      (K.trimmedCoefficient G' nativePositionTrimGeometryP root dirs keepSource hm U
        inputScale orderFactor ζ b).map half =
      K.trimmedCoefficient G nativePositionTrimGeometryP root dirs keepSource hm V
        inputScale orderFactor ζ b := by
  intro raw raw' half weight _ hLin hQuad hTransport
  let trim := K.trim dirs hm
  let factor := ζ⁻¹ ^ (K.degree / 2)
  change weight (ordinaryJetOrder (trim.directions b)) •
      (factor • trim.measure nativePositionTrimGeometryP raw b).map half =
    factor • trim.measure nativePositionTrimGeometryP raw' b
  rw [VectorMeasure.map_smul, smul_comm, ← hTransport]
  congr 1
  exact (trim.measure_half_engineering raw hLin hQuad b).symm

end TiltedIsing.Impl.Reference.Packet7R1
