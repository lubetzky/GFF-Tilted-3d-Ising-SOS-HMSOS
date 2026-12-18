-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardHistoryDomainWinding
public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
import all TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import Mathlib.Tactic

/-! # The signed history row split at a prescribed incoming ratio -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The signed difference of the actual torus and plane history rows
splits into the central density, retained wrap and omitted plane terms. -/
theorem finiteWindowPlacedHistory_winding_split_of_integrable
    (D : AdaptedInfraredCutoffData) (zIn : ℂ) (j : ℕ) (L R κ κ' : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < R * (packet7InitialRadius D / 2 * L))]
    (hR : 0 < R) (hκ : 0 ≤ κ) (hReserve : κ ≤ κ')
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ) :
    let T := packet7InitialRadius D / 2 * L
    let n := H.1.val.toList.length
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let X := Fin n → ℝ × ℝ
    let z (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
    let pos (p : Y × X) (l : Σ i, Fin (f i)) := z p l.1 (.inl l.2)
    let u (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
    let v (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
    let d (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
    let e (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
    let out (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun h => pos p (pick (.inr (.inr h))))
        (fun l => z p (keepSource l).1 (.inr (keepSource l).2))
    let tor (p : Y × X) := factor * nativePositionHistoryDensity A
      (torusCovarianceAtRatio D zIn j L χ ψ (u p) (v p) d e) H.1.val H.2.val
    let pla (p : Y × X) := factor * nativePositionHistoryDensity A
      (nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (u p) (v p) d e) H.1.val H.2.val
    let μ := referenceUV_coefficientProduct U
    let ν := Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ))
    let C := Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℝ × ℝ) (T/2)
    let W z := referenceUV_torusSteinerWeight (R*T) κ (R • z)
    let tk p := referenceUV_wrapReanchor T anchor (out p)
    let pk p := referenceUV_reanchor anchor (out p)
    Measurable out → Measurable tor → Measurable pla →
    Integrable tor (μ.variation.prod (ν.restrict C)) → Integrable pla (μ.variation.prod ν) →
    (∫⁻ z, W z ∂(nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D zIn j L)
        A pick H root χ ψ dirs keepSource anchor U factor -
      nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j zIn)
        A pick H root χ ψ dirs keepSource anchor U factor).variation) ≤
      (∫⁻ p, ‖tor p-pla p‖ₑ * W (tk p) ∂μ.variation.prod (ν.restrict C)) +
        4 * ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) *
          (∫⁻ p, ‖pla p‖ₑ * referencePlanar_steinerWeight κ' (R • out p)
            ∂μ.variation.prod (ν.restrict C)) +
        (∫⁻ z, referencePlanar_steinerWeight κ (R • z)
          ∂(pinnedHistoryPushforward μ (ν.restrict Cᶜ) pla pk).variation) := by
  intro T n Y X z pos u v d e out tor pla μ ν C W tk pk hOut hTor hPla hTi hPi
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  have hC : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  let sig p := referenceUV_liftSign (referenceUV_wrapImages T anchor (out p))
  have hTorus : nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D zIn j L)
      A pick H root χ ψ dirs keepSource anchor U factor =
      pinnedHistoryPushforward μ (ν.restrict C) (fun p => sig p * tor p) tk := by
    unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
    change pinnedHistoryPushforward μ (Measure.pi fun _ : Fin n =>
      (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) _ _ = _
    rw [← Measure.restrict_pi_pi]
    rfl
  have hPlane : nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j zIn)
      A pick H root χ ψ dirs keepSource anchor U factor = pinnedHistoryPushforward μ ν pla pk := by
    unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
    change pinnedHistoryPushforward μ ν (fun p => 1 * pla p) pk = _
    simp only [one_mul]
  rw [hTorus, hPlane]
  exact wardPinnedHistory_signedWrap_variation_le_with_noncentral μ ν T R κ κ' hR hκ hReserve
    anchor out hOut tor pla hTor hPla hC hTi hPi

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
