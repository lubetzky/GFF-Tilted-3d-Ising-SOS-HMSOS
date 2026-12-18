-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTaylorMultiplicity
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceWindowLimit
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor

/-! # Labelled scalar readout under exhaustion of the moving outer window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge
open scoped Topology ENNReal

/-- The marked outer window converges in the scalar Taylor readout to
the first-integration part of the native ultraviolet response. The
window mask acts on complete input patches, including patches carrying
several of the labelled sources. The multiplicity factor keeps repeated
edge labels in the same Taylor convention at both ends. -/
theorem physicalT3_nativeUV_outerTaylor_tendsto_of_doubleSummable_and_markedNorm
    [LinearOrder FieldOccurrence] {I : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData I C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (z : I)
    (a c : {u : ℝ // 0 < u}) (ρ : NNReal) (hρ : 0 < ρ)
    {R : ℝ} (hR : 0 < R) (hSum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z R J)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L M sites z) a c ρ < ⊤)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) :
    Tendsto (fun W =>
      vacuumPlanarTaylorMultiplicity e *
        movingFirstStepMarkedWindowCoefficient Q K L M sites z ∅
          (coefficientRgSourceTupleMultiIndex e) W) atTop
      (𝓝 (coefficientRgSourceTaylorReadout
        (coefficientRgFirstStepUltravioletSource (movingFirstStepBulkKernel Q K L M sites z) E) e)) := by
  let μ := coefficientRgSourceTupleMultiIndex e
  have hμ : μ ≠ 0 := by
    intro h
    have hc := congrArg (fun k : FirstBulkSourceMultiIndex => k.toMultiset.card) h
    simp [μ, coefficientRgSourceTupleMultiIndex, Multiset.toFinsupp_toMultiset] at hc
  have hLim := movingFirstStepMarkedWindowCoefficient_tendsto_of_doubleSummable
    Q K L M sites z hR ∅ μ hμ (hSum μ.support)
  have hr : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  rw [vacuumPlanar_ultravioletReadout_eq_multiplicity _ E hr
    (coefficientRgUltraviolet_summable_of_markedNorm _ a c ρ hMarked E) e, mul_comm]
  exact hLim.const_mul _

end TiltedIsing.Impl.RG.Packet3
