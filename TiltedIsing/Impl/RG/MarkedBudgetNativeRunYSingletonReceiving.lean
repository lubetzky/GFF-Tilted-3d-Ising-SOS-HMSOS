-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSingletonContact
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeStep
import TiltedIsing.Impl.RG.DensityPositiveLagLocal
import TiltedIsing.Impl.RG.DensityUnitNormalizedTrim
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSourceRecurrence
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceProjectionTransport

/-! # Recover the full physical singleton receiving test -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

/-- The centered test and the local bilinear read restore every full
adapted test of the untrimmed singleton on the same receiving shell. -/
theorem physicalSourceR_add_contact_fullTest_of_centered
    (A : AdaptedInfraredCutoffData) (j : ℕ) (e : CoefficientRgEdge) (K : Raw)
    (hK : SourceRGRawExteriorField K) (k : ℕ) :
    let D := physicalNativeShellChart A
    let C := physicalKernelChart A false
    let Uc : Raw := fun n α x => K n α (fun i => x i + anchor e)
    let W : Raw := fun n α x => C.sourceR j e K n α (fun i => x i + anchor e)
    (∀ α, Summable (K (2*k+2) α)) →
    (∀ α, Summable (W (2*k+2) α)) →
    HmsosSampledSourceCenteredPairingAt D j W Uc →
    ∀ (φ : JetLowFamily Real.pi (2*k+2)),
      (∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, sourceRGRawAdd (C.sourceR j e K)
        (sourceLocal e (sourceRGRawBilinearReadout K)) (2*k+2) α x *
          ∏ t, φ.jetValue t (α t) (x t)) =
        ∑ α, ∑' x, K (2*k+2) α x * ∏ t, φ.jetValue t (α t) (x t) := by
  intro D C Uc W hRows hTrim hCenter φ hφ
  rw [physicalSourceR_add_contact_eq_restoreMarkedRepresentative C j e K hK]
  have h := hCenter k (sourceRGMarkedLowFamily φ (anchor e)) le_rfl hφ
  exact (sourceRGRawFullLowTest_pairing_of_markedContact (anchor e) K W k φ hRows hTrim
    (fun α => (h.1 α).symm) h.2.symm).2.symm

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The actual physical singleton is the representative restored with
the black–white coefficient of its own normalized signed field. -/
theorem p8YPrepared_singleton_eq_restored_of_contact
    (hT : T.IsMatched) (j : ℕ) (e : CoefficientRgEdge) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let K := sourceRGRawNormalize (T.prescription.normalization j)
      (orderedField (B.paired j) (B.sourcePrepared j) [e])
    SourceRGRawExteriorField K →
    (∀ i t, B.source (j+1) e i t =
      (1 + (B.history (j+1)).2)⁻¹ * B.bilinearRead j e i t) →
    B.sourcePrepared (j+1) [e] =
      sourceRGRawRestoreMarkedRepresentative (anchor e) K
        (fun n α x => D.sourceR (j+1) e K n α (fun i => x i + anchor e)) := by
  intro B D K hExterior hContact
  have hz : 1 + (B.history (j+1)).2 = T.prescription.normalization j := by
    change 1 + KernelChart.z (B.state (j+1)).1 = _
    rw [(p8YPhysical_state_of_isMatched T hT (j+1)).1,
      T.nativeState_ratio_eq hT (j+1), T.prescription_normalization_eq]
  have hRead : B.source (j+1) e = sourceRGRawBilinearReadout K := by
    funext i t
    rw [hContact i t, hz, Item5PrimitivePrefix.bilinearRead, item5_bilinearSymbol_zero]
    let a : Fin 2 → JetLeg := ![(jetBlackLabel i, JetMultiIndex.zero), (jetWhiteLabel t, JetMultiIndex.zero)]
    have ha : (fun l => ((![jetBlackLabel i, jetWhiteLabel t] : Fin 2 → Fin 4) l,
        JetMultiIndex.zero)) = a := by
      funext l
      fin_cases l <;> rfl
    change (T.prescription.normalization j)⁻¹ *
      (∑' x : Fin 2 → Pt, orderedField (B.paired j) (B.sourcePrepared j) [e] 2
        (fun l => ((![jetBlackLabel i, jetWhiteLabel t] : Fin 2 → Fin 4) l, JetMultiIndex.zero))
        (fun l => x l + anchor e)) =
      sourceRGRawBilinearReadout K i t
    simp only [ha, sourceRGRawBilinearReadout, K, sourceRGRawNormalize, Nat.reduceDiv, pow_one, tsum_mul_left]
    congr 1
    exact (Equiv.addRight (fun _ : Fin 2 => anchor e)).tsum_eq
      (orderedField (B.paired j) (B.sourcePrepared j) [e] 2 a)
  have hRestore := p8YPhysicalPrepared_succ_singleton_of_isMatched T hT j e
  change B.sourcePrepared (j+1) [e] = _ at hRestore
  rw [hRestore, hRead, ← KernelChart.sourceR_normalize,
    physicalSourceR_add_contact_eq_restoreMarkedRepresentative D (j+1) e K hExterior]

end TiltedIsing.Impl.RG
