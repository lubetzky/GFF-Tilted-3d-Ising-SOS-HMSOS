-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSingletonReceiving
import TiltedIsing.Impl.RG.DensityPositiveLagLocal
import TiltedIsing.Impl.RG.DensityPhysicalTrimPairing
import TiltedIsing.Impl.RG.DensityPhysicalTrimMass

/-! # The restored physical Y singleton passes the outgoing adapted test -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- With the incoming bilinear mass and the receiving disc mass, 
restoration yields the native adapted singleton pairing in physical units. -/
theorem p8YPrepared_singleton_tested_succ_of_contact_and_discMass :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched) (j : ℕ) (e : CoefficientRgEdge)
      {κ ρ : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ →
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let K := sourceRGRawNormalize (T.prescription.normalization j)
      (orderedField (B.paired j) (B.sourcePrepared j) [e])
    let mass := Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell (j+1)) 0 z *
        ‖K z.1 z.2.1 (fun i => z.2.2 i + anchor e)‖
    SourceRGRawExteriorField K →
    sourceBilinearMass κ (infraredScale T.native.shell j) (bilinear e K) < ⊤ → mass →
    (∀ i t, B.source (j+1) e i t =
      (1 + (B.history (j+1)).2)⁻¹ * B.bilinearRead j e i t) →
    ∀ (k : ℕ) (φ : JetLowFamily Real.pi (2*k+2)),
      (∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) →
      (∑ α, ∑' x, K (2*k+2) α x * ∏ t, φ.jetValue t (α t) (x t)) =
        (∑ α, ∑' x, T.signedLatticeReadout (j+1) (2*k+2) α x ![e] *
          ∏ t, φ.jetValue t (α t) (x t)) →
      (∑ α, ∑' x, B.sourcePrepared (j+1) [e] (2*k+2) α x * ∏ t, φ.jetValue t (α t) (x t)) =
        ∑ α, ∑' x, T.signedLatticeReadout (j+1) (2*k+2) α x ![e] *
          ∏ t, φ.jetValue t (α t) (x t) := by
  let A := movingNativeChart T.outer
  obtain ⟨cap, hcap, hTrim⟩ := physicalSourceR_discMass_of_bilinearMass_uniform
  refine ⟨cap, hcap, ?_⟩
  intro hT j e κ ρ hκ hcap hρ B D K mass hK hBilinear hNext hContact k φ hφ hNative
  have hout : 0 < infraredScale T.native.shell (j+1) :=
    div_pos T.native.shell.dStar.property (by positivity)
  let U : Raw := fun n α x => K n α (fun i => x i + anchor e)
  let W : Raw := fun n α x => D.sourceR (j+1) e K n α (fun i => x i + anchor e)
  have hTrimMass := hTrim A hκ hcap hρ j e K hK hBilinear hNext
  have hU := sourceRGRawRows_summable_of_discMass hκ.le hρ hout U hNext
  have hW := sourceRGRawRows_summable_of_discMass hκ.le hρ hout W hTrimMass
  have hAbs (l : ℕ) (α : Fin (2*l+2) → JetLeg) : Summable (K (2*l+2) α) := by
    let τ := Equiv.addRight (fun _ : Fin (2*l+2) => -anchor e)
    refine ((hU l α).comp_injective τ.injective).congr (fun x => ?_)
    change K (2*l+2) α (fun i => x i + -anchor e + anchor e) = K (2*l+2) α x
    simp only [add_assoc, neg_add_cancel, add_zero]
  have hCentered := physicalSourceR_centeredPairing_of_bilinearMass_atWeight A
    hκ j e K hK hAbs hBilinear
  have hP := p8YPrepared_singleton_eq_restored_of_contact T hT j e hK hContact
  change B.sourcePrepared (j+1) [e] = sourceRGRawRestoreMarkedRepresentative (anchor e) K W at hP
  rw [hP, ← physicalSourceR_add_contact_eq_restoreMarkedRepresentative D (j+1) e K hK]
  exact (physicalSourceR_add_contact_fullTest_of_centered A (j+1) e K hK k
    (hAbs k) (hW k) hCentered φ hφ).trans hNative

end TiltedIsing.Impl.RG
