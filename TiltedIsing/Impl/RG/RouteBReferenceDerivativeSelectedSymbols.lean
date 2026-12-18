-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedSymbol
public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryTrack
import TiltedIsing.Impl.Reference.NativeSeedTransfer

/-! # Sampled symbols on the selected derivative receiving track -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The pinned incoming Fourier read supplies the seed symbol on the same
derivative track that supplies the ordinary contact limits. -/
theorem packet9RouteB_selectedDerivativeSeedSymbol_of_finiteAt
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (band cap G : ℝ), 0 < band → 2*band < Real.pi → 0 < cap →
      ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧
      ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let base := packet9RouteBDerivativeSeedBase
        let D := packet7C3SelectedChart P i
        let bulkAt := bulk D (selectedOrdinaryUVEndpoint P i) g
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        ∀ {κK ρK : ℝ}, 0 ≤ κK → 0 < ρK →
          (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
          (bulkAt 0).FiniteAt κK ρK (infraredScale D.shell 0) →
          ∃ v : NativePositionWords base.2,
            let Y := nativePositionPlaneTrack base D g 1 0 v
            let L j := (nativePositionTrackLabels base j).2
            let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
            (∀ l : NativePositionLocalLabel 0,
              v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) ∧
            (∀ f (hf : 2 ≤ f) (he : Even f) (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
              HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
                (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin) f 0
                  (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E)) ∧
            PlaneLeafSymbolInv D (base.2.degree 0) (base.2.colors 0)
              (base.2.directions 0) (v 0) 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ))
              (bulkAt 0) ∧
            ∀ j,
              nativeJetPlaneFamilyMass ((L j).degree 0) κ ρ (R j) (R j)
                ((L j).directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g‖) ∧
              (∀ l, PlaneFlavourNeutral D ((L j).colors 0 l) ∨ Y j 0 l = 0) ∧
              (∀ lab : NativePositionLocalLabel 0,
                nativePositionShellTaylorContacts (L j) (nativePositionShellGeometryP D g j)
                  nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 lab -
                    nativePositionKineticContacts D g (j+1) 0 lab =
                      nativePositionPrescribedContacts D g 1 (j+1) 0 lab) := by
  obtain ⟨S₀,hS₀,HTrack⟩ := packet9RouteB_selectedDerivativeOrdinaryTrack_of_proposition10
    support hsupport hPrinted
  obtain ⟨S₁,hS₁,HIncoming⟩ := packet9RouteB_selectedIncomingSeed support 1 hsupport one_pos
  refine ⟨min S₀ S₁,lt_min hS₀ hS₁,?_⟩
  intro W b s P hs band cap G hband hπ hcap
  obtain ⟨κ,hκ,hκcap,ρ,hρ,hPrice,d,B,hd,hB,hTrack⟩ :=
    HTrack P (hs.trans (min_le_left ..)) cap G hcap
  obtain ⟨d₁,hd₁,hIncoming⟩ := HIncoming P (hs.trans (min_le_right ..)) band hband hπ
  refine ⟨κ,hκ,hκcap,ρ,hρ,hPrice,min d d₁,B,lt_min hd hd₁,hB,?_⟩
  intro i g hg base D bulkAt F hfin c hPin κK ρK hκK hρK hRat hFinite
  obtain ⟨_,v,hAtoms,hBare,hRun⟩ := hTrack i g (hg.trans_le (min_le_left ..)) F hPin
  refine ⟨v,hAtoms,hBare c hfin,?_,?_⟩
  · have hMass := (hRun 0).2.2.2.1.trans_lt ENNReal.ofReal_lt_top
    simp only [pow_zero, inv_one, nativePositionTrackLabels, nativePositionPlaneTrack] at hMass
    exact packet9RouteB_derivativeSeedSymbol_of_incomingRead P i g band c F hfin 0 v
      hκ (zero_lt_one.trans_le hρ) hκK hρK hPin hRat hFinite hAtoms (hBare c hfin) hMass
      (hRun 0).2.2.2.2.1 (hIncoming i g (hg.trans_le (min_le_right ..)) F hfin c hPin 0)
  · intro j
    exact (hRun j).2.2.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
