-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Production
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BareProduction
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarWord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartImageMemberProduction

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8ProductionCapsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The selected short reserves supply the two inverse rows on the
receiving frame. The bare production and corrected outer activities then
give the ordered source coefficient separately at every relative image. -/
theorem s8Stopped_bareImageCoordinates_of_selectedShortCaps_and_outerActivities
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) {rate pressure : ℝ} (hShort : S8SelectedShortCaps S rate pressure)
    (hChartScale : S.s.val ≤ (vacuumPlanarAbsorbedChartMass_of_supportBound
      S.support.val pressure S.support.property hShort.pressure_pos).choose)
    (hScale : S.s.val ≤ (physicalT3_uvBulkSource_eq_bareImage_of_memberCaps
      F W hL hP S.support.property).choose) :
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
    let O := S.P.O p.i p.y
    let K := S.P.K p.i
    ∀ {κ s Ci Cg Cp Ci' Cg' Cp' : ℝ}
    {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge)
    (I : Finset (Fin (2 * p.G.modes))) (hI : 2 ≤ I.card) (hEven : Even I.card)
    (a c : {x : ℝ // 0 < x}) {ρ : ℝ} (hρ : 0 < ρ)
    {ρm : NNReal} (hρm : 0 < ρm) {B : ℝ≥0∞} (hB : B < ⊤)
    {R dOrd δ : ℝ} (hR : 0 < R)
    (hAct : VacuumPlanarSelectedActivitiesAt p.cert K S.P.packingSize (S.P.packing p.i) p.sites p.y O a c κ ρ ρm B R dOrd δ p.T (marks 0))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel p.cert K S.P.packingSize (S.P.packing p.i) 1 p.sites p.y) a c ≠ ⊤)
    (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope p.cert K S.P.packingSize (S.P.packing p.i) p.sites p.y) a c ≠ ⊤)
    (hs : s = infraredScale O.shell 0) (hs₁ : s ≤ 1)
    (hSpatial : κ * Real.sqrt s ≤ a.val) (hδ : 0 ≤ δ)
    (hSelectedShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (hBudget : VacuumPlanarSelectedNumericalBudgets s c.val ρ δ Ci Cg Ci' Cg' Cp'),
    let V := (movingFirstStepPhysicalInteraction p.cert S.P.packingSize (S.P.packing p.i)
      K p.y p.sites a c (movingNativeScale O.shell.dStar) O.shell.p
      (physicalT2_nativeSeparated O) hK).toJetKernel
    let U : SourceWord → Raw := fun w => match w with
      | [] => (coefficientRgCompensatedInitialInteraction V O.shell.dStar.val p.y.val).value
      | f :: fs => firstStepOrderedSourceEndpoint
          (movingFirstStepBulkKernel p.cert K S.P.packingSize (S.P.packing p.i) p.sites p.y)
          O.shell.p (f,fs)
    let A := movingNativeChart O
    let proj := ExteriorAlgebra.map (p.G.projection (physicalNativeShellChart A) 0)
    let H k := Σ owner : Fin (m+1) → Fin (k+1),
      Σ v : VacuumPlanarTuple p.T marks owner, PhysicalFieldBarePlanarHistory v.val.1 p.G.modes
    let row k (x : H k) := physicalFieldBarePlanarCutoffRow (F.D.slice β) β p.ξ.val K.weights
      p.G p.frame O marks x.1 x.2.1 x.2.2 0 I
    ∀ γ : Fin m → rgPeriodLattice p.T.basis,
      (monomialBasis p.G.modes).coord I
        (proj ((physicalKernelGrid p.G A).source 0
          (physicalNativeUVBulkSource O U (List.ofFn (vacuumLiftedSourceEdge p.T marks γ))))) =
        ∑' k, ∑' x : {x : H k // x.2.1.val.2 = γ}, row k x.val := by
  obtain ⟨u,mBare,aBare,Lbare,Mbare,hmBare,haBare,hBare⟩ :=
    s8Stopped_bareProduction_of_absorbedChartCap hL hP S hShort.pressure_pos
      hShort.pressure hChartScale
  obtain ⟨M₀,_,_,_,hM₀,_,_,_,hInverse,_⟩ := hShort.covariance
  have hProd := s8Stopped_bareImageCoordinates_of_memberScaleCap_and_productionCaps hL hP S hScale
  filter_upwards [hProd,hBare] with β hProd hBare
  intro Nseed p O K κ s Ci Cg Cp Ci' Cg' Cp' m marks I hI hEven
    a c ρ hρ ρm hρm B hB R dOrd δ hR hAct hK hE hs hs₁ hSpatial hδ hSelectedShell hBudget
    V U A proj H row γ
  obtain ⟨white,black,hGram,hdet,hlocal,hmass,hRootBare⟩ := hBare p
  have hEvenKernel := K.movingExternalKernel_even_of_profile p.y
    (by rw [S.P.scale_eq, S.P.weight_eq p.i]; exact S.P.small p.i)
    (fun k => by rw [S.P.weight_eq p.i]; exact S.P.external_eq p.i p.y k)
  let fz : Σ f : DressedDispersionSourceFastFamily, DressedSourceParameter f.s₀.val f.bStar :=
    ⟨p.frame.family,p.frame.member⟩
  let yz : Σ f : DressedDispersionSourceFastFamily, DressedSourceParameter f.s₀.val f.bStar :=
    ⟨S.P.fast p.i,p.y⟩
  have hFrame : fz = yz := by
    apply Sigma.ext p.hf
    have h := eqRec_heq (φ := fun f => DressedSourceParameter f.s₀.val f.bStar) p.hf p.frame.member
    exact h.symm.trans (heq_of_eq p.member_eq)
  let Inv (z : Σ f : DressedDispersionSourceFastFamily, DressedSourceParameter f.s₀.val f.bStar) :=
    VacuumPlanarMemberInverseReserves (sourceFastSetup z.1 z.2) O M₀
  have hInv : Inv fz := hFrame.symm ▸ hInverse p.i p.y
  exact hProd p hEvenKernel M₀ hM₀.le hInv marks I hI hEven white black hGram
    Lbare (Mbare p.i) mBare aBare hmBare haBare hdet hlocal hmass hRootBare a c hρ hρm hB hR
    hAct hK hE hs hs₁ hSpatial hδ hSelectedShell hBudget γ

end TiltedIsing.Impl.RG.Packet3
