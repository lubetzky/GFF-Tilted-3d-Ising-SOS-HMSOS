-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSpectralInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBudgetInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedCovarianceFourier
import Mathlib.Tactic

/-! # The stencil input on the selected long-native datum -/

public section

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The stencil selector cap and seed floor give the normalized stencil remainder required by
the all-orders Markov estimate, on the joint datum's selected frame and physical covariance. -/
theorem uvSectionLongNativeStencilInput_of_caps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (Nsite : ℕ) (lo η : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η)
    (hCaps : UVSectionLongNativeStencilCaps d Nsite lo η hH hlo hη)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed) :
    ∃ M : ℝ, 0 < M ∧
      let V := (Fintype.card X[d.T] : ℝ)
      let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
      let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
      V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M ∧
        V⁻¹ * (∑ χ : χs,
          ‖kasteleynSymbol (P.K d.i).weights
              (torusFirstStepActualModeMomentum d.G.twist χ) * symbol χ - 1‖) ≤ (η / 4)^2 := by
  classical
  let hProducer := physicalVacuumTorusStencil_selectCap_of_supportBound
    (B := support) (H := H) (lo := lo) (η := η) d.hSupport hH hlo hη
  obtain ⟨_, hStencilFor⟩ := Classical.choose_spec hProducer
  obtain ⟨M, hM, hMass⟩ := hStencilFor P.C s hCaps.1
  have hSize := uvSectionLongNativeStencilSize_of_caps_and_seedFloor d Nsite lo η hH hlo hη
    hCaps hSeed
  generalize hfr : d.frame = frame
  have hFrameFamily : frame.family = P.fast d.i := by
    cases hfr
    exact d.hFrameFamily
  have hFrameMember : Eq.mp
      (congrArg (fun z : DressedDispersionSourceFastFamily =>
        DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) hFrameFamily |>.trans
        (congrArg₂ DressedSourceParameter d.hScale d.hStar)) frame.member = d.y := by
    cases hfr
    exact d.hFrameMember
  cases frame with
  | mk family member discarded order J q scale hscale =>
    change family = P.fast d.i at hFrameFamily
    subst family
    have hScale' : (P.fast d.i).s₀.val = s.val := by
      simpa only [DressedDispersionSourceFastFamily.toSmall] using d.hScale
    have hStar' : (P.fast d.i).bStar = b := by
      simpa only [DressedDispersionSourceFastFamily.toSmall] using d.hStar
    let e := congrArg₂ DressedSourceParameter hScale' hStar'
    have hMember' : Eq.mp e member = d.y := by
      simpa only [e, hScale', hStar', DressedDispersionSourceFastFamily.toSmall]
        using hFrameMember
    cases hScale'
    cases hStar'
    change member = d.y at hMember'
    subst member
    have hO : S2PhysicalChart (P.fast d.i) d.y (P.O d.i d.y) := P.chart d.i d.y
    have hWeight : (P.fast d.i).source.chart =
        kasteleynFamilyChart (P.K d.i).weights := by
      simpa only [P.weight_eq d.i] using
        (show (P.fast d.i).source.chart = kasteleynFamilyChart d.i.val from rfl)
    have hMu : (sourceFastSetup (P.fast d.i) d.y).mu =
        kasteleynSymbol (P.K d.i).weights := by
      rw [P.weight_eq d.i]
      exact kasteleynMovingFastFamilyOf_mu d.i.val (P.Wt d.i) s b P.hb
        (P.hs d.i) (P.hbScale d.i) d.y
    have hSupport : firstStepFamilyMovingSupportConstant (P.fast d.i).source ≤ support := by
      change firstStepFamilyMovingSupportConstant
        (kasteleynDressedDispersionSourceWith d.i.val (P.Wt d.i)) ≤ support
      rw [P.support_eq d.i]
    have hScale : (P.fast d.i).s₀ = s := by rfl
    have hCovariance : ∀ x, (P.K d.i).covariance.kernel d.y x =
        dressedSourceFastSpatialMatrixElement (P.fast d.i) d.y x :=
      P.covariance_eq d.i d.y
    have hStencil := hMass d.G
      ⟨P.fast d.i, d.y, discarded, order, J, q, scale, hscale⟩
      (P.O d.i d.y) (P.K d.i).weights (P.K d.i)
      hWeight hMu hSupport hScale hO hCovariance d.hTShape hSize 0
    let V := (Fintype.card X[d.T] : ℝ)
    let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
    let symbol := uvTaggedNativeFastSample d.G
      ⟨P.fast d.i, d.y, discarded, order, J, q, scale, hscale⟩ (P.O d.i d.y) 1
    have hsymbol (χ : χs) : symbol χ =
        physicalTorusUVNativeFastSymbol
          (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) 0
          (torusFirstStepActualModeMomentum d.G.twist χ) := by
      exact uvTaggedNativeFastSample_one d.G
        ⟨P.fast d.i, d.y, discarded, order, J, q, scale, hscale⟩
        (P.O d.i d.y) hO χ
    refine ⟨M, hM, ?_, ?_⟩
    · simpa only [V, χs, symbol, hsymbol] using hStencil.1
    · simpa only [V, χs, symbol, hsymbol] using hStencil.2

end TiltedIsing.Impl.RG.Packet3
