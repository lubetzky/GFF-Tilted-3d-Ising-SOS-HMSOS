-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyNamedInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyPlaneExitPositiveReindex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitProvider
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSlottedSectionComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerBall
public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
import Mathlib.Tactic

/-! # The physical S-8 datum and its six rows on one selected member

Split out of `CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyPhysical`:
this file holds only the datum and the row definitions the Theorem 1 path uses; the two assembly
theorems, which are not faithful entry points, stay in the original module. -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private instance physicalS8OccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The permitted physical data supplied by the joint selector for one temperature and torus.
The frame and native equivalence are the selected member's data; the receiver radius is carried
through to the physical comparison. -/
structure UVSectionS8PhysicalDatum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (β : ℝ) where
  hβ : β ∈ F.betaRange
  ξ : Ξ
  hξ : ξ ∈ F.parameterRange
  Q : RGCoefficientSplitCertificate F β hβ ξ hξ
  i : W.weights
  y : DressedSourceParameter s.val b
  sites : ℕ ≃ HexCoord
  T : RGTorusShape
  hT : T ∈ F.tori
  G : CoefficientRgSampledPhysicalGrid T
  frame : LastModeMovingCoordinates T G.twist
  hFrameFamily : frame.family = P.fast i
  hScale : (P.fast i).toSmall.s₀.val = s.val
  hStar : (P.fast i).toSmall.bStar = b
  hFrameMember : Eq.mp
    (congrArg (fun z : DressedDispersionSourceFastFamily =>
      DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) hFrameFamily |>.trans
      (congrArg₂ DressedSourceParameter hScale hStar)) frame.member = y
  nativeSize : ℕ
  nativeIx : Fin nativeSize ≃ JetLeg × Q[T]
  receivingRadius : ℝ

/-- The actual derivative comparison for the joint member's selected data. -/
@[expose] noncomputable def uvSectionS8PhysicalComparison
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) : ℂ :=
  physicalT3UVSectionDerivativeComparison d.Q P d.i d.y d.sites d.hT d.G d.frame
    d.nativeIx d.receivingRadius (fun w => uvFieldPlanarSectionSites d.sites w.1) t k j

/-- The six signed history and image rows on the same physical section and patch. This is the
literal S-8 split: short first changes, long native, long principal, retained `none`, native
omission, and `Row_UZ - Row_U`. -/
@[expose] noncomputable def uvSectionS8PhysicalRowsAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (order : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) : Fin 6 → ℂ := by
  classical
  cases order with
  | zero => exact fun _ => 0
  | succ k =>
    let Fβ := F
    let V := uvFieldPlanarSectionSites d.sites t.1
    let patch := uvSectionS8WindowPatch t
    let layout := uvSectionS8WindowLayoutOfPatch d.sites t
    let n := layout.n
    let x := layout.x
    let loc := layout.loc
    let ix : Fin (Fintype.card (JetLeg × V)) ≃ JetLeg × V := (Fintype.equivFin _).symm
    let O := P.O d.i d.y
    let shellChart := physicalNativeShellChart (movingNativeChart O)
    let pairing := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let nativeCov := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
      d.receivingRadius d.G.sites 0
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V ix
    let sectionCov := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let A : Matrix (Fin (Fintype.card (JetLeg × V)))
        (Fin (Fintype.card (JetLeg × V))) ℂ := 1 + J.transpose * sectionCov
    let K : Matrix (Fin (Fintype.card (JetLeg × V)))
        (Fin (Fintype.card (JetLeg × V))) ℂ := sectionCov * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap
      ((1 + sectionCov * J.transpose)⁻¹ : Matrix (Fin (Fintype.card (JetLeg × V)))
        (Fin (Fintype.card (JetLeg × V))) ℂ) (A.transpose⁻¹)
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v =>
      (P.K d.i).covariance.kernel d.y (x u - x v)
    let B := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun u v => (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (x u - v.val))
    let W₀ := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun u v => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (v.val - x u))
    let L := firstStepGaussianLinearGeneratorMap B W₀
    let site : Matrix (Fin n) (Fin n) ℂ :=
      fast + Matrix.of (fun u v => ∑ a, ∑ b, B u a * K a b * W₀ v b)
    let lift := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
    let Bₙ (j₀ : Fin (Fintype.card X[d.T])) (a : Fin n) :=
      if a = loc (whiteVertex (lift j₀)) then
        torusFirstTreesWhiteSiteGauge d.G.twist (lift j₀) else 0
    let Wₙ (j₀ : Fin (Fintype.card X[d.T])) (a : Fin n) :=
      if a = loc (blackVertex (lift j₀)) then
        torusFirstTreesBlackSiteGauge d.G.twist (lift j₀) else 0
    let f := firstStepGaussianLinearGeneratorMap Bₙ Wₙ
    let principalCov := Matrix.of fun j₀ l₀ =>
      torusFirstTreesWhiteSiteGauge d.G.twist (lift j₀) *
        site (loc (whiteVertex (lift j₀))) (loc (blackVertex (lift l₀))) *
        torusFirstTreesBlackSiteGauge d.G.twist (lift l₀)
    let receive (p : Fin (Fintype.card X[d.T]) × Fin 2) (u : JetLeg × V) :=
      (R.comp L).comp f (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u)
    let receiveSection := uvFieldSectionImageReceiving d.G shellChart V
      (by
        simp [V, uvFieldPlanarSectionSites]) j.2.1 j.2.2 receive
    let history := UVNativeFieldHistory d.T k
    let histories : Finset history := Finset.univ.filter fun h =>
      ∀ v, h.val.1 v ∈ uvSectionEndpoints Fβ d.T 0 patch
    let Rcut := vacuumTreeSystole d.T / 4
    let length (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
      uvSectionFieldLength Fβ d.hT 0 σ h
    let xNative : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
    let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
      finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist shellChart)
        (j.2.1 i.succ).1 (j.2.2 i))
    let receiveNative (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p
        (j.2.1 i, xNative i) / gauge i
    let nativeRow (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
      uvFieldPrincipalHistoryRow Fβ β d.ξ d.hT (P.cut d.i) d.G.twist nativeCov
        receiveNative h σ
    let principalRow (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
      uvFieldPrincipalHistoryRow Fβ β d.ξ d.hT (P.cut d.i) d.G.twist principalCov
        receiveSection h σ
    let changes (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
      uvFieldPrincipalHistoryFirstChanges Fβ β d.ξ d.hT (P.cut d.i) d.G.twist
        nativeCov principalCov receiveNative receiveSection h σ
    let U₀ := uvNativeFieldEndpointWindow d.T t.1
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask d.Q P d.i d.y d.sites
      (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
    let U (q : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ q) []
    let kept := fun p : TorusFirstTreesPlanarInput => UVSectionKeep Fβ d.T 0 p
    let Zs := (vacuumPlanarWindowInputs patch).filter kept
    let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask d.Q P d.i d.y d.sites
      (uvPlanarFitsIn Zs)
    let UZ (q : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z q) []
    let omission := uvFieldPinAlternating d.G shellChart (fun n₀ α₀ x₀ =>
      ∑ h ∈ Finset.univ.filter (fun h : history =>
        (∀ v, h.val.1 v ∈ U₀) ∧
          ∃ v, h.val.1 v ∉ uvSectionEndpoints Fβ d.T 0 patch),
        uvNativeFieldHistoryRow Fβ β d.ξ d.hT d.G d.frame O d.nativeIx (P.cut d.i)
          d.receivingRadius h α₀ x₀) j
    let planeExit := uvFieldPlanarTaggedImageRow d.G shellChart pairing UZ (k + 1) j -
      uvFieldPlanarTaggedImageRow d.G shellChart pairing U (k + 1) j
    let shortRow := ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
      ∑ h ∈ histories, if (length σ h).any (fun L => decide (L < Rcut)) then changes σ h else 0
    let longNativeRow := ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
      ∑ h ∈ histories, if (length σ h).any (fun L => decide (Rcut ≤ L)) then nativeRow σ h else 0
    let longPrincipalRow := ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
      ∑ h ∈ histories, if (length σ h).any (fun L => decide (Rcut ≤ L)) then principalRow σ h else 0
    let exceptionalRow := ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
      ∑ h ∈ histories, if (length σ h).isNone then nativeRow σ h - principalRow σ h else 0
    exact Fin.cases shortRow <| Fin.cases longNativeRow <| Fin.cases longPrincipalRow <|
      Fin.cases exceptionalRow <| Fin.cases omission <| Fin.cases planeExit Fin.elim0

/-- Package the six physical rows for one permitted member datum. -/
@[expose] noncomputable def uvSectionS8PhysicalRowsOfDatum
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) : UVSectionS8PhysicalRows P Γ[d.T] where
  short := fun t k j => uvSectionS8PhysicalRowsAt d t k j 0
  longNative := fun t k j => uvSectionS8PhysicalRowsAt d t k j 1
  longPrincipal := fun t k j => uvSectionS8PhysicalRowsAt d t k j 2
  exceptional := fun t k j => uvSectionS8PhysicalRowsAt d t k j 3
  nativeOmission := fun t k j => uvSectionS8PhysicalRowsAt d t k j 4
  planeExit := fun t k j => uvSectionS8PhysicalRowsAt d t k j 5

end TiltedIsing.Impl.RG.Packet3
