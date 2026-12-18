-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLiftedReceivingJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeUpperCoordinate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReleasedPairPhase
import TiltedIsing.Impl.RG.TorusFirstTreesLocalGauge
import Mathlib.Tactic.Ring

/-! # The lifted UV column in the physical plane parent's ordered site test -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The principal lifted receiving coefficient is a component of the
physical plane parent's ordered site test. The site line and inverse
absolute phase use the original image lift. The section power acts on
the common emitted generator, retaining the projected modes and the
requested flavour and charge. -/
theorem uvTaggedLiftedReceivingTerms_principal_eq_planeSiteReadout
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (black : Bool) (ω : Fin 2) (k : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : Fin 4 → JetLeg × Q[T]) (j : Fin 4) :
    let o := physicalT3UVMatchedSiteLift T root
    let c : Fin 2 := if black then 1 else 0
    let p := physicalT3OuterSiteLiftEquiv T c o (physicalT3_uvMatchedSiteLift_project T root) (q, γ)
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    let A := physicalNativeShellChart (movingNativeChart O)
    let emit := (uvQuarticSiteReadoutMap G u).comp
      ((G.projection A 0).comp (vacuumPlanarSpatial_gridEmit G O V ix))
    let K := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
      (vacuumPlanarSpatial_windowCompensator (sourceFastSetup S.family S.member) V ix) black
    ∀ hp : torusFirstStepModeCoordinates p ∈ V, (u j).1.1 = α →
      let x : V := ⟨torusFirstStepModeCoordinates p, hp⟩
      let l := ix.symm ((α, JetMultiIndex.zero), x)
      let scale := (absoluteSitePhase (G.flavorTwist O) α x.val)⁻¹ *
        physicalT3OuterSiteLine cut G.twist r c (o (rgBerezinCoordinateIndex T i)) p (0 : Γ[T])
      (uvTaggedLiftedReceivingTerms G S O cut r root i q γ black ω (u j).2 k ix).1 =
        scale * (((K ^ k) *ᵥ fun a => emit (vacuumPlanarSpatial_jetGenerator ix (ix a)) j) l) := by
  intro o c p α A emit K hp hj x l scale
  have hem (a : Fin m) : emit (vacuumPlanarSpatial_jetGenerator ix (ix a)) j =
      physicalT3AssignedSiteReadout G
        (G.projection A 0 (vacuumPlanarSpatial_gridEmit G O V ix
          (vacuumPlanarSpatial_jetGenerator ix (ix a)))) α (u j).2 := by
    change physicalT3AssignedSiteReadout G
      (G.projection A 0 (vacuumPlanarSpatial_gridEmit G O V ix
        (vacuumPlanarSpatial_jetGenerator ix (ix a)))) (u j).1.1 (u j).2 = _
    rw [hj]
  simp only [hem]
  unfold uvTaggedLiftedReceivingTerms
  exact congrArg Prod.fst (dite_eq_left hp)

/-- One black and one white receiving factor use reciprocal field and
volume units. Their two absolute phases give the original plane Fermi
phases at the individually lifted sites, even for different flavours. -/
theorem uvTaggedReceiving_patchPair_mul_eq_plane
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    (xb xw zb zw : HexCoord) (fb fw : Fin 2) {u : ℂ} (hu : u ≠ 0) :
    let R := torusFirstStepModeCoordinates
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let α := jetBlackLabel fb
    let β := jetWhiteLabel fw
    ((absoluteSitePhase (G.flavorTwist O) α (R zb))⁻¹ *
        physicalT3OuterSiteLine cut G.twist r 1 xb zb (0 : Γ[T])) *
      ((absoluteSitePhase (G.flavorTwist O) β (R zw))⁻¹ *
        physicalT3OuterSiteLine cut G.twist r 0 xw zw (0 : Γ[T])) =
      (torusFirstTreesWhiteSiteGauge G.twist xb *
        (u * f (R xb - R zb) * vacuumPlanarSpatial_jetPhase O.shell.p α (R zb))) *
      (torusFirstTreesBlackSiteGauge G.twist xw *
        (u⁻¹ * f (R zw - R xw) * vacuumPlanarSpatial_jetPhase O.shell.p β (R zw))) := by
  intro R f α β
  let τ := torusFirstStepOrientationCharacter G.twist
  let g := torusFirstStepModeGauge G.twist
  let tb := (absoluteSitePhase (G.flavorTwist O) α (R zb))⁻¹
  let tw := (absoluteSitePhase (G.flavorTwist O) β (R zw))⁻¹
  let B := physicalT3OuterSiteLine cut G.twist r 1 xb zb (0 : Γ[T])
  let W := physicalT3OuterSiteLine cut G.twist r 0 xw zw (0 : Γ[T])
  have hzero (p : ℝ × ℝ) : sourceMomentumDot p (rgIntegerDisplacement 0) = 0 := by
    simp [sourceMomentumDot, rgIntegerDisplacement]
  have hb : τ (R zb) * tb = vacuumPlanarSpatial_jetPhase O.shell.p α (R zb) := by
    have hpar : α.val % 2 = 0 := by dsimp only [α]; simp [jetBlackLabel]
    have hf : infraredLabelFlavor α = fb := by dsimp only [α]; fin_cases fb <;> decide
    have h := physicalT3_releasedPair_orientation_mul_twist_eq_fermiPhase G O fb (R zb) 0
    simpa only [tb, absoluteSitePhase, hpar, hf, ite_true, inv_inv, AddChar.map_zero_eq_one,
      inv_one, mul_one, sub_zero, infraredFermiPhase, vacuumPlanarSpatial_jetPhase,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hzero, Complex.ofReal_zero, add_zero, α, τ] using h
  have hw : (τ (R zw))⁻¹ * tw = vacuumPlanarSpatial_jetPhase O.shell.p β (R zw) := by
    have hpar : β.val % 2 ≠ 0 := by dsimp only [β]; simp [jetWhiteLabel]
    have hf : infraredLabelFlavor β = fw := by dsimp only [β]; fin_cases fw <;> decide
    have h := physicalT3_releasedPair_orientation_mul_twist_eq_fermiPhase G O fw 0 (R zw)
    simpa only [tw, absoluteSitePhase, hpar, hf, ite_false, AddChar.map_zero_eq_one,
      one_mul, zero_sub, AddChar.map_neg_eq_inv, infraredFermiPhase, vacuumPlanarSpatial_jetPhase,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hzero, Complex.ofReal_zero, zero_add, β, τ] using h
  have hleg : B * W = g * (((τ (R xb))⁻¹ * τ (R zb) * f (R xb - R zb)) *
      (((τ (R zw))⁻¹ * τ (R xw)) * f (R zw - R xw))) := by
    simpa only [B, W, τ, R, f, g, ZeroMemClass.coe_zero, AddChar.map_zero_eq_one,
      one_mul, add_zero, map_sub] using
      physicalT3_outerSiteLine_blackWhite_mul_eq_gauge cut G.twist hr xb xw zb zw
        (0 : Γ[T]) (0 : Γ[T])
  change (tb * B) * (tw * W) = _
  calc
    _ = (B * W) * (tb * tw) := by ring
    _ = (g * ((τ (R xb))⁻¹ * τ (R xw))) * (f (R xb - R zb) * f (R zw - R xw)) *
        ((τ (R zb) * tb) * ((τ (R zw))⁻¹ * tw)) := by rw [hleg]; ring
    _ = _ := by
      rw [hb, hw]
      unfold torusFirstTreesWhiteSiteGauge torusFirstTreesBlackSiteGauge
      change _ = ((τ (R xb))⁻¹ *
        (u * f (R xb - R zb) * vacuumPlanarSpatial_jetPhase O.shell.p α (R zb))) *
          ((g * τ (R xw)) *
            (u⁻¹ * f (R zw - R xw) * vacuumPlanarSpatial_jetPhase O.shell.p β (R zw)))
      rw [show (f (R xb - R zb) * f (R zw - R xw)) =
        (u * u⁻¹) * (f (R xb - R zb) * f (R zw - R xw)) by rw [mul_inv_cancel₀ hu, one_mul]]
      ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
