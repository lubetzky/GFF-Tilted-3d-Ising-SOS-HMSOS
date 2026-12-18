-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedImageLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedPhysicalSection

/-! # Signed UV pair coefficients on the section containing the released positions -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Read the original released pair at its two ordered plane positions.
The physical slow covariance contributes the finite section power, the
nonprincipal images based at these positions, and the plane first exits.
The signed outgoing factors are evaluated at the actual lifted sites. -/
theorem uvTaggedReleasedPairRow_eq_liftedSection_add_images_add_exits
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : HexCoord) (i j : Fin (Fintype.card X[T])) (k : ℕ)
    (p : UVTaggedReleasedPairAddress T d)
    (hp : (out p.1.1).2 = false ∧ (out p.2.1).2 = true)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let o := physicalT3UVMatchedSiteLift T root
    let z := p.liftedPositions out o
    ∀ (hx : z.1 ∈ V) (hy : z.2 ∈ V),
      let R := torusFirstStepModeCoordinates
      let x : V := ⟨z.1, hx⟩
      let y : V := ⟨z.2, hy⟩
      let B := physicalT3OuterSiteLine cut G.twist r 1
        (o (rgBerezinCoordinateIndex T i)) (R.symm x.val) (0 : Γ[T])
      let W := physicalT3OuterSiteLine cut G.twist r 0
        (o (rgBerezinCoordinateIndex T j)) (R.symm y.val) (0 : Γ[T])
      let τ := G.flavorTwist O
      let P := sourceFastSetup S.family S.member
      let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
      let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
      let J := vacuumPlanarSpatial_windowCompensator P V ix
      let A := physicalT3UVPlaneInsertion P O true
      let K := physicalT3NeumannInsertion C J true
      let I w := ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x)
      let L w := ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), y)
      let loc := physicalT3CorrectionSectionCoord ix
      let Δ := x.val - y.val
      let f w (v : Pt) := physicalT3PlanePowers A
        (fun a => g.value a ((jetWhiteLabel w, JetMultiIndex.zero), 0))
        k ((jetBlackLabel w, JetMultiIndex.zero), v)
      let exit w t := physicalT3UVSectionExit P O ix true
        (physicalT3PlanePowers A (fun a => g.value a (loc (L w))) t)
      uvTaggedReleasedPairRow G S O cut r out o i j k p =
        B * (∑ w : Fin 2, τ w Δ * ((C * (-(J.transpose * C)) ^ k) (I w) (L w) +
          firstStepImageRemainder Γ[T] ((τ w).compAddMonoidHom Γ[T].subtype) (f w) Δ +
          ∑ t : Fin k, (((K ^ t.val) *ᵥ exit w (k - (t.val + 1))) (I w)))) * W := by
  intro o z hx hy R x y B W τ P g C J A K I L loc Δ f exit
  calc
    _ = B * uvTaggedReleasedPairing G S O k (x.val : Q[T]) (y.val : Q[T]) * W :=
      uvTaggedReleasedPairRow_eq_pairing_at_liftedPositions G S O cut r out o
        (physicalT3_uvMatchedSiteLift_project T root) i j k p hp
    _ = _ := congrArg (fun pair => B * pair * W)
      (uvTaggedReleasedPairing_eq_section_add_images_add_exits G S O hO hM hC ix k x y)

/-- The two compatible zero-image slots of a short row recover the
original ordered plane positions at the fixed physical pin. The section
can contain both positions even if they coincide or one is the root. -/
theorem UVTaggedReleasedPairAddress.liftedPositions_zero_eq_of_short
    {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (a b : Fin (2 * d)) (root xb xw : HexCoord)
    (hb : (xb : X[T]) = (out a).1) (hw : (xw : X[T]) = (out b).1)
    (hxb : momentumNorm (rgIntegerDisplacement (xb - root)) < vacuumTreeSystole T / 4)
    (hxw : momentumNorm (rgIntegerDisplacement (xw - root)) < vacuumTreeSystole T / 4) :
    (UVTaggedReleasedPairAddress.liftedPositions (T := T) ((a, 0), (b, 0)) out
      (physicalT3UVMatchedSiteLift T root)) =
      (torusFirstStepModeCoordinates xb, torusFirstStepModeCoordinates xw) := by
  unfold UVTaggedReleasedPairAddress.liftedPositions
  rw [← hb, ← hw, physicalT3_uvMatchedSiteLift_eq_of_short T root xb hxb,
    physicalT3_uvMatchedSiteLift_eq_of_short T root xw hxw]
  exact Prod.ext (sub_zero _) (add_zero _)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
