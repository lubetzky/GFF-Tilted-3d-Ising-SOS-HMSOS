-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPhysicalInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPhysicalPrices
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedSection

/-! # Complete owner coordinates on eventual physical UV windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 Filter PhysicalT3Successor
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvSectionS8Window_eventually_ownerPositions {A : Type} [Fintype A]
    (owner : A → HexCoord) (sites : ℕ ≃ Pt) :
    ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      ∀ (q : A) (c : Bool),
        (uvSectionS8WindowLayoutOfPatch sites t).x
          ((uvSectionS8WindowLayoutOfPatch sites t).loc (owner q, c)) =
          torusFirstStepModeCoordinates (owner q) := by
  let required : Finset HexVertex := Finset.univ.image fun z : A × Bool =>
    firstTreePatchVertexEquiv (owner z.1, z.2)
  have hWindow : ∀ᶠ patch : Finset HexVertex in atTop, required ⊆ patch :=
    eventually_ge_atTop required
  refine (hWindow.prod_inr (atTop : Filter ℕ)).mono ?_
  intro t ht q c
  have hv : (owner q, c) ∈ uvSectionS8WindowPatch t :=
    Finset.mem_image.mpr ⟨firstTreePatchVertexEquiv (owner q, c),
      ht (Finset.mem_image_of_mem _ (Finset.mem_univ (q, c))), Equiv.symm_apply_apply _ _⟩
  exact (uvSectionS8WindowLayoutOfPatch sites t).hsite _ hv

/-- At fixed torus the patch window eventually contains both vertices of
every quotient owner. The layout then has the actual owner coordinates for
the finite-inverse selected-line estimate. -/
theorem uvSectionS8PhysicalWindow_eventually_ownerPositions
    (T : RGTorusShape) (sites : ℕ ≃ Pt) :
    ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      let layout := uvSectionS8WindowLayoutOfPatch sites t
      ∀ (q : X[T]) (c : Bool),
        layout.x (layout.loc (uvSectionOwners T 0 q, c)) =
          torusFirstStepModeCoordinates (uvSectionOwners T 0 q) :=
  uvSectionS8Window_eventually_ownerPositions (uvSectionOwners T 0) sites

/-- The actual finite principal covariance has the selected-line price
on eventual windows, using the owner geometry of the physical datum. -/
theorem uvSectionS8PrincipalFiniteData_selectedLine_eventually_of_rate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) {a κ Ci Cg : ℝ} :
    let O := P.O d.i d.y
    let P₀ := sourceFastSetup (P.fast d.i) d.y
    JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P₀.s0.val Ci Cg →
    0 ≤ a → 2*a ≤ κ * Real.sqrt P₀.s0.val →
    a ≤ P.C.externalExponent → a ≤ P.C.rowExponent →
    6 * Fintype.card JetLeg * Ci * ‖P₀.y‖ < 1 →
    ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      ∀ root : QuotientHexVertex (rgPeriodLattice d.T.basis), (∑' v, vacuumTorusSelectedSupportLine d.T a
        (uvSectionS8PrincipalFiniteData d t).1 root v) ≤
        ENNReal.ofReal (4 * (P.C.rowMass +
          (Fintype.card JetLeg * (Real.sqrt P.C.scale * P.C.externalMass)) *
          (Fintype.card JetLeg * (Ci / P₀.s0.val)) *
          (Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass)) *
          (1 - 6 * Fintype.card JetLeg * Ci * ‖P₀.y‖)⁻¹)) := by
  intro O P₀ H ha hrate hExt hRow hsmall
  filter_upwards [uvSectionS8PhysicalWindow_eventually_ownerPositions d.T d.sites] with t ht
  let V := uvFieldPlanarSectionSites d.sites t.1
  let ix : Fin (Fintype.card (JetLeg × V)) ≃ JetLeg × V := (Fintype.equivFin _).symm
  let layout := uvSectionS8WindowLayoutOfPatch d.sites t
  have h := uvPrincipalSectionSelectedLine_inverse_le_of_ownerPositions d.G.twist
    (uvSectionOwners d.T 0) (fun q => physicalT3_uvMatchedSiteLift_project d.T 0 q)
    P₀ O H ha hrate (P.K d.i) d.y hExt hRow ix layout.x layout.loc ht hsmall
  intro root
  refine le_trans (le_of_eq ?_) (h root)
  apply tsum_congr
  intro v
  congr 1

end TiltedIsing.Impl.RG.Packet3
