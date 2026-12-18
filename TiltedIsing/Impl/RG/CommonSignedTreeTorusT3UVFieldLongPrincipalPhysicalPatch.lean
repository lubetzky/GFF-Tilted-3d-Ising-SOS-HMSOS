-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPhysicalWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalAllocatedPrice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPhysicalPrices
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalInversePrices

/-! # Patch pricing at the physical S-8 finite inverse -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51 Filter PhysicalT3Successor
open scoped Classical

local notation "Window" => ℕ × Finset HexVertex
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The kept histories have the finite inverse patch price on the literal S-8
principal covariance. A single eventual owner window works for every order. -/
theorem uvSectionS8PrincipalFiniteData_patchPrice_eventually_of_reserves
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    (chart : ∀ p : TorusFirstTreesInput d.T J[d.T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    (hsys : ∀ r : Fin 3,
      momentumNorm (rgIntegerDisplacement (honeycombOffset r)) < vacuumTreeSystole d.T / 2)
    {a κ Ci Cg α η scale : ℝ} (hα : 0 < α) (hη : 0 < η) (hscale : 0 < scale) :
    let fast := P.fast d.i
    let P₀ := sourceFastSetup fast d.y
    let e₀ := Fintype.card JetLeg * (Real.sqrt P.C.scale * P.C.externalMass) *
      Real.sqrt (Cg * P₀.s0.val)
    let N := 1 - 6 * Fintype.card JetLeg * Ci * ‖P₀.y‖
    let e₁ := Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass) *
      (Real.sqrt (Cg * P₀.s0.val) * N⁻¹)
    let radius := firstStepFamilyMovingSupportConstant fast.source * fast.s₀.val
    let loss := Real.sqrt (16 * (2*radius)^2 / (2*Real.pi)^2)
    P₀.mu = kasteleynSymbol d.i.val →
    (∀ v : Fin 2, ‖Complex.equivRealProd (fast.source.chart.p v)‖ + 2*radius < Real.pi) →
    JetKernelTreeShellControl (sourceRGShellPairing (P.O d.i d.y)
      (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0)) κ P₀.s0.val Ci Cg →
    0 ≤ a → 2*a ≤ κ * Real.sqrt P₀.s0.val → a ≤ P.C.externalExponent → 0 < N →
    3*e₀*scale ≤ η/2-loss → e₁/scale ≤ η/4-loss →
    ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      ∀ k (h : UVNativeFieldHistory d.T k),
        h ∈ uvFieldLongPrincipalHistories k (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) →
        uvPrincipalAllocatedPatchPrice (uvSectionS8PrincipalFiniteData d t).1
          chart d.i.val d.G.twist η ((max (P.C.ordinaryMass/α + e₀) (Real.sqrt (1+α^2) + e₁))^2) h.val := by
  intro fast P₀ e₀ N e₁ radius loss hμ hinside H ha hrate hExt hN hleft hright
  have hsmall : 6 * Fintype.card JetLeg * Ci * ‖P₀.y‖ < 1 := sub_pos.mp hN
  filter_upwards [uvSectionS8PhysicalWindow_eventually_ownerPositions d.T d.sites] with t ht
  intro k h hh
  let V := uvFieldPlanarSectionSites d.sites t.1
  let ix : Fin (Fintype.card (JetLeg × V)) ≃ JetLeg × V := (Fintype.equivFin _).symm
  let layout := uvSectionS8WindowLayoutOfPatch d.sites t
  let owner := uvSectionOwners d.T 0
  have hadj := uvSectionKeptHistory_chartNeighbors F d.T 0 (uvSectionS8WindowPatch t) h hh chart hsys
  have hprice := uvPrincipalAllocatedPatchPrice_of_sectionInverse_ball F β d.ξ d.hT (P.cut d.i)
    h.val chart d.i.val d.G.twist hy₀ hy₁ hy₂ owner (physicalT3_uvMatchedSiteLift_project d.T 0)
    hadj fast d.y hμ hinside (P.K d.i) d.y (P.covariance_eq d.i d.y) (P.O d.i d.y)
    H ha hrate hExt ix layout.x layout.loc ht α η hα hη hsmall scale hscale hleft hright
  let A : Matrix (Fin layout.n) (Fin layout.n) ℂ := fun i j =>
    (P.K d.i).covariance.kernel d.y (layout.x i - layout.x j)
  let B : Matrix (Fin layout.n) (Fin (Fintype.card (JetLeg × V))) ℂ :=
    vacuumPlanarSpatial_sectionLiftWeights V ix (P.O d.i d.y).shell.p 0
    (fun i z => (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (layout.x i - z.val))
  let W₀ : Matrix (Fin layout.n) (Fin (Fintype.card (JetLeg × V))) ℂ :=
    vacuumPlanarSpatial_sectionLiftWeights V ix (P.O d.i d.y).shell.p 1
    (fun i z => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (z.val - layout.x i))
  let C := vacuumPlanarSpatial_sectionCutoffMatrix (P.O d.i d.y) 0 V ix
  let J := vacuumPlanarSpatial_windowCompensator P₀ V ix
  let R := C * (1 + J.transpose * C)⁻¹
  have hprod (i j : Fin layout.n) :
      (B * R * W₀.transpose) i j = ∑ a, ∑ l, B i a * R a l * W₀ j l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hEq : (uvSectionS8PrincipalFiniteData d t).1 =
      physicalT3MatchedSiteCovariance d.G.twist owner layout.loc (A + B * R * W₀.transpose) := by
    ext i j
    let e := rgBerezinCoordinateIndex d.T
    change _ = torusFirstTreesWhiteSiteGauge d.G.twist (owner (e i)) *
      (A + B * R * W₀.transpose) (layout.loc (whiteVertex (owner (e i))))
        (layout.loc (blackVertex (owner (e j)))) *
      torusFirstTreesBlackSiteGauge d.G.twist (owner (e j))
    rw [Matrix.add_apply, hprod]
    rfl
  rw [hEq]
  exact hprice

end TiltedIsing.Impl.RG.Packet3
