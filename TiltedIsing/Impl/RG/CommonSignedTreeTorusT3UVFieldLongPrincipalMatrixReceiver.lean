-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8PhysicalDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalGaugedReceiver
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalWeighted
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalReceiverMass

/-! # The matrix inverse and gauged receiving mass on the principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51 Filter PhysicalT3Successor
open scoped Classical ENNReal

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b : ℝ} {P : VacuumPacketOneMember W support s b} {β : ℝ}

/-- The principal covariance and unmasked receiver of component 2 on the
literal section of the supplied physical datum. The same finite inverse
supplies the correction to the covariance and the two receiver colours. -/
@[expose] noncomputable def uvSectionS8PrincipalMatrixData
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) :
    Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ ×
    ((Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg × uvFieldPlanarSectionSites d.sites t.1 → ℂ) :=
  let V := uvFieldPlanarSectionSites d.sites t.1
  let layout := uvSectionS8WindowLayoutOfPatch d.sites t
  let n := layout.n
  let x := layout.x
  let loc := layout.loc
  let ix : Fin (Fintype.card (JetLeg × V)) ≃ JetLeg × V := (Fintype.equivFin _).symm
  let O := P.O d.i d.y
  let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V ix
  let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
  let A : Matrix (Fin (Fintype.card (JetLeg × V))) (Fin (Fintype.card (JetLeg × V))) ℂ :=
    1 + J.transpose * C
  let K := C * A⁻¹
  let R := firstStepGaussianLinearGeneratorMap
    ((1 + C * J.transpose)⁻¹ : Matrix (Fin (Fintype.card (JetLeg × V)))
      (Fin (Fintype.card (JetLeg × V))) ℂ)
    (A.transpose⁻¹ : Matrix (Fin (Fintype.card (JetLeg × V)))
      (Fin (Fintype.card (JetLeg × V))) ℂ)
  let fast : Matrix (Fin n) (Fin n) ℂ := fun u v =>
    (P.K d.i).covariance.kernel d.y (x u - x v)
  let B := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
    (fun u v => (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (x u - v.val))
  let W₀ := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
    (fun u v => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (v.val - x u))
  let L := firstStepGaussianLinearGeneratorMap B W₀
  let site : Matrix (Fin n) (Fin n) ℂ :=
    fast + Matrix.of (fun u v => ∑ a, ∑ l, B u a * K a l * W₀ v l)
  let owner := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
  let black (j : Fin (Fintype.card X[d.T])) (a : Fin n) :=
    if a = loc (whiteVertex (owner j)) then torusFirstTreesWhiteSiteGauge d.G.twist (owner j) else 0
  let white (j : Fin (Fintype.card X[d.T])) (a : Fin n) :=
    if a = loc (blackVertex (owner j)) then torusFirstTreesBlackSiteGauge d.G.twist (owner j) else 0
  let lift := firstStepGaussianLinearGeneratorMap black white
  (Matrix.of fun j l =>
    torusFirstTreesWhiteSiteGauge d.G.twist (owner j) *
      site (loc (whiteVertex (owner j))) (loc (blackVertex (owner l))) *
      torusFirstTreesBlackSiteGauge d.G.twist (owner l),
    fun p u => (R.comp L).comp lift (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u))

/-- Gauged restriction to emitters in the physical window. The gauge is
reciprocal between the Black and White tags. -/
@[expose] noncomputable def uvSectionS8PrincipalGaugedMatrixReceiver
    (d : UVSectionS8PhysicalDatum F P β) (t : Window)
    (p : Fin (Fintype.card X[d.T]) × Fin 2)
    (z : JetLeg × uvFieldPlanarSectionSites d.sites t.1) : ℂ :=
  let u : ℂ := Real.sqrt P.C.scale
  let emit := (if p.2 = 0 then blackVertex else whiteVertex)
    (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1))
  (if p.2 = 0 then u else u⁻¹) *
    (if emit ∈ uvSectionS8WindowPatch t then (uvSectionS8PrincipalMatrixData d t).2 p z else 0)

/-- The weighted and pinned receiving prices hold on the principal
matrix-inverse section at the half-scale used by the S-8 chart. -/
theorem uvSectionS8PrincipalGaugedMatrixReceiver_mass_of_rate
    (d : UVSectionS8PhysicalDatum F P β) (t : Window)
    {a b' κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 ≤ a) (hb : 0 ≤ b') (hExt : b' ≤ P.C.externalExponent)
    (hrate : 2*b' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < b') :
    let V := uvFieldPlanarSectionSites d.sites t.1
    let hV : 0 ∈ V := by simp [V, uvFieldPlanarSectionSites]
    let M := 2 * Fintype.card JetLeg * P.C.externalMass
    let ℓ p x := uvFieldPrincipalOutgoingLength (uvSectionOwners d.T 0) p x
    let row p (z : JetLeg × V) := ‖uvSectionS8PrincipalGaugedMatrixReceiver d t p z‖ *
      (s.val / 2) ^ z.1.2.order * Real.exp (a * Real.sqrt ((s.val / 2) * ℓ p z.2.val))
    (∀ p, ∑ z, row p z ≤ M) ∧
    (∑ p, (∑ α : JetLeg, row p (α, ⟨0, hV⟩)) *
      Real.exp (a * Real.sqrt ((s.val / 2) * (ℓ p 0 + 1)))) ≤
      2 * (M * Real.exp (a * Real.sqrt (s.val / 2)) *
        ∑' z : Pt, Real.exp (-(b' - 2 * a * Real.sqrt (s.val / 2)) *
          Real.sqrt (firstIntegrationLatticeLength z))) := by
  intro V hV M ℓ row
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity [P.C.externalMass_pos]
  apply uvLongPrincipal_receivingMass_le_of_weightedRows V hV
    (uvSectionS8PrincipalGaugedMatrixReceiver d t) ha (half_pos s.property) hscale hgap hM
  let layout := uvSectionS8WindowLayoutOfPatch d.sites t
  exact uvFieldSection_gaugedKeptSlottedReceiver_weightedRow_le_of_rate P d.i d.y d.G
    (uvSectionS8WindowPatch t) (Fintype.equivFin (JetLeg × V)).symm layout.loc layout.x
    layout.hsite H hb hExt hrate hsmall

end TiltedIsing.Impl.RG.Packet3
