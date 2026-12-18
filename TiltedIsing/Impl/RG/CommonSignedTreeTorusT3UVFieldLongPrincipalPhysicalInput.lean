-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8PhysicalDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalNamedInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSignedInput

/-! # The principal finite inverse at the physical S-8 row -/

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
@[expose] noncomputable def uvSectionS8PrincipalFiniteData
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
      (Fin (Fintype.card (JetLeg × V))) ℂ) (A.transpose⁻¹)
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

/-- Component 2 of the physical constructor uses the kept endpoint window and
the quarter-systole test of the signed principal row. -/
theorem uvSectionS8Physical_longPrincipal_eq_signedRow
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    let V := uvFieldPlanarSectionSites d.sites t.1
    let hV : 0 ∈ V := by simp [V, uvFieldPlanarSectionSites]
    let matrix := (uvSectionS8PrincipalFiniteData d t).1
    let recv := uvFieldSectionImageReceiving d.G (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
      V hV j.2.1 j.2.2 (uvSectionS8PrincipalFiniteData d t).2
    Neg.neg ((uvSectionS8PhysicalRowsOfDatum d).longPrincipal t (k+1) j) =
      uvFieldLongPrincipalRow F β d.ξ d.hT (P.cut d.i) d.G.twist matrix (k := k)
        (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) j recv
        (uvSectionFieldLength F d.hT 0 (k := k)) := by
  rfl

/-- The gauged order and degree budgets on the physical finite inverse give
the input for the assembled rows. The geometry and rate bounds are common to
all the permitted data, and the receiver gauge is cancelled by balance. -/
theorem physicalT3_uvSectionS8LongPrincipal_of_gaugedOrderDegreeBudgets
    (Fβ : ℝ → RGAdmissible Ξ) (P : VacuumPacketOneMember W support s b)
    (Data : ℝ → Type*) (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (Fβ β) P β)
    {κ ρ Cd cd rate budget a H : ℝ} (u : ℂ) (hu : u ≠ 0)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (ha : 0 ≤ a) (hCd : 0 ≤ Cd) (hBudget₀ : 0 ≤ budget)
    (hChartRate : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2)
    (hRate : rate ≤ (a / 2) * Real.sqrt (1 / (24 * H)))
    (hBudget : ∀ᶠ β in atTop, ∀ d : Data β,
      let D := datum β d
      let V (t : Window) := uvFieldPlanarSectionSites D.sites t.1
      let hV (t : Window) : 0 ∈ V t := by simp [V, uvFieldPlanarSectionSites]
      let patch := uvSectionS8WindowPatch
      let C t := (uvSectionS8PrincipalFiniteData D t).1
      let recv t := (uvSectionS8PrincipalFiniteData D t).2
      let gauged t (p : Fin (Fintype.card X[D.T]) × Fin 2) z :=
        (if p.2 = 0 then u else u⁻¹) *
          (if (if p.2 = 0 then blackVertex else whiteVertex)
            (uvSectionOwners D.T 0 (rgBerezinCoordinateIndex D.T p.1)) ∈ patch t
          then recv t p z else 0)
      let M t (k : ℕ) (j : FiniteVolumeJetIndex Γ[D.T]) := match k with
        | 0 => 0
        | k+1 => if Even (j.1+2) then
          uvFieldLongPrincipalImageMass (Fβ β) β D.ξ D.hT (P.cut D.i) D.G.twist
            (C t) (k := k) (uvSectionEndpoints (Fβ β) D.T 0 (patch t)) j (V t) (hV t)
            (gauged t) (uvSectionFieldLength (Fβ β) D.hT 0 (k := k))
          else 0
      (Fβ β).shapeConstant ≤ H ∧ rgTorusShapeNorm D.T ≤ H ∧
      ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
        ∃ B : ℕ → ℕ → ℝ≥0∞,
          (∀ k n, (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[D.T],
            ENNReal.ofReal (finiteVolumeJetChartWeight Γ[D.T] 0 ρ (s.val / 2) ⟨n, α, q⟩ *
              M t k ⟨n, α, q⟩)) ≤ B k n) ∧
          (∑' k, ∑' n, B k n) ≤ ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-a * Real.sqrt ((s.val / 2) * (vacuumTreeSystole D.T / 4))))) :
    LongPrincipalInput P (fun β d => (datum β d).T)
      (fun β d => uvSectionS8PhysicalRowsOfDatum (datum β d)) κ ρ Cd cd rate budget := by
  classical
  let principal (β : ℝ) (d : Data β) (t : Window) (k : ℕ)
      (j : FiniteVolumeJetIndex Γ[(datum β d).T]) : ℂ :=
    let D := datum β d
    let V := uvFieldPlanarSectionSites D.sites t.1
    uvFieldLongPrincipalRow (Fβ β) β D.ξ D.hT (P.cut D.i) D.G.twist
      (uvSectionS8PrincipalFiniteData D t).1 (k := k)
      (uvSectionEndpoints (Fβ β) D.T 0 (uvSectionS8WindowPatch t)) j
      (uvFieldSectionImageReceiving D.G (physicalNativeShellChart (movingNativeChart (P.O D.i D.y)))
        V (by simp [V, uvFieldPlanarSectionSites]) j.2.1 j.2.2 (uvSectionS8PrincipalFiniteData D t).2)
      (uvSectionFieldLength (Fβ β) D.hT 0 (k := k))
  apply longPrincipalInput_of_rowMass P _ _ κ ρ Cd cd rate budget principal
  · intro β d t k j _
    exact uvSectionS8Physical_longPrincipal_eq_signedRow (datum β d) t k j
  · filter_upwards [hBudget] with β hβ
    intro d
    obtain ⟨hH, hShape, hB⟩ := hβ d
    let D := datum β d
    have hδ : 0 ≤ coefficientRgMovingScale Cd cd β := by
      unfold coefficientRgMovingScale
      positivity
    exact physicalT3_uvLongPrincipalSignedInput_of_gaugedOrderDegreeBudgets
      (Fβ β) β D.ξ D.hT D.G (physicalNativeShellChart (movingNativeChart (P.O D.i D.y)))
      (P.cut D.i) hκ hρ (half_pos s.property) ha hH hShape hChartRate hRate
      (mul_nonneg hBudget₀ hδ) uvSectionS8WindowPatch
      (fun t => uvFieldPlanarSectionSites D.sites t.1)
      (fun t => by simp [uvFieldPlanarSectionSites]) u hu
      (fun t => (uvSectionS8PrincipalFiniteData D t).1)
      (fun t => (uvSectionS8PrincipalFiniteData D t).2) hB

end TiltedIsing.Impl.RG.Packet3
