-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeLongSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptionalSeries
import Mathlib.Tactic

/-! # The torus long and first-exceptional vacuum sector at the common scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Filter
open scoped Classical ENNReal

/-- The regular long-torus index, leaving cutoff selection outside
the index so each cutoff keeps its own determinant. -/
abbrev PhysicalVacuumLongTorusIndex {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) :=
  Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)),
    {i : Σ p : VacuumRegularTorusAllocatedTuple D T (k := k+1) e owner,
      VacuumTorusTupleHistory p.val //
        let h : VacuumRegularAllocatedHistory D T (k := k+1) e := ⟨owner,i.1,i.2⟩
        vacuumTreeSystole T / 4 ≤ h.treeLength hT (h.shortestLift hT)}

/-- The first exceptional torus endpoint over connected orders and
allocations, before adding the two signed cutoff labels. -/
abbrev PhysicalVacuumExceptionalTorusIndex {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) :=
  Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)), PhysicalVacuumExceptionalCutoffIndex D T e owner

/-- The all-order long-torus and first-exceptional estimates use the
same cutoff-specific patch budgets and retain their separate native
determinants. The exceptional estimate uses its endpoint size
reserve. The long estimate uses the whole lifted path. -/
theorem physicalVacuumNativeTorus_long_and_exceptional_of_rowCaps
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d₀ : ℝ) (hd : 0 < d₀)
    (hangle : d₀ ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d₀)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d₀ + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d₀ hd hangle)
    (hsep : 6*d₀ < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2)
    (chart : ∀ x : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)),
      Bool → TorusFirstTreesInputChart (torusFirstTreesInputPattern x))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {M a : ℝ} (hM₀ : 0 ≤ M) (ha : 0 < a) (ha₁ : a ≤ 1) {σ c s H : ℝ}
    (hc : 0 ≤ c) (hcσ : 2*c ≤ σ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H)
    {v : ℝ} (hv : 0 < v) (Pline : ℝ≥0∞) (dmass : ℝ) (hdmass : 0 ≤ dmass) :
    let C₀ := (2*dmass) * (2/a)^(m+1)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let α := c * Real.sqrt s
    let line x y := ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T α C x y)
    let plainLine x y := ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T 0 C x y)
    let det x tag := ‖((chart x tag).patchMatrix weight G.twist).det‖
    let cost x tag := Real.exp (η * ((chart x tag).n : ℝ)) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (chart x tag).selected.Residual)
    let coeff x tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag x
    let charge x := if x.isRight then a else 1
    let activity x := ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
      ∑ tag, ENNReal.ofReal (charge x * coeff x tag / det x tag * cost x tag)
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    (∀ x tag, coeff x tag ≠ 0 → det x tag ≠ 0) →
    (∀ x, (∑' y, line x y) ≤ Pline) →
    (∀ x, (∑' y, plainLine x y) ≤ Pline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ ENNReal.ofReal dmass) →
    4 * (Pline * ENNReal.ofReal dmass / ENNReal.ofReal v) ≤ 1/4 →
    let long (i : PhysicalVacuumLongTorusIndex D hT e) :=
      physicalVacuumTreeSplitRow D β ξ hT G cut S O r e
        (.longTorus j ⟨i.2.1,i.2.2.val.1,i.2.2.val.2⟩ i.2.2.property)
    let exceptional (i : PhysicalVacuumExceptionalTorusIndex D T e) :=
      physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r e i.2.1 j i.2.2
    (Summable (fun i => ‖long i‖) ∧ (∑' i, ‖long i‖) ≤ C₀ * Real.exp (-c * (Real.sqrt (1/(24*H)) * Real.sqrt ((T.scale : ℝ)*s)))) ∧
    (Summable (fun i => ‖exceptional i‖) ∧ (∑' i, ‖exceptional i‖) ≤ C₀ * Real.exp (-σ * min D.cstar (18*D.shapeConstant)⁻¹ * (T.scale : ℝ))) := by
  intro C₀ C α line plainLine det cost coeff charge activity symbol χs hSpec hRest hdet hline hplain
    hroot hbranch long exceptional
  exact ⟨physicalVacuumTreeSplit_longTorus_jointMass_of_nativeRootCaps Q hT G cut S O
    weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr e j chart hy₀ hy₁ hy₂
    hη hA₀ hA₀η hM₀ ha ha₁ hc hcσ hs hs₁ hH hv Pline dmass hdmass
    hSpec hRest hdet hline hroot hbranch,
    physicalVacuumExceptionalCutoff_jointMass_of_stencil_and_rootCaps Q hT G cut S O
    weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr e j chart hy₀ hy₁ hy₂
    hη hA₀ hA₀η hM₀ ha ha₁ (le_trans (by positivity : 0 ≤ 2*c) hcσ) hv Pline dmass hdmass
    hSpec hRest hdet hplain hroot hbranch⟩

end TiltedIsing.Impl.RG.Packet3

