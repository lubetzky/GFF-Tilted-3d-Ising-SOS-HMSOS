-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeLongRooted
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSeries
import Mathlib.Tactic

/-! # All connected orders of the long torus sum with native chart selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Matrix Transfer
open scoped ENNReal Classical

/-- The entropy charts on the full torus input supply the pressure
payment in the regular long sum. The common numerical source reserve
controls all connected orders and labelled allocations. -/
theorem physicalVacuumTreeSplit_longTorus_jointMass_of_nativeRootCaps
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
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let α := c * Real.sqrt s
    let line x y := ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T α C x y)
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
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ ENNReal.ofReal dmass) →
    4 * (Pline * ENNReal.ofReal dmass / ENNReal.ofReal v) ≤ 1/4 →
    let A (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) := VacuumRegularTorusAllocatedTuple D T e owner
    let I₀ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) := Σ p : A k owner, VacuumTorusTupleHistory p.val
    let hist k owner (i : I₀ k owner) : VacuumRegularAllocatedHistory D T (k := k+1) e := ⟨owner,i.1,i.2⟩
    let I k owner := {i : I₀ k owner // vacuumTreeSystole T / 4 ≤
      (hist k owner i).treeLength hT ((hist k owner i).shortestLift hT)}
    let row (i : Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)), I k owner) :=
      physicalVacuumTreeSplitRow D β ξ hT G cut S O r e
        (.longTorus j (hist i.1 i.2.1 i.2.2.val) i.2.2.property)
    let decay := Real.exp (-c * (Real.sqrt (1 / (24*H)) * Real.sqrt ((T.scale : ℝ)*s)))
    Summable (fun i => ‖row i‖) ∧
      (∑' i, ‖row i‖) ≤ (2*dmass) * (2/a)^(m+1) * decay := by
  intro C α line det cost coeff charge activity symbol χs hSpec hmass hdet hline hroot hbranch A I₀ hist I row decay
  have hfac {k : ℕ} (o : Fin (m+1) → Fin (k+1)) :
      (1 : ℝ) / ((m+1).factorial : ℝ) ≤ sourceAllocationFactor o := by
    unfold sourceAllocationFactor
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp : 1 ≤ ∏ l, (Fintype.card {e // o e = l}).factorial :=
      Finset.one_le_prod (fun _ _ => Nat.factorial_pos _)
    exact_mod_cast hp
  have hrate (k : ℕ) (o : Fin (m+1) → Fin (k+1)) :
      (∑' z : I k o, ENNReal.ofReal ‖row ⟨k,o,z⟩‖) ≤
        ENNReal.ofReal ((dmass*decay) * (a⁻¹)^(m+1) * (1/4)^k * sourceAllocationFactor o) := by
    have h := physicalVacuumTreeSplit_longTorus_allocated_mass_of_nativeRootCaps Q hT G cut S O
      weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr e o j chart hy₀ hy₁ hy₂
      hη hA₀ hA₀η hM₀ ha ha₁ hc hcσ hs hs₁ hH hv Pline (ENNReal.ofReal dmass)
      hSpec hmass hdet hline hroot hbranch
    refine h.trans ?_
    have hbranch' : (1/4 : ℝ≥0∞)^k = ENNReal.ofReal ((1/4 : ℝ)^k) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/4),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      simp
    rw [hbranch', ← ENNReal.ofReal_mul hdmass, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (m+1).factorial),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ((dmass*decay) * a⁻¹^(m+1) * (1/4)^k) * (1 / ((m+1).factorial : ℝ)) := by
        rw [inv_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfac o) (by positivity)
  have h := vacuumSigmaAllocatedOrders_norm_le I row (mul_nonneg hdmass (Real.exp_nonneg _))
    (inv_nonneg.mpr ha.le) hrate
  exact ⟨h.1,h.2.trans_eq (by unfold decay; rw [div_eq_mul_inv]; ring)⟩

end TiltedIsing.Impl.RG.Packet3

