-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortChartCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVRootedTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortTupleSelected
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortEndpointCaps
import Mathlib.Tactic

/-! # Spending the projected short patch reserve on native quartet choices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

/-- The part of the projected activity available for the short cofactor.
The removed factor reserves one `η` for each slot of the original owner. -/
@[expose] noncomputable def uvShortProjectedActivity {T : RGTorusShape}
    {J : Finset (RGTorusEdgeOrbit T)} (η : ℝ)
    (A : TorusFirstTreesInput T J → ℝ≥0∞) (x : TorusFirstTreesInput T J) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-η * (physicalTorusOuterWords (fun _ : Fin 1 => x) 0).length)) * A x

/-- The lower short residual price at an ordinary endpoint follows
from the projected pressure cap on that same lift. The patch size is
half the original slot count, so the (5η) cost supplies the
(3η) cofactor cost and one `η` for every original slot. -/
theorem physicalT3_uvShortProjectedPrice_le_of_chartCap
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (x : TorusFirstTreesInput T J) (hx : x.isLeft)
    (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hp : x.map id Subtype.val = P.project T hi)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {η B a : ℝ} (hη : 0 < η)
    (A : TorusFirstTreesInput T J → ℝ≥0∞) :
    let patch tag := vacuumPlanarInputPatch L M tag P
    let det tag := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L M tag P hi)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖
    let coeff tag := vacuumTorusEndpointSplitMass Q hT w y tag x
    let cost (r : ℝ) tag := Real.exp (r*η*((patch tag).1 : ℝ)) *
      (1+(8*(1+Real.sqrt B)/η)*(3*Real.sqrt B))^(Fintype.card (patch tag).2.2.Residual)
    let charge := if x.isRight then a else 1
    (∑ tag, ENNReal.ofReal (charge * coeff tag / det tag * cost 5 tag)) ≤ A x →
    ENNReal.ofReal (∑ tag, coeff tag / det tag * cost 3 tag) ≤ uvShortProjectedActivity η A x := by
  intro patch det coeff cost charge hA
  have hcharge : charge = 1 := by
    cases x with
    | inl p => rfl
    | inr e => cases hx
  have hnonneg (tag : Bool) : 0 ≤ coeff tag / det tag * cost 3 tag := by
    have hc : 0 ≤ coeff tag := by
      unfold coeff
      cases x <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
    dsimp only [det, cost]
    positivity
  let n := ((physicalTorusOuterWords (fun _ : Fin 1 => x) 0).length : ℝ)
  let factor := Real.exp (-η*n)
  rw [ENNReal.ofReal_sum_of_nonneg (fun tag _ => hnonneg tag)]
  change _ ≤ ENNReal.ofReal factor * A x
  refine (le_of_eq ?_).trans (mul_le_mul' le_rfl hA)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tag _
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hcharge, one_mul]
  congr 1
  have hn : n = 2*((patch tag).1 : ℝ) := projectedShortWordLength x P hi hp L M tag
  dsimp only [cost, factor]
  rw [hn, show 3*η*((patch tag).1 : ℝ) = -η*(2*((patch tag).1 : ℝ)) + 5*η*((patch tag).1 : ℝ) by ring,
    Real.exp_add]
  ring

/-- The physical chart's incident pressure cap also bounds the activity
used by the rooted short quartet sum. The Taylor reserve is paid by the
slot factor removed from the projected activity. -/
theorem uvShortProjectedActivity_rootedCap_of_chartCap
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (A : TorusFirstTreesInput T J → ℝ≥0∞) {η s K u : ℝ} (hreserve : s*K ≤ η) (δ : ℝ≥0∞)
    (hA : ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) :
    ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp ((s*K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        uvShortProjectedActivity η A p) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (torusFirstTreesInputSupport p)
      else 0) ≤ δ := by
  intro x
  refine (ENNReal.tsum_le_tsum fun p => ?_).trans (hA x)
  split_ifs
  · apply mul_le_mul' _ le_rfl
    unfold uvShortProjectedActivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine (mul_le_mul' ?_ (le_refl (A p))).trans_eq (one_mul _)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hreserve
      (Nat.cast_nonneg (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)]
  · exact le_rfl

end TiltedIsing.Impl.RG.Packet3
