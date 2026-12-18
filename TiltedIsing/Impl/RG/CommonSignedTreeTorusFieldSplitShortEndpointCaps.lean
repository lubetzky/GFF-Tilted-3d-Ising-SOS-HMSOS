-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareChoiceCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareChoiceFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortTuplePoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortChartCaps
import Mathlib.Tactic

/-! # Endpoint caps for the regular short field rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

private theorem projectedShortWordLength {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (x : TorusFirstTreesInput T J) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hproject : x.map id Subtype.val = P.project T hi)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (tag : Bool) :
    ((physicalTorusOuterWords (fun _ : Fin 1 => x) 0).length : ℝ) =
      2 * ((vacuumPlanarInputPatch L M tag P).1 : ℝ) := by
  rcases P with Q | f <;> rcases x with Q' | f'
  · have hi' : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset Q : Set HexVertex) := by
      simpa only [TorusFirstTreesPlanarInput.support] using hi
    have hq : Q' = torusFirstTrees_projectPlanarPattern T Q hi' := Sum.inl.inj hproject
    have hSize : rgTorusPatternSize Q' = rgPlanarPatternSize Q :=
      (congrArg rgTorusPatternSize hq).trans (torusFirstStep_projectPlanarPattern_size T Q hi')
    have hPatch : (vacuumPlanarInputPatch L M tag (.inl Q)).1 = rgPlanarPatternSize Q :=
      firstTreeCanonicalInputData_size L M (Q,tag)
    have hword : (physicalTorusOuterWords (fun _ : Fin 1 => (Sum.inl Q' : TorusFirstTreesInput T J)) 0).length =
        2 * rgTorusPatternSize Q' := by
      simp [physicalTorusOuterWords,torusFirstTreesInputPattern,torusFirstTreesPatternWord,
        torusFirstTreesPatternEdgeWord,List.length_flatMap,rgTorusPatternSize,Nat.mul_comm]
    rw [hword,hPatch,hSize,Nat.cast_mul,Nat.cast_ofNat]
  · cases hproject
  · cases hproject
  · simp [physicalTorusOuterWords,torusFirstTreesInputPattern,torusFirstTreesFreeSourcePattern,
      torusFirstTreesPatternWord,torusFirstTreesPatternEdgeWord,vacuumPlanarInputPatch]

/-- Use the cost of the first projected endpoint on each compatible lift.
The cost in input slots is exactly twice its projected patch size. -/
theorem physicalFieldShort_endpoints_of_patchCaps
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {hβ : β ∈ D.betaRange}
    {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (y : Fin 3 → ℂ) (weight : LiquidHoneycombWeights) (cut : TorusFirstStepCutoff)
    (hcut : cut.cutoff.weights = weight) (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E)
    {M η a : ℝ}
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (hpact :
      ∀ (x : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))) (P : TorusFirstTreesPlanarInput)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex)),
        x.map id Subtype.val = P.project T hi →
        (∀ R, P = .inl R → (rgPlanarPatternSize R : ℝ) <
          min D.cstar (18*D.shapeConstant)⁻¹ * (T.scale : ℝ)) →
        let patch tag := vacuumPlanarInputPatch L Pmatch tag P
        let det tag := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch tag P hi)
            (torusEntropyPatches_actualBerezinPatchKernel T weight y)).det‖
        let coeff tag := vacuumTorusEndpointSplitMass Q hT weight y tag x
        let cost tag := Real.exp (5*η*((patch tag).1 : ℝ)) *
          (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch tag).2.2.Residual)
        let charge := if x.isRight then a else 1
        (∀ tag, coeff tag ≠ 0 → det tag ≠ 0) ∧
          (∑ tag, ENNReal.ofReal (charge * coeff tag / det tag * cost tag)) ≤ activity x) :
    ∀ k (o : Fin (m+1) → Fin (k+1)) (p : VacuumRegularTorusAllocatedTuple D T word o) (v : Fin (k+1)),
      let R := vacuumRegularLiftReference D T hT word o p
      let patch tag := vacuumPlanarInputPatch L Pmatch tag (R.endpoint v)
      let det tag :=
        ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch tag (R.endpoint v) (R.embedded v))
          (torusEntropyPatches_actualBerezinPatchKernel T weight y)).det‖
      let coeff tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y tag (p.val v)
      let cost tag := Real.exp (3*η*((patch tag).1 : ℝ) + η*(physicalTorusOuterWords p.val v).length) *
        (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch tag).2.2.Residual)
      let charge := if (p.val v).isRight then a else 1
      (∀ tag, coeff tag ≠ 0 → det tag ≠ 0) ∧
        (∑ tag, ENNReal.ofReal (charge * coeff tag / det tag * cost tag)) ≤ activity (p.val v) := by
  intro k o p v R patch det coeff cost charge
  have h := hpact (p.val v) (R.endpoint v) (R.embedded v) (R.projects v)
    (vacuumPlanarEndpoint_small_of_projection D p.val R.endpoint p.property.1
      (fun i => ⟨R.embedded i, R.projects i⟩) v)
  unfold coeff
  rw [hcut]
  refine ⟨h.1, (le_of_eq ?_).trans h.2⟩
  apply Finset.sum_congr rfl
  intro tag _
  have hw : ((physicalTorusOuterWords p.val v).length : ℝ) = 2*((patch tag).1 : ℝ) :=
    projectedShortWordLength (p.val v) (R.endpoint v) (R.embedded v) (R.projects v) L Pmatch tag
  unfold cost
  rw [hw]
  have he (x : ℝ) : 3*η*x + η*(2*x) = 5*η*x := by ring
  rw [he]

end TiltedIsing.Impl.RG.Packet3

