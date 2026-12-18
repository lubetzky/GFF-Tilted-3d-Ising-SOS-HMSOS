-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortEndpointCaps
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- Project the member patch cap to each reference endpoint of the regular
allocated tuple at the full five-eta allowance. -/
theorem physicalFieldShort_endpoints_fiveEta_of_projectedCaps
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
      let cost tag := (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch tag).2.2.Residual) *
        Real.exp (5*η*((patch tag).1 : ℝ))
      let charge := if (p.val v).isRight then a else 1
      (∀ tag, coeff tag ≠ 0 → det tag ≠ 0) ∧
        (∑ tag, ENNReal.ofReal (charge * coeff tag / det tag * cost tag)) ≤ activity (p.val v) := by
  intro k owner p v R patch det coeff cost charge
  have h := hpact (p.val v) (R.endpoint v) (R.embedded v) (R.projects v)
    (vacuumPlanarEndpoint_small_of_projection D p.val R.endpoint p.property.1
      (fun i => ⟨R.embedded i,R.projects i⟩) v)
  unfold coeff
  rw [hcut]
  refine ⟨h.1, (le_of_eq ?_).trans h.2⟩
  apply Finset.sum_congr rfl
  intro tag _
  dsimp only [cost]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
