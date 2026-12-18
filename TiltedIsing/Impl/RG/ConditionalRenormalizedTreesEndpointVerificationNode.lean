-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointVerification
import Mathlib.Tactic

/-! # Initial endpoints at an actual chosen bulk cutoff

Source node `thm:conditional-renormalized-trees#endpoint-verification`,
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. This existential specialization
constructs the cutoff; the profile compatibility clause is inhabited.
-/

public section
open Classical Filter
open scoped Topology ENNReal NNReal BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers
variable [LinearOrder FieldOccurrence]

/-- The actual bulk dimer first-step kernels form balanced physical
initial endpoints, with a vanishing interaction budget, internal
localization and all marked moments. Conditional on the honeycomb-parity, weighted-bulk and free-liquid inputs. -/
theorem conditionalRenormalizedTreesEndpointVerificationNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ε : ConditionalRGDegreeParameter) :
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∃ D : FirstIntegrationCutoff, D.weights = w ∧ D.d.val = d ∧
      FirstParametersUsesProfile D firstParametersProfile ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      ∃ s κ : {x : ℝ // 0 < x}, ∃ η : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
      Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ sites : ℕ ≃ HexCoord,
      let δ := C * Real.exp (-c₁ * Real.rpow β (2/5))
      ∃ W : RenormalizedQuasiparticleInteraction,
        W.lattice.coefficient = (fun _ α x =>
          initialEndpoint_orderedSupport (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
            (initialEndpoint_originalTuple α x)) ∧
        W.kernel = initialEndpoint_fermiKernel
          (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
          (initialEndpoint_fermiPoints w) ∧
        W.fermiPoint = initialEndpoint_fermiPoints w ∧ W.radius = d ∧
        conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤
          ENNReal.ofReal (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        InitialEndpointMomentBudget W ε s κ
          (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        InitialEndpointLocalization W ∧
        InitialEndpointScaleGain W ε s κ
          (initialEndpoint_initialBudget s.val η C c₁ β) ∧
        (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
          (∀ (J : Finset FirstSourceEdge) (sites' : ℕ ≃ HexCoord)
            (window : Finset HexVertex) (r : ℕ),
            initialEndpoint_sourceMomentNorm
              (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
                (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
                L T D firstParametersProfile.toFun d sites' window)
              ⟨a.val/2, half_pos a.property⟩ c ρ r ≤
            ENNReal.ofReal ((Nat.factorial r : ℝ)/(a.val/2)^r) *
              ENNReal.ofReal (C*(δ+(ρ : ℝ)))) ∧
          ∀ (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ),
            (∀ e ∈ J, ‖A e‖ ≤ (ρ : ℝ)) → ∀ (v : ℝ) (root : HexVertex),
            (∑ e ∈ J, if root ∈ firstSourceFreeSupport e then
              ‖firstSourceFreeCoefficient D.weights twist A e‖ *
                Real.exp (v*(firstSourceFreeSupport e).card) else 0) ≤
              (6*Real.exp (2*v)) * (ρ : ℝ)) := by
  dsimp only
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,hnode⟩ :=
    initialEndpoint_verification_of_externalInputs hexistence hparity hbulk w F
      firstParametersProfile ε
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG

/-!
## Statement — Theorem 5.17 [`thm:conditional-renormalized-trees`]#endpoint-verification

Source: Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
Author: internal endpoint statements; no GMT input.
Ambient instance: `[LinearOrder FieldOccurrence]` fixes the physical exterior basis.

Verbatim Lean statement:

```lean
theorem conditionalRenormalizedTreesEndpointVerificationNode_of_externalInputs
 {Ξ : Type} [TopologicalSpace Ξ]
 (hexistence: FreeLiquidLawExistenceInput) (hparity: HoneycombTorusParitySignInput)
 (hbulk: WeightedBulkLocalStatisticsInput)
 (w: LiquidHoneycombWeights) (F: RGAdmissible Ξ)
 (ε : ConditionalRGDegreeParameter):
 let c: {x: ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
 ∃ u d b: ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
 ∃ D: FirstIntegrationCutoff, D.weights = w ∧ D.d.val = d ∧
 FirstParametersUsesProfile D firstParametersProfile ∧
 ∃ L: ℕ+, ∃ T: Dimers.PlaneHoneycombMatching,
 ∃ a: {x: ℝ // 0 < x}, ∃ R C c₁ : ℝ,
 ∃ s κ : {x: ℝ // 0 < x}, ∃ η : ℝ,
 0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
 0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
 Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) ∧
 (∀ m: ℕ, 1 ≤ m →
 1 ≤ ((2*m: ℕ): ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
 ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
 ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
 ∀ Q: RGCoefficientSplitCertificate F β hβ ξ hξ,
 ∀ twist: Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
 ∀ sites: ℕ ≃ HexCoord,
 let δ := C * Real.exp (-c₁ * Real.rpow β (2/5))
 ∃ W: RenormalizedQuasiparticleInteraction,
 W.lattice.coefficient = (fun _ α x =>
 initialEndpoint_orderedSupport (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
 (initialEndpoint_originalTuple α x)) ∧
 W.kernel = initialEndpoint_fermiKernel
 (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
 (initialEndpoint_fermiPoints w) ∧
 W.fermiPoint = initialEndpoint_fermiPoints w ∧ W.radius = d ∧
 conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤
 ENNReal.ofReal (initialEndpoint_initialBudget s.val η C c₁ β) ∧
 InitialEndpointMomentBudget W ε s κ
 (initialEndpoint_initialBudget s.val η C c₁ β) ∧
 InitialEndpointLocalization W ∧
 InitialEndpointScaleGain W ε s κ
 (initialEndpoint_initialBudget s.val η C c₁ β) ∧
 (∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
 (∀ (J: Finset FirstSourceEdge) (sites' : ℕ ≃ HexCoord)
 (window: Finset HexVertex) (r: ℕ),
 initialEndpoint_sourceMomentNorm
 (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
 (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
 L T D firstParametersProfile.toFun d sites' window)
 ⟨a.val/2, half_pos a.property⟩ c ρ r ≤
 ENNReal.ofReal ((Nat.factorial r: ℝ)/(a.val/2)^r) *
 ENNReal.ofReal (C*(δ+(ρ : ℝ)))) ∧
 ∀ (J: Finset FirstSourceEdge) (A: FirstSourceEdge → ℂ),
 (∀ e ∈ J, ‖A e‖ ≤ (ρ : ℝ)) → ∀ (v: ℝ) (root: HexVertex),
 (∑ e ∈ J, if root ∈ firstSourceFreeSupport e then
 ‖firstSourceFreeCoefficient D.weights twist A e‖ *
 Real.exp (v*(firstSourceFreeSupport e).card) else 0) ≤
 (6*Real.exp (2*v)) * (ρ : ℝ))
```

Clause correspondence:

- Fixed sufficiently small ε: `ε : ConditionalRGDegreeParameter` has
 `0 < ε.val < 1`; the proof works on this entire interval.
- Bulk dimer data: `w`, `F`, and its actual `RGCoefficientSplitCertificate Q`.
 The only external hypotheses are the honeycomb-parity, weighted-bulk and free-liquid inputs:
 `hparity`, `hbulk`, `hexistence`, respectively.
- The data can be chosen: the existential D is the actual constructed
 `firstParametersCutoff w d hd hdangle`, with its proved profile compatibility.
 L,T,a,R,C,c₁,s,κ,η are chosen before `∀ᶠ β` and before ξ,Q,twist,sites.
- Fixed degree reserve: c = 16/ε.val is chosen before the spatial choices.
 The same c is retained in all interaction and marked-source statements.
- First-step identification and exterior signs:
 `W.lattice.coefficient` is the ordered lift of `initialEndpoint_bulkSignedKernel`;
 this definition uses the actual `firstSourceCombinedSeriesTerm` and its
 connected-input sum, transported by `initialEndpoint_signedEffectiveKernel`.
 Signed enumeration independence and translation invariance are proved,
 rather than assumed. `W.kernel` includes the full unanchored Fermi phase.
- Small endpoint norm (Theorem 5.17 [`thm:conditional-renormalized-trees`]): `conditionalRGInfraredEndpointNorm ... W.kernel`
 is bounded by the explicit `initialEndpoint_initialBudget ... β`.
 Its `Tendsto ... (nhds 0)` clause proves δ(β) → 0.
- Uniformity in degree and range: the norm contains the full degree sum,
 all roots and labels, the nonroot factorial and the untruncated lattice sums.
 No degree or spatial truncation parameter occurs in any constant.
- Physical carrier and balance: W is a `RenormalizedQuasiparticleInteraction`;
 its lattice is alternating and translation invariant, and its unbalanced
 label coefficients vanish. Its Fermi points and radius are the original
 liquid roots and the SAME first-step d, with proved torus separation.
- Spatial moments (Theorem 5.17 [`thm:conditional-renormalized-trees`]): `W.lattice.moment_summable` gives every
 anchored spatial moment of this SAME coefficient. Its proof is
 `initialEndpoint_orderedMoment_summable`, using the positive spatial weight
 from the first-step norm, not a moment assumption.
- Separating local jets (Theorem 5.17 [`thm:conditional-renormalized-trees`]): `InitialEndpointLocalization W` is
 instantiated from `infraredLocalization_physical` on this W. It gives
 cross-flavor jet exclusion, the explicit physical local quadratic and
 quartic form, and both Taylor remainder gains, using W's own moments.
 The localization constant is absolute and fixed before W.
- Quantitative bound (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]):
 `InitialEndpointMomentBudget W ε s κ (initialEndpoint_initialBudget ... β)`
 bounds the SAME lattice moments by each degree spatial sum. The raw
 degree sum is `(n-1)! I_n`; the definition of `initialEndpoint_degreeBudget`
 is exactly `b_n = ε^{-n} s^{n/2-2} I_n`, and its full sum is bounded
 by the endpoint budget. The moment estimate uses `(n/s)^r` for r ≤ 2,
 so localization uses the budget, rather than unbounded moments.
- Scale gain (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]): the ∀m clause verifies the exponent
 n/2−2+r(n) ≥ 1 for every n=2m≥2; subtraction orders are 2,1,0 for
 n=2,n=4,n≥6, respectively. `InitialEndpointScaleGain W ε s κ` bounds
 the dimensionless physical remainder at every positive u ≤ s by
 4^n b_n ε^n (u/s)^(n/2−2+r(n)), with engineering scaling alone
 for n≥6. The degree reserve gives Σ 4^n b_n ≤ the displayed budget
 using the same b_n as in `InitialEndpointMomentBudget`.
- Marked-source moments (Theorem 5.17 [`thm:conditional-renormalized-trees`]): the ∀ρ,J,sites',window,r clause
 uses the actual `firstBulkWindowTaylorKernel`, the same L,T,D,a,R,C,c₁,
 and a strictly positive residual spatial exponent a/2. The original
 multi-index convention retains coincident and repeated marks; no
 distinctness condition appears.
- Free edge source (Theorem 5.17 [`thm:conditional-renormalized-trees`]): the final bound is
 `(6*exp(2*v))*ρ`, for the actual free-edge coefficient at every root.
 It is separate from the interaction budget and has no β-decay claim.
- No additional proof ingredient is a source hypothesis. Norm finiteness,
 balance, translation, moments, torus separation and localization are
 discharged internally on the actual first-step output.
-/
