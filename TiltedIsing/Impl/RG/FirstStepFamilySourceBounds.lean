-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceCombinedCriterion
public import TiltedIsing.Impl.RG.FirstStepFamilyKernelBounds
import Mathlib.Tactic

/-! # Uniform bounds for the original mixed-source cumulant series

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. A single positive source radius and
finite spatial bound serve every family member and finite source set.
Sources remain in the original Gaussian cumulants, with their paired order.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Uniform source bounds for the actual original-field series: a common
polydisc radius, a common spatial exponent, a finite marked norm and absolute
convergence of every nonempty output coefficient. The finite source set is
quantified after all constants and the temperature threshold (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]).
-/
def FirstStepFamilyUniformSourceBounds {Ξ : Type} [TopologicalSpace Ξ]
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) : Prop :=
  ∃ a R : ℝ, 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧ 0 < R ∧ R ≤ 1 ∧
  ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
  ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
  ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ, ∀ member : ι,
  ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
  ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
  (∀ e, ‖A e‖ ≤ R) → (∀ e ∈ J, ‖Afree e‖ ≤ R) →
  ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
  ∀ colour : Fin (2*dout) → Fin 4,
    (∀ root : Fin (2*dout),
      (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
        firstTreeMarkedPolynomialNorm
          (firstStepFamilySourceCombinedSeriesTerm (firstSourceFiniteInputMap J)
            (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
            L T D member c site i)
          (fun j => (colour j,firstTreeOutputCoordinate site j)) a root) ≤ M) ∧
    (∀ U : Finset (Fin (2*dout)), U.Nonempty →
      Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
        ‖firstStepFamilySourceCombinedLogCoefficient L T D member c site (firstSourceFiniteInputMap J)
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) i U‖) ∧
      Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
        firstStepFamilySourceCombinedLogCoefficient L T D member c site (firstSourceFiniteInputMap J)
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) i U))

/-- Mixed-source summation with the scale obligation only at the internal
class helper boundary; every source and member shares the same radius. -/
theorem firstStepFamilyUniformSourceBounds_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) : FirstStepFamilyUniformSourceBounds D F c := by
  obtain ⟨u,a,R,hu,ha,hab,haone,hR,hRone,L,T,M,hM,hcriterion⟩ :=
    firstStepFamilySourceCombinedSpatialCriterion_of_smallScale_and_externalInputs
      hexistence hparity D F c hc hsmall
  refine ⟨a,R,ha,hab,haone,hR,hRone,L,T,2*(M*(18*ENNReal.ofReal (Real.exp (2*a)))),
    by finiteness,?_⟩
  filter_upwards [hcriterion] with β hβcriterion
  intro hβ ξ hξ Q member twist htwist J A Afree hA hAfree dout site hinj colour
  obtain ⟨W,B,hgram,_⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  obtain ⟨hdet,hroot⟩ := hβcriterion hβ ξ hξ Q member W B hgram twist htwist
  have hdet' (p : FirstSourceFiniteInput J)
      (hp : (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) p ≠ 0) :=
    firstSourceCombinedCoefficient_active_det Q L T D.weights twist A J Afree hdet
      (firstSourceFiniteInputMap J p) hp
  have hroot' : ∀ x, firstTreePatternSeries
      (fun p : FirstSourceFiniteInput J =>
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (firstSourceFiniteInputMap J p))).image
          firstTreePatchVertexEquiv)
      (firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D member a c
        (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B)
      (firstStepFamilyEndpointEdges D (2*a)) x ≤ M := by
    simpa only [← firstSourceCombinedPattern_support L T] using hroot J A Afree hA hAfree
  have hbound (root : Fin (2*dout)) := firstStepFamilySourceCombinedSeries_marked_bound_of_rooted_bound
    (firstSourceFiniteInputMap J)
    (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
    L T D member a c ha.le C.externalExponent_pos.le hab haone hc (D.external_summable member)
    site hinj colour root (3*C.ordinaryMass) u W B hgram hdet' M hroot'
  refine ⟨hbound,?_⟩
  intro U hU
  obtain ⟨root,hr⟩ := hU
  exact firstStepFamilySourceCombinedLogCoefficient_summable_of_marked _ _ L T D member c site
    (fun j => (colour j,firstTreeOutputCoordinate site j)) a root
    (ne_top_of_le_ne_top (by finiteness) (hbound root)) U hr

end TiltedIsing.Impl.RG
