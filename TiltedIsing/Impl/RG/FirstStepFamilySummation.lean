-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyDomination
public import TiltedIsing.Impl.RG.FirstStepFamilySeries
public import TiltedIsing.Impl.RG.FirstTreesMarkedConvergence
import Mathlib.Tactic

/-! # Uniform summation of the actual canonical family cumulants

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The temperature threshold serves the
whole class, every coefficient certificate, and every finite output window.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The actual all-order canonical marked series is uniformly small.
No rooted-series bound is a premise. The only numerical helper premise
is the explicit scale inequality, discharged by the moving-class construction. -/
theorem firstStepFamilyCanonicalMarked_of_smallScale_and_externalInputs
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u a : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
    ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
    ∀ member : ι,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
    (∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
    ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
    ∀ colour : Fin (2*dout) → Fin 4,
      (∀ root : Fin (2*dout),
        (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSeriesTerm Q L T D member twist c site i)
            (fun j => (colour j,firstTreeOutputCoordinate site j)) a root) ≤
          2*(ENNReal.ofReal ε*(18*ENNReal.ofReal (Real.exp (2*a))))) ∧
      (∀ U : Finset (Fin (2*dout)), U.Nonempty →
        Summable (fun i : FirstTreeInputTupleIndex FirstTreeCanonicalInput =>
          ‖(monomialBasis dout).coord U
            (firstStepFamilyCanonicalSeriesTerm Q L T D member twist c site i)‖) ∧
        Summable (fun i : FirstTreeInputTupleIndex FirstTreeCanonicalInput =>
          (monomialBasis dout).coord U
            (firstStepFamilyCanonicalSeriesTerm Q L T D member twist c site i))) := by
  obtain ⟨u,a,K,hu,ha,hab,haone,hK,L,T,hrow,hdom⟩ :=
    firstStepFamilyCanonicalDomination_of_smallScale_and_externalInputs hexistence hparity D F c hc hsmall
  refine ⟨u,a,hu,ha,hab,haone,L,T,?_⟩
  intro ε hε
  have hP : 0 < freeDimerPressure D.weights/2 := by
    have := (fatPatternPositivePressure D.weights).2
    positivity
  filter_upwards [hdom,firstTreeAdmissiblePatternSeries_small_of_row F K
    (freeDimerPressure D.weights/2) hP (firstStepFamilyEndpointEdges D (2*a)) (8*C.rowMass)
    (by have := C.rowMass_pos; positivity) hrow ε hε] with β hactual hseries
  intro hβ ξ hξ Q member W B hgram twist htwist
  obtain ⟨hdet,ht,hf⟩ := hactual hβ ξ hξ Q member W B hgram twist htwist
  have hroot (x : HexVertex) :=
    (firstTreeCanonicalPatternSeries_le _ F β K ξ (freeDimerPressure D.weights/2)
      ht hf _ x).trans (hseries hβ ξ hξ x)
  refine ⟨hdet,?_⟩
  intro dout site hinj colour
  have hbound (root : Fin (2*dout)) :=
    firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L T D member twist a c
      ha.le C.externalExponent_pos.le hab haone hc (D.external_summable member)
      site hinj colour root (3*C.ordinaryMass) u W B hgram (ENNReal.ofReal ε) hroot
  refine ⟨hbound,?_⟩
  intro U hU
  obtain ⟨root,hr⟩ := hU
  apply firstTreeMarkedCoefficient_summable_of_norm_ne_top
    (fun i => firstStepFamilyCanonicalSeriesTerm Q L T D member twist c site i)
    (fun j => (colour j,firstTreeOutputCoordinate site j)) a root _ U hr
  exact ne_top_of_le_ne_top (by finiteness) (hbound root)

end TiltedIsing.Impl.RG
