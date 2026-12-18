-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
import Mathlib.Tactic

/-! # Actual original-field kernel summation for the full cutoff class

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The original paired-source series,
its logarithmic factorial and its nonempty output coefficients are retained.
The bound is independent of the family member and the output window.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Exact equality of marked norms of the original and transformed series. -/
theorem firstStepFamilySourceSeries_markedNorm_eq
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (a c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d))
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    firstTreeMarkedPolynomialNorm
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D member twist c site i) output a root =
    firstTreeMarkedPolynomialNorm
      (firstStepFamilyCanonicalSeriesTerm Q L T D member twist c site i) output a root := by
  unfold firstTreeMarkedPolynomialNorm
  apply Finset.sum_congr rfl
  intro U _
  rw [firstStepFamilyCanonicalSourceSeriesTerm_coordinate_norm Q L T D member twist c site hdet i U]

/-- Uniform first-step kernel summation means that one canonical packing
and spatial exponent serve all members, source parameters, twists and output
windows. The actual original paired-field coefficients, including their
factorials, are summed. Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
def FirstStepFamilyUniformKernelBounds {Ξ : Type} [TopologicalSpace Ξ]
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧
  ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
  ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
  ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
  ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ, ∀ member : ι,
  ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
  (∀ p : FirstTreeCanonicalInput,
    firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
    (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
  ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
  ∀ colour : Fin (2*dout) → Fin 4,
    (∀ root : Fin (2*dout),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D member twist c site i)
          (fun j => (colour j,firstTreeOutputCoordinate site j)) a root) ≤
        2*(ENNReal.ofReal ε*(18*ENNReal.ofReal (Real.exp (2*a))))) ∧
    (∀ U : Finset (Fin (2*dout)), U.Nonempty →
      Summable (fun i : FirstTreeInputTupleIndex FirstTreeCanonicalInput =>
        ‖(monomialBasis dout).coord U
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D member twist c site i)‖) ∧
      Summable (fun i : FirstTreeInputTupleIndex FirstTreeCanonicalInput =>
        (monomialBasis dout).coord U
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D member twist c site i)))

/-- Actual original-field kernel summation, with the numerical class scale
obligation exposed only at the internal helper boundary. -/
theorem firstStepFamilyUniformKernelBounds_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) : FirstStepFamilyUniformKernelBounds D F c := by
  obtain ⟨u,a,hu,ha,hab,haone,L,T,hmarked⟩ :=
    firstStepFamilyCanonicalMarked_of_smallScale_and_externalInputs hexistence hparity D F c hc hsmall
  refine ⟨a,ha,hab,haone,L,T,?_⟩
  intro ε hε
  filter_upwards [hmarked ε hε] with β hβmarked
  intro hβ ξ hξ Q member twist htwist
  obtain ⟨W,B,hgram,_⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  obtain ⟨hdet,hbound⟩ := hβmarked hβ ξ hξ Q member W B hgram twist htwist
  refine ⟨hdet,?_⟩
  intro dout site hinj colour
  have heq := firstStepFamilySourceSeries_markedNorm_eq Q L T D member twist a c site
    (fun j => (colour j,firstTreeOutputCoordinate site j))
  have hmarks (root : Fin (2*dout)) := (hbound dout site hinj colour).1 root
  refine ⟨?_,?_⟩
  · intro root
    simpa only [← fun i => heq root hdet i] using hmarks root
  · intro U hU
    obtain ⟨root,hr⟩ := hU
    apply firstTreeMarkedCoefficient_summable_of_norm_ne_top
      (fun i => firstStepFamilyCanonicalSourceSeriesTerm Q L T D member twist c site i)
      (fun j => (colour j,firstTreeOutputCoordinate site j)) a root _ U hr
    have hb := hmarks root
    simp only [← fun i => heq root hdet i] at hb
    exact ne_top_of_le_ne_top (by finiteness) hb

end TiltedIsing.Impl.RG
