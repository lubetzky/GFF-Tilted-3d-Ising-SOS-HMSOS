-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointFast
public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedKernel
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.MovingFirstIntegrationEndpointContinuityHelper
import TiltedIsing.Impl.RG.TorusFirstTreesLocalCumulantContinuity
import Mathlib.Tactic

/-! # Finite signed first-integration terms at moving weights -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge
open scoped BigOperators FirstSourceGaussianBanach

private theorem continuous_twoColourVector {X : Type*} [TopologicalSpace X] {d : ℕ}
    (f g : X → Fin d → ℂ) (hf : ∀ j, Continuous fun t => f t j)
    (hg : ∀ j, Continuous fun t => g t j) :
    Continuous fun t => firstTreeTwoColourVector (f t) (g t) := by
  apply continuous_pi
  intro j
  unfold firstTreeTwoColourVector
  generalize Fin.cast (two_mul d) j = k
  induction k using Fin.addCases with
  | left j => simpa only [Fin.append_left] using hf j
  | right j => simpa only [Fin.append_right] using hg j

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_gaussianCoefficient
    {X V : Type*} [TopologicalSpace X] [Fintype V] [LinearOrder V] {n d : ℕ}
    (M : X → Matrix (Fin n) (Fin n) ℂ) (ins : X → V → GaussianExternalAlgebra n d)
    (hM : Continuous M) (hins : Continuous ins) (U : Finset (Fin (2 * d))) :
    Continuous fun t => (monomialBasis d).coord U (gaussianCovarianceJointCumulant (M t) (ins t)) := by
  let f (p : Matrix (Fin n) (Fin n) ℂ × (V → GaussianExternalAlgebra n d)) :=
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant p.1 p.2)
  change Continuous (f ∘ fun t => (M t, ins t))
  exact (torusFirstTrees_continuous_connectedCoefficient U).comp (hM.prodMk hins)

set_option backward.isDefEq.respectTransparency false in
/-- A literal paired-edge summand of the signed moving first integration
is continuous jointly in the weights and physical chart parameter.
The two kernel premises are precisely the fast and ordinary external
rows of the original action. The dimer factors vary inside the same
original Grassmann words. See the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgFirstStepSignedTerm_continuous_of_jointRows
    {X I Y : Type*} [TopologicalSpace X] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : I → FirstStepFamilyData Y C) (i : X → I) (y : X → Y)
    (hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (K (i t)).weights)
    (hfast : ∀ x, Continuous fun t => (K (i t)).covariance.kernel (y t) x)
    (hext : ∀ x, Continuous fun t => (K (i t)).externalKernel (y t) x)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (p : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2 * d))) :
    Continuous fun t =>
      (monomialBasis d).coord U (firstStepFamilyCanonicalSourceSeriesTerm Q L T (K (i t))
        (y t) twist c site p) := by
  classical
  let n := Fintype.card (Σ v : Fin (p.1 + 1), Fin (firstTreeCanonicalInputData L T (p.2 v)).1)
  let S := fun v => (firstTreeCanonicalInputData L T (p.2 v)).2.2
  let M (t : X) : Matrix (Fin n) (Fin n) ℂ :=
    firstStepFamilyPatchOriginalCovariance S (K (i t)) (y t)
  let E (t : X) := firstStepFamilyPatchOriginalExternal S (K (i t)) (y t) c site
  have hM : Continuous M := continuous_pi fun a => continuous_pi fun b => hfast _
  have hE (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L T (p.2 v)).1)) :
      Continuous fun t => E t x := by
    simp only [E, firstStepFamilyPatchOriginalExternal]
    split_ifs
    · exact continuous_twoColourVector _ _ (fun j => continuous_const.mul (hext _))
        (fun _ => continuous_const)
    · exact continuous_twoColourVector _ _ (fun _ => continuous_const)
        (fun j => continuous_const.mul (hext _))
  have hweight (r : Fin 3) : Continuous fun t => rgBerezinLiquidEdgeWeight (K (i t)).weights r := by
    have h (j : Fin 3) : Continuous fun t =>
        (coefficientRgLiquidWeightCoordinates (K (i t)).weights j : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_apply j).comp hw)
    fin_cases r
    · simpa [rgBerezinLiquidEdgeWeight, coefficientRgLiquidWeightCoordinates] using h 2
    · simpa [rgBerezinLiquidEdgeWeight, coefficientRgLiquidWeightCoordinates] using h 1
    · simpa [rgBerezinLiquidEdgeWeight, coefficientRgLiquidWeightCoordinates] using h 0
  have hcoefficient (v : Fin (p.1 + 1)) :
      Continuous fun t => firstTreeCanonicalInputCoefficient Q (K (i t)).weights twist (p.2 v) := by
    unfold firstTreeCanonicalInputCoefficient
    exact continuous_const.mul (continuous_finsetProd _ fun e _ =>
      (hweight (edgeOrientation e.1 e.2)).mul continuous_const)
  let Lι : GeneratorSpace n × GeneratorSpace d →ₗ[ℂ] GaussianExternalAlgebra n d :=
    ExteriorAlgebra.ι ℂ
  let word (v : Fin (p.1 + 1)) (t : X) : GaussianExternalAlgebra n d :=
    ((firstTreeCanonicalSourceWord L T (p.2 v)).map (fun x =>
      Lι (firstTreePatchFullVector (E t) (⟨v, x.1⟩, x.2)))).prod
  have hword (v : Fin (p.1 + 1)) : Continuous (word v) := by
    unfold word
    exact continuous_list_prod (M := GaussianExternalAlgebra n d) _ fun x _ =>
      Lι.continuous_of_finiteDimensional.comp (continuous_const.prodMk (hE (⟨v, x.1⟩, x.2)))
  let ins (t : X) (v : Fin (p.1 + 1)) : GaussianExternalAlgebra n d :=
    firstTreeCanonicalInputCoefficient Q (K (i t)).weights twist (p.2 v) • word v t
  have hins : Continuous ins :=
    continuous_pi fun v => (hcoefficient v).smul (hword v)
  have hcumulant := continuous_gaussianCoefficient M ins hM hins U
  refine (hcumulant.const_mul (((p.1 + 1).factorial : ℂ)⁻¹)).congr fun t => ?_
  rw [firstStepFamilyCanonicalSourceSeriesTerm, map_smul, smul_eq_mul]
  rfl

/-- The signed moving kernel inherits joint continuity from one summable
term majorant for its literal series at each fixed nonempty physical support.
The sign, label ordering and symmetry factor are those of the first step.
See the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgFirstStepSignedKernel_continuous_of_jointRows_and_majorant
    [LinearOrder FieldOccurrence] {X I Y : Type*} [TopologicalSpace X]
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : I → FirstStepFamilyData Y C) (i : X → I) (y : X → Y)
    (hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (K (i t)).weights)
    (hfast : ∀ x, Continuous fun t => (K (i t)).covariance.kernel (y t) x)
    (hext : ∀ x, Continuous fun t => (K (i t)).externalKernel (y t) x)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (S : Finset FieldOccurrence)
    (hmajorant : S.Nonempty ∧ FirstTreePhysicalSupport S →
      let d := firstTreeSupportWindowSize sites S
      ∃ M : FirstTreeInputTupleIndex FirstTreeCanonicalInput → ℝ,
        Summable M ∧ ∀ t p,
          ‖(monomialBasis d).coord (firstTreeWindowLabels sites d S)
            (firstStepFamilyCanonicalSourceSeriesTerm Q L T (K (i t)) (y t) 1 c
              (firstTreeWindowSite sites d) p)‖ ≤ M p) :
    Continuous fun t => movingFirstStepSignedKernel Q (K (i t)) L T c sites (y t) S := by
  unfold movingFirstStepSignedKernel
  by_cases hS : S.Nonempty ∧ FirstTreePhysicalSupport S
  · simp only [hS]
    obtain ⟨M, hsum, hM⟩ := hmajorant hS
    apply continuous_const.mul
    exact movingFirstIntegration_uniformSeriesContinuous _ M
      (coefficientRgFirstStepSignedTerm_continuous_of_jointRows Q K i y hw hfast hext L T 1 c _ · _)
      hsum hM
  · simp only [hS, ite_false]
    exact continuous_const

end TiltedIsing.Impl.RG
