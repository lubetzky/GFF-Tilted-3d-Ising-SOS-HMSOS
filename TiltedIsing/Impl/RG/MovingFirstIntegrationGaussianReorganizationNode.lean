-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization
public import TiltedIsing.Impl.RG.FirstStepFamilyMovingNode
public import TiltedIsing.Impl.RG.BulkFirstStepWindowKernels
import Mathlib.Tactic

/-! # Gaussian replacement and the moving bulk limit

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The finite-mode identities retain the determinant
quotient, and the actual original-field connected series has a dominated
input-window limit. Zero-cutoff modes are excluded from the slow carrier.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The physical finite-mode Gaussian identities of the proof of Lemma 5.27 [`lem:moving-first-integration`].
The determinant conditions occur only inside the normalized clause. -/
def MovingPhysicalGaussianReorganization
    (source : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter source.toSmall.s₀.1 source.toSmall.bStar) : Prop :=
  ∀ (n : ℕ)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (hchart : ∀ i, q i ∈ physicalDispersionLocalChart (sourceFastSetup source y) (ω i))
    (hpositive : ∀ i, 0 < movingSlowPhysicalModeCutoff (sourceFastSetup source y) (q i))
    (interaction : Algebra n),
    let P := sourceFastSetup source y
    berezin n (interaction * bilinearExp n
        (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) =
      berezin n ((interaction * bilinearExp n
          (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) *
        bilinearExp n
          (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) ∧
    (∀ (hμ : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0)
        (hD : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0),
      movingSlowGaussianDensity (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) interaction =
        (Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) *
          movingSlowGaussianDensity (movingSlowQuadraticKernel
              (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
              (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))
            (interaction * bilinearExp n
              (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) ∧
        Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) =
          ∏ i, movingSlowPhysicalModeDressedSymbol P (ω i) (q i) /
            movingSlowPhysicalModeBareSymbol P (ω i) (q i)) ∧
    (∀ i, physicalDispersionCutoff P
        (movingSlowPhysicalModeMomentum P (ω i) (q i)) =
          movingSlowPhysicalModeCutoff P (q i) ∧
      movingSlowPhysicalModeBareSymbol P (ω i) (q i) /
          (movingSlowPhysicalModeCutoff P (q i) : ℂ) =
        movingSlowPhysicalModeDressedSymbol P (ω i) (q i) /
              (movingSlowPhysicalModeCutoff P (q i) : ℂ) +
          movingSlowPhysicalModeJet P (ω i) (q i)) ∧
    (∀ k, physicalDispersionCutoff P k = 0 →
      physicalDressedDispersion P k = P.mu k)

/-- The actual original paired-field coefficients converge under restriction
of the interaction input supports, the proof of Lemma 5.27 [`lem:moving-first-integration`]. All output carriers
are finite; the logarithmic series retains its exact factorial. -/
def FirstStepFamilyBulkWindowLimits {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) : Prop :=
  ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
  ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
  ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
  ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
  ∀ member : ι, ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
  ∀ (d : ℕ) (site : Fin d → ℤ × ℤ), Function.Injective site →
  ∀ U : Finset (Fin (2*d)), U.Nonempty →
    Tendsto (fun window : Finset HexVertex =>
      ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        if firstBulkInputFootprint Sum.inl L T i ⊆ window then
          (monomialBasis d).coord U
            (firstStepFamilyCanonicalSourceSeriesTerm Q L T D member twist c site i)
        else 0) atTop (nhds (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          (monomialBasis d).coord U
            (firstStepFamilyCanonicalSourceSeriesTerm Q L T D member twist c site i)))

/-- The already dominated first-step limit applies to the full moving
class, without a new summability assumption. -/
theorem firstStepFamilyBulkWindowLimits_of_uniformKernelBounds
    {ι : Type*} {C : FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ)
    (h : FirstStepFamilyUniformKernelBounds D F c) :
    FirstStepFamilyBulkWindowLimits D F c := by
  obtain ⟨a,ha,hab,haone,L,T,hbound⟩ := h
  refine ⟨L,T,?_⟩
  filter_upwards [hbound 1 zero_lt_one] with β hβbound
  intro hβ ξ hξ Q member twist htwist d site hinj U hU
  have hs := ((hβbound hβ ξ hξ Q member twist htwist).2 d site hinj
    (fun _ => 0)).2 U hU
  apply tendsto_tsum_of_dominated_convergence hs.1
  · intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_atTop_subset
      (firstBulkInputFootprint Sum.inl L T i)] with window hwindow
    simp [hwindow]
  · exact Eventually.of_forall (fun window i => by split_ifs <;> simp)

/-- `lem:moving-first-integration#gaussian-reorganization`, the proof of Lemma 5.27 [`lem:moving-first-integration`].
The exact physical Gaussian replacement and the dominated original bulk
coefficient limit hold for the same moving family. The honeycomb-parity and free-liquid inputs only. -/
theorem movingFirstIntegrationGaussianReorganizationNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamily w s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        (∀ y k, physicalDispersionCutoff
          (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y) k ≠ 0 →
            K.externalMultiplier y k = 1) ∧
        FirstStepFamilyUniformNodeBounds K F c ∧
        FirstStepFamilyUniformKernelBounds K F c ∧
        FirstStepFamilyUniformSourceBounds K F c ∧
        FirstStepFamilyQuantitativeSourceBounds K F c ∧
        FirstStepFamilyBulkWindowLimits K F c ∧
        (∀ y, MovingPhysicalGaussianReorganization
          (kasteleynMovingFastFamily w s b hb hs hbsmall) y) := by
  obtain ⟨ε,hε,hnode⟩ := movingCutoffFirstStepNode_of_externalInputs
    hexistence hparity w F c hc
  refine ⟨ε,hε,?_⟩
  intro s hsε b hb hbε
  obtain ⟨hs,hbsmall,C,K,hscale,hw,hkernel,hext,hplateau,hgram,hbounds,hsources,hquant⟩ :=
    hnode s hsε b hb hbε
  refine ⟨hs,hbsmall,C,K,hscale,hw,hkernel,hext,hplateau,hgram,hbounds,hsources,hquant,
    firstStepFamilyBulkWindowLimits_of_uniformKernelBounds K F c hbounds,?_⟩
  intro y n ω q hchart hpositive interaction
  exact movingFirstIntegrationGaussianReorganization_physicalAlgebraHelper
    (kasteleynMovingFastFamily w s b hb hs hbsmall) y ω q hchart hpositive interaction

/-!
## Statement — `lem:moving-first-integration#gaussian-reorganization`

Verbatim Lean statement:

```lean
theorem movingFirstIntegrationGaussianReorganizationNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamily w s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        (∀ y k, physicalDispersionCutoff
          (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y) k ≠ 0 →
            K.externalMultiplier y k = 1) ∧
        FirstStepFamilyUniformNodeBounds K F c ∧
        FirstStepFamilyUniformKernelBounds K F c ∧
        FirstStepFamilyUniformSourceBounds K F c ∧
        FirstStepFamilyQuantitativeSourceBounds K F c ∧
        FirstStepFamilyBulkWindowLimits K F c ∧
        (∀ y, MovingPhysicalGaussianReorganization
          (kasteleynMovingFastFamily w s b hb hs hbsmall) y)
```

* Fixed original model and admissible interaction: `w` and `F`.
* The honeycomb-parity and free-liquid inputs: `hexistence` and `hparity`, as in the first-step limit.
* Small fixed scales and uniform moving parameter: `ε` precedes `s`, `b`,
  and every `y`; the parameter carrier is `|y| ≤ b*s₀`.
* Original fast covariance: `hkernel`'s displayed equality, with the original
  Kasteleyn symbol retained by `K.weights = w`.
* The first-step bounds retain their common constants before `y`.
* Finite Fourier grids, all retained modes and arbitrary insertions:
  `MovingPhysicalGaussianReorganization`, universally over `n`, `ω`, `q`,
  `hchart`, `hpositive`, and `interaction`.
* Modewise inverse covariance identity `μ/χ = D/χ + J`: the third conjunct
  of that predicate; it identifies the full cutoff with the chart cutoff.
* Compensating interaction: `bilinearExp n (movingSlowJetKernel ...)`
  multiplying the original insertion in the first two conjuncts.
* Exact determinant retention: the normalized identity explicitly multiplies
  by `det K_D / det K_μ` and identifies it with `∏ D/μ`.
* Singular eigenvalues: the unnormalized first conjunct has no determinant
  premise. `hμ` and `hD` occur only within the normalized second conjunct.
* Cutoff-zero modes: omitted from `Fin n` by `hpositive`; the final conjunct
  gives `D=μ` there, hence their determinant contribution is one wherever
  a ratio is defined.
* Dominated bulk limit (the proof of Lemma 5.27 [`lem:moving-first-integration`]): `FirstStepFamilyBulkWindowLimits`
  is the limit of the actual original paired-field connected series on
  each fixed output, under restriction of interaction supports only. Its
  summands include the exact logarithmic factorial; no convergence premise
  is added to this node. Absolute domination is obtained from the preceding
  `FirstStepFamilyUniformKernelBounds` conclusion. Scalar Gaussian
  determinants remain in the finite-mode formula rather than discarded
  through an infinite product.
* No endpoint jet continuity assertion is made by this node.
-/

end TiltedIsing.Impl.RG
