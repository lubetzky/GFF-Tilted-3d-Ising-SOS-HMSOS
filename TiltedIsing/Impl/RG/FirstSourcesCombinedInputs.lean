-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesFreeEdges
public import TiltedIsing.Impl.RG.FirstTreesSourceCumulants
import Mathlib.Tactic

/-! # Interaction and pure free-source vertices in one Gaussian cumulant

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The disjoint union retains both kinds of vertices,
including repetitions. Free vertices use the identity transformation;
interaction vertices use the actual canonical selected patches.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- One original black–white edge, with no selected patch. -/
def firstSourceFreePatch (e : FirstSourceEdge) : SelectedPatchSupport 1 0 where
  black _ := e.1
  white _ := honeycombNeighborCoord e.1 e.2
  black_injective := fun _ _ _ => Subsingleton.elim _ _
  white_injective := fun _ _ _ => Subsingleton.elim _ _
  patch _ := none

theorem firstSourceFreePatch_matrix (e : FirstSourceEdge) (w : LiquidHoneycombWeights) :
    selectedPatchMatrix (firstSourceFreePatch e) w = 1 := by
  ext i j
  simp [selectedPatchMatrix,firstSourceFreePatch,Matrix.one_apply]

theorem firstSourceFreePatch_support (e : FirstSourceEdge) :
    firstTreePatchSupport (firstSourceFreePatch e) =
      (firstSourceFreeSupport e).image firstTreePatchVertexEquiv := by
  simp [firstTreePatchSupport,firstSourceFreePatch,firstTreePatchWhitePosition,
    firstSourceFreeSupport,firstTreePatchVertexEquiv,blackVertex,whiteVertex]

/-- Complete input carrier for the combined interaction and free source.
The second summand is independent of the thin/fat coefficient split. -/
abbrev FirstSourceCombinedInput := FirstTreeCanonicalInput ⊕ FirstSourceEdge

/-- Actual selected matrices for every member of the combined family. -/
noncomputable def firstSourceCombinedData (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) :
    FirstSourceCombinedInput → Σ n t, SelectedPatchSupport n t
  | .inl p => firstTreeCanonicalInputData L T p
  | .inr e => ⟨1,0,firstSourceFreePatch e⟩

/-- Source coefficients of the original complete vertices, before any
Gaussian contraction. The finite set restricts only the pure sources.
Interaction-derived sources retain their original edge multipliers. -/
noncomputable def firstSourceCombinedCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ)
    (A : (HexVertex × HexVertex) → ℂ) (J : Finset FirstSourceEdge)
    (B : FirstSourceEdge → ℂ) : FirstSourceCombinedInput → ℂ
  | .inl p => rgPlanarPatternSourceMultiplier p.1 A *
      firstTreeCanonicalInputCoefficient Q w twist p
  | .inr e => if e ∈ J then firstSourceFreeCoefficient w twist B e else 0

/-- The added source vertices require no new nonvanishing determinant
input: their transformation is the literal identity. At interaction
vertices the original active-determinant condition suffices even after
multiplication by the original source factors. -/
theorem firstSourceCombinedCoefficient_active_det
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (A : (HexVertex × HexVertex) → ℂ)
    (J : Finset FirstSourceEdge) (B : FirstSourceEdge → ℂ)
    (hdet : ∀ p, firstTreeCanonicalInputCoefficient Q w twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 w).det ≠ 0)
    (p : FirstSourceCombinedInput)
    (hp : firstSourceCombinedCoefficient Q w twist A J B p ≠ 0) :
    (selectedPatchMatrix (firstSourceCombinedData L T p).2.2 w).det ≠ 0 := by
  cases p with
  | inl p =>
      apply hdet p
      exact (mul_ne_zero_iff.mp hp).2
  | inr e =>
      change (selectedPatchMatrix (firstSourceFreePatch e) w).det ≠ 0
      rw [firstSourceFreePatch_matrix,Matrix.det_one]
      exact one_ne_zero

/-- Paired edge-source order `ψ_b ψ_w` (Lemma 4.2 [`lem:pattern-algebra`]; Remark 4.5 [`rem:rg-sources`]).
The full-vector map sends `true` to black and `false` to white. -/
noncomputable def firstSourceCombinedWord (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (p : FirstSourceCombinedInput) : List (Fin (firstSourceCombinedData L T p).1 × Bool) :=
  match p with
  | .inl p => firstTreeCanonicalSourceWord L T p
  | .inr _ => by
      change List (Fin 1 × Bool)
      exact [(0,true),(0,false)]

theorem firstSourceCombinedWord_perm (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (p : FirstSourceCombinedInput) :
    (firstSourceCombinedWord L T p).Perm
      (List.ofFn (fun i : Fin (firstSourceCombinedData L T p).1 => (i,true)) ++
        List.ofFn (fun i : Fin (firstSourceCombinedData L T p).1 => (i,false))) := by
  cases p with
  | inl p => exact firstTreeCanonicalSourceWord_perm L T p
  | inr e =>
      change ([(0,true),(0,false)] : List (Fin 1 × Bool)).Perm
        ((List.ofFn (fun i : Fin 1 => (i,true))) ++ List.ofFn (fun i : Fin 1 => (i,false)))
      decide

/-- The actual mixed Gaussian connected coefficient, with the original
fast covariance, slow convolutions, and original paired word at each
complete vertex. In particular the source is inside the cumulant. -/
noncomputable def firstSourceCombinedCumulant
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) : Algebra d :=
  let S := fun v => (firstSourceCombinedData L T (p v)).2.2
  let e := firstTreePatchOriginalExternal S D ζ radius c site
  gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
    (fun v => coefficient v • ((firstSourceCombinedWord L T (p v)).map
      (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod)

/-- The combined physical coefficient is estimated by the same actual
transformed coefficient as the interaction series. Every reordering
phase is proved to have modulus one; the complex expression is not
redefined to discard its sign. -/
theorem firstSourceCombinedCumulant_coordinate_norm
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ)
    (hdet : ∀ v, coefficient v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (p v)).2.2 D.weights).det ≠ 0)
    (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U
      (firstSourceCombinedCumulant L T D ζ radius c site p coefficient)‖ =
    ‖(monomialBasis d).coord U (firstTreePatchCumulant
      (fun v => (firstSourceCombinedData L T (p v)).2.2) D coefficient
      (firstTreePatchConvolutionVector
        (fun v => (firstSourceCombinedData L T (p v)).2.2) D ζ radius c site))‖ := by
  let S := fun v => (firstSourceCombinedData L T (p v)).2.2
  let e := firstTreePatchOriginalExternal S D ζ radius c site
  have hphase (v : Fin (r+1)) : ∃ z : ℂ, ‖z‖ = 1 ∧
      coefficient v • ((firstSourceCombinedWord L T (p v)).map
        (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod =
      z • (coefficient v • firstTreePatchFullInput e v) := by
    obtain ⟨z,hz,he⟩ := firstTreeExteriorWord_perm_phase
      (firstSourceCombinedWord_perm L T (p v))
      (fun x => firstTreePatchFullVector e (⟨v,x.1⟩,x.2))
    refine ⟨z,hz,?_⟩
    simp only [List.map_append,List.prod_append,List.map_ofFn,Function.comp_def,
      List.prod_ofFn,← ExteriorAlgebra.ιMulti_apply] at he
    rw [he,smul_comm]
    rfl
  apply (firstTreeCumulant_coordinate_norm_of_phases
    (firstTreePatchOriginalCovariance S D) _ _ hphase U).trans
  rw [firstTreePatchOriginalCumulant_eq S D ζ radius c site coefficient hdet]

/-- Finite marked-tree comparison for the combined actual source and
interaction family. Ordinary Gram norms and actual slow-convolution
budgets are paid at free vertices as well as at interaction vertices.
This is a conditional internal helper, not the source node. -/
theorem firstSourceCombinedCumulant_envelope_bound
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (hdet : ∀ v, coefficient v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (p v)).2.2 D.weights).det ≠ 0)
    (hw : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 x‖))
    (hb : ∀ v i, Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstBalanceBlackKernel (firstSourceCombinedData L T (p v)).2.2
        D.weights ζ (2*radius) i x‖)) :
    let S := fun v => (firstSourceCombinedData L T (p v)).2.2
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal ‖(monomialBasis d).coord U
      (firstSourceCombinedCumulant L T D ζ radius c site p coefficient)‖) ≤
    ENNReal.ofReal (∏ v, firstTreePaddedPatchEnvelope (S v) D ζ radius a c
      (coefficient v) W B) *
      ∑ tree : {tree : Finset (ForestPair (Fin (r+1))) // tree ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (firstTreeFastEndpointEdges D a)
          (firstTreePatchSupport (S (firstTreeLabelledParent tree j)))
          (firstTreePatchSupport (S j.succ)) := by
  dsimp only
  simp_rw [firstSourceCombinedCumulant_coordinate_norm L T D ζ radius c site p coefficient hdet]
  exact firstTreePatchCumulant_envelope_bound _ D ζ radius a c ha hc coefficient _ Cg u₀ W B
    hgram (firstTreePatchConvolutionVector_budget _ D ζ radius a c ha hc site hinj hw hb)

end TiltedIsing.Impl.RG
