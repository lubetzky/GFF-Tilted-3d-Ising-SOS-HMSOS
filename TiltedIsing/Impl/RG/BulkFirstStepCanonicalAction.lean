-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalInsertion
import Mathlib.Tactic

/-! # The complete thin/fat and free-source action on physical fields

Remark 4.5 [`rem:rg-sources`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. Recombination is performed before
exponentiation, and consequently before Gaussian integration. No
determinant nonvanishing condition is needed for this equality.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- Both labels of every interaction and all selected free-source edges.
The finite physical window is encoded by the independently chosen finite
pattern and source sets, rather than by a coefficient truncation. -/
abbrev FirstBulkFinitePhysicalInput (P : Finset RGPlanarPattern)
    (J : Finset FirstSourceEdge) := (P × Bool) ⊕ J

/-- Inclusion of this entire finite family in the original mixed carrier. -/
def firstBulkFinitePhysicalInputMap (P : Finset RGPlanarPattern) (J : Finset FirstSourceEdge) :
    FirstBulkFinitePhysicalInput P J → FirstSourceCombinedInput
  | .inl (p,b) => .inl (p.val,b)
  | .inr e => .inr e.val

/-- The original complete mixed action, evaluated at the actual physical
endpoints of each selected-patch slot (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def firstBulkCanonicalPhysicalAction
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (A : (HexVertex × HexVertex) → ℂ)
    (P : Finset RGPlanarPattern) (J : Finset FirstSourceEdge) (Afree : FirstSourceEdge → ℂ)
    {d : ℕ} (field : HexVertex → GeneratorSpace d) : Algebra d :=
  ∑ i : FirstBulkFinitePhysicalInput P J,
    firstSourceCombinedCoefficient Q w twist A J Afree (firstBulkFinitePhysicalInputMap P J i) •
      ((firstSourceCombinedWord L T (firstBulkFinitePhysicalInputMap P J i)).map
        (fun x => ExteriorAlgebra.ι ℂ
          (firstBulkPhysicalSlotField
            (firstSourceCombinedData L T (firstBulkFinitePhysicalInputMap P J i)).2.2 field x))).prod

/-- Independently specified original action `V_A+J_A`, with the unsplit
admissible coefficients and the source's edge factors (Remark 4.5 [`rem:rg-sources`]).
The dual order reflects the white-row inverse-kernel convention. -/
noncomputable def firstBulkOriginalPhysicalAction
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ)
    (A : (HexVertex × HexVertex) → ℂ) (P : Finset RGPlanarPattern)
    (J : Finset FirstSourceEdge) (Afree : FirstSourceEdge → ℂ)
    {d : ℕ} (field : HexVertex → GeneratorSpace d) : Algebra d :=
  (∑ p ∈ P,
    (rgPlanarPatternSourceMultiplier p A * (F.planarCoefficient β ξ p : ℂ) *
      ∏ e ∈ rgPlanarPatternEdges p, rgPlanarBerezinEdgeCoefficient w twist e) •
        ((firstTreePlanarSourceWord p).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod) +
  ∑ e ∈ J, firstSourceFreeCoefficient w twist Afree e •
    (ExteriorAlgebra.ι ℂ (field (whiteVertex (honeycombNeighborCoord e.1 e.2))) *
      ExteriorAlgebra.ι ℂ (field (blackVertex e.1)))

/-- The full canonical action equals the original source-and-pattern
action, for arbitrary fields, coefficients, and complex source values.
This is an exact finite-family assertion, not a comparison of norms. -/
theorem firstBulkCanonicalPhysicalAction_eq_original
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (A : (HexVertex × HexVertex) → ℂ)
    (P : Finset RGPlanarPattern) (J : Finset FirstSourceEdge) (Afree : FirstSourceEdge → ℂ)
    {d : ℕ} (field : HexVertex → GeneratorSpace d) :
    firstBulkCanonicalPhysicalAction Q L T w twist A P J Afree field =
      firstBulkOriginalPhysicalAction F β ξ w twist A P J Afree field := by
  unfold firstBulkCanonicalPhysicalAction firstBulkOriginalPhysicalAction
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · rw [← Finset.sum_coe_sort P]
    apply Finset.sum_congr rfl
    intro p hp
    change (∑ b : Bool, _ • _) = _
    simpa only [firstBulkFinitePhysicalInputMap,firstSourceCombinedCoefficient,
      firstSourceCombinedWord,firstSourceCombinedData] using
      firstBulkCanonicalInsertion_recombine Q L T w twist A field p.val
  · rw [← Finset.sum_coe_sort J]
    apply Finset.sum_congr rfl
    intro e he
    change (if e.val ∈ J then _ else 0) • _ = _
    rw [if_pos e.property]
    change firstSourceFreeCoefficient w twist Afree e.val •
      ((firstSourceCombinedWord L T (.inr e.val)).map (fun x => ExteriorAlgebra.ι ℂ
        (firstBulkPhysicalSlotField (firstSourceFreePatch e.val) field x))).prod = _
    rw [firstBulkFreeWord_physical]

set_option backward.isDefEq.respectTransparency false in
/-- Recombination persists under analytic exponentiation and every
actual Gaussian Berezin functional, including singular covariances. -/
theorem firstBulkCanonicalPhysicalGaussian_eq_original
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (A : (HexVertex × HexVertex) → ℂ)
    (P : Finset RGPlanarPattern) (J : Finset FirstSourceEdge) (Afree : FirstSourceEdge → ℂ)
    {d : ℕ} (field : HexVertex → GeneratorSpace d) (C : Matrix (Fin d) (Fin d) ℂ) :
    gaussianCovarianceFunctional C
      (NormedSpace.exp (firstBulkCanonicalPhysicalAction Q L T w twist A P J Afree field)) =
    gaussianCovarianceFunctional C
      (NormedSpace.exp (firstBulkOriginalPhysicalAction F β ξ w twist A P J Afree field)) := by
  rw [firstBulkCanonicalPhysicalAction_eq_original]

end TiltedIsing.Impl.RG
