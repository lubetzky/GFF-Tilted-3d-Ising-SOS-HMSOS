-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraBridge
public import TiltedIsing.Impl.RG.BulkFirstStepTranslatedSlots
public import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Recombining the actual canonical insertion before Gaussian integration

Remark 4.5 [`rem:rg-sources`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. The physical field is supplied independently
of the selected patches. Undoing the Fourier-coordinate adapter identifies
every original slot with its physical endpoint. Both thin/fat labels then
give the same complete monomial, and their coefficients recombine exactly.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- The physical endpoint field on an original selected-patch slot.
The Gaussian black slot represents a physical white endpoint and conversely;
this is the dual inverse-matrix convention of the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
noncomputable def firstBulkPhysicalSlotField {n t d : ℕ}
    (S : SelectedPatchSupport n t) (field : HexVertex → GeneratorSpace d)
    (x : Fin n × Bool) : GeneratorSpace d :=
  field (firstTreePatchVertexEquiv.symm (firstTreeOriginalSlotPosition S x))

/-- Canonical complete words, evaluated at their actual physical endpoints,
are the original dual paired words. No equality of Gaussian moments is
being used to replace equality of the underlying insertions. -/
theorem firstBulkCanonicalWord_physical {d : ℕ}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (field : HexVertex → GeneratorSpace d) :
    ((firstTreeCanonicalSourceWord L T p).map (fun x => ExteriorAlgebra.ι ℂ
      (firstBulkPhysicalSlotField (firstTreeCanonicalInputData L T p).2.2 field x))).prod =
    ((firstTreePlanarSourceWord p.1).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod := by
  have h := congrArg (fun l => (l.map (fun x =>
    ExteriorAlgebra.ι ℂ (field (firstTreePatchVertexEquiv.symm x)))).prod)
      (firstBulkCanonicalWord_positions L T p)
  simpa only [List.map_map,Function.comp_def,Equiv.symm_apply_apply,
    firstBulkPhysicalSlotField] using h

/-- The same endpoint check for the actual pure-source branch. -/
theorem firstBulkFreeWord_physical {d : ℕ}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (e : FirstSourceEdge)
    (field : HexVertex → GeneratorSpace d) :
    ((firstSourceCombinedWord L T (.inr e)).map (fun x => ExteriorAlgebra.ι ℂ
      (firstBulkPhysicalSlotField (firstSourceFreePatch e) field x))).prod =
    ExteriorAlgebra.ι ℂ (field (whiteVertex (honeycombNeighborCoord e.1 e.2))) *
      ExteriorAlgebra.ι ℂ (field (blackVertex e.1)) := by
  simp [firstSourceCombinedWord,firstSourceCombinedData,firstBulkPhysicalSlotField,firstSourceFreePatch,
    firstTreeOriginalSlotPosition,firstTreePatchVertexEquiv,selectedPatchFourierCoord,
    whiteVertex,blackVertex]

/-- Exact thin/fat recombination with source factors, for every physical
field and every selected patch. The full coefficient is the one in the
admissible family, not an independently specified matching polynomial. -/
theorem firstBulkCanonicalInsertion_recombine
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (A : (HexVertex × HexVertex) → ℂ)
    {d : ℕ} (field : HexVertex → GeneratorSpace d) (P : RGPlanarPattern) :
    (∑ label : Bool,
      (rgPlanarPatternSourceMultiplier P A * firstTreeCanonicalInputCoefficient Q w twist (P,label)) •
        ((firstTreeCanonicalSourceWord L T (P,label)).map (fun x => ExteriorAlgebra.ι ℂ
          (firstBulkPhysicalSlotField (firstTreeCanonicalInputData L T (P,label)).2.2 field x))).prod) =
      (rgPlanarPatternSourceMultiplier P A * (F.planarCoefficient β ξ P : ℂ) *
        ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w twist e) •
          ((firstTreePlanarSourceWord P).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod := by
  simp_rw [firstBulkCanonicalWord_physical]
  rw [Fintype.sum_bool,← add_smul,← mul_add]
  rw [show firstTreeCanonicalInputCoefficient Q w twist (P,true) +
      firstTreeCanonicalInputCoefficient Q w twist (P,false) =
      (F.planarCoefficient β ξ P : ℂ) *
        ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w twist e by
      rw [add_comm]; exact firstTreeCanonicalInputCoefficient_add Q w twist P]
  rw [mul_assoc]

end TiltedIsing.Impl.RG
