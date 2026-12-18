-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalFreeGaussian
public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalAction
import Mathlib.Tactic

/-! # Physical evaluation of the complete common occurrence insertion

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. This identifies the common Gaussian carrier's actual
insertion with the unsplit physical action. It retains all signs and
allows coincident endpoints from different complete vertices.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

variable {I : Type*} [Fintype I] [LinearOrder I] {n t : I → ℕ}

/-- The actual common occurrence-to-physical-field map. The two inverse
kernel indices have dual physical colours; their locations are the
unreflected original endpoints, not new independently chosen points. -/
noncomputable def firstBulkOccurrencePhysicalMap {d : ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (field : HexVertex → GeneratorSpace d) :
    GeneratorSpace (Fintype.card (Σ i, Fin (n i))) →ₗ[ℂ] GeneratorSpace d :=
  (Pi.basisFun ℂ (Fin (2*Fintype.card (Σ i, Fin (n i))))).constr ℂ (fun j =>
    if h : j.val < Fintype.card (Σ i, Fin (n i)) then
      field (whiteVertex ((S (firstTreePatchEnum n ⟨j.val,h⟩).1).white
        (firstTreePatchEnum n ⟨j.val,h⟩).2))
    else field (blackVertex ((S (firstTreePatchEnum n ⟨j.val-Fintype.card (Σ i, Fin (n i)),by omega⟩).1).black
      (firstTreePatchEnum n ⟨j.val-Fintype.card (Σ i, Fin (n i)),by omega⟩).2)))

theorem firstBulkOccurrencePhysicalMap_black {d : ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (field : HexVertex → GeneratorSpace d)
    (j : Fin (Fintype.card (Σ i, Fin (n i)))) :
    firstBulkOccurrencePhysicalMap S field (blackVector j) =
      field (whiteVertex ((S (firstTreePatchEnum n j).1).white (firstTreePatchEnum n j).2)) := by
  have he : blackVector j = (Pi.basisFun ℂ (Fin (2*Fintype.card (Σ i, Fin (n i)))))
      (j.castLE (by omega)) := by rw [Pi.basisFun_apply]; rfl
  rw [he,firstBulkOccurrencePhysicalMap,Module.Basis.constr_basis]
  change (if h : j.val < Fintype.card (Σ i, Fin (n i)) then _ else _) = _
  rw [dif_pos j.isLt]
  rfl

theorem firstBulkOccurrencePhysicalMap_white {d : ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (field : HexVertex → GeneratorSpace d)
    (j : Fin (Fintype.card (Σ i, Fin (n i)))) :
    firstBulkOccurrencePhysicalMap S field (whiteVector j) =
      field (blackVertex ((S (firstTreePatchEnum n j).1).black (firstTreePatchEnum n j).2)) := by
  have he : whiteVector j = (Pi.basisFun ℂ (Fin (2*Fintype.card (Σ i, Fin (n i)))))
      ⟨Fintype.card (Σ i, Fin (n i))+j.val,by omega⟩ := by rw [Pi.basisFun_apply]; rfl
  rw [he,firstBulkOccurrencePhysicalMap,Module.Basis.constr_basis]
  change (if h : Fintype.card (Σ i, Fin (n i))+j.val < Fintype.card (Σ i, Fin (n i)) then _ else _) = _
  rw [dif_neg (show ¬Fintype.card (Σ i, Fin (n i))+j.val < Fintype.card (Σ i, Fin (n i)) by omega)]
  have hi : (⟨Fintype.card (Σ i, Fin (n i))+j.val-Fintype.card (Σ i, Fin (n i)),by omega⟩ :
      Fin (Fintype.card (Σ i, Fin (n i)))) = j := by
    apply Fin.ext
    change Fintype.card (Σ i, Fin (n i))+j.val-Fintype.card (Σ i, Fin (n i)) = j.val
    omega
  rw [hi]

/-- Evaluation commutes with the actual original-slot embedding. -/
theorem firstBulkOccurrencePhysicalMap_slot {d : ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (field : HexVertex → GeneratorSpace d)
    (i : I) (x : Fin (n i) × Bool) :
    firstBulkOccurrencePhysicalMap S field
      (if x.2 then blackVector ((firstTreePatchEnum n).symm ⟨i,x.1⟩)
        else whiteVector ((firstTreePatchEnum n).symm ⟨i,x.1⟩)) =
    firstBulkPhysicalSlotField (S i) field x := by
  rcases x with ⟨j,b⟩
  cases b <;> simp [firstBulkOccurrencePhysicalMap_black,firstBulkOccurrencePhysicalMap_white,
    firstBulkPhysicalSlotField,firstTreeOriginalSlotPosition,firstTreePatchVertexEquiv,
    selectedPatchFourierCoord,whiteVertex,blackVertex]
  all_goals rw [Equiv.apply_symm_apply]

/-- The entire occurrence insertion evaluates to the physical family
insertion. Repeated supports and arbitrary complex coefficients are
retained. -/
theorem firstBulkOriginalInsertion_physical {d : ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i))
    (word : ∀ i, List (Fin (n i) × Bool)) (coefficient : I → ℂ)
    (field : HexVertex → GeneratorSpace d) :
    ExteriorAlgebra.map (firstBulkOccurrencePhysicalMap S field)
      (firstBulkOriginalInsertion S word coefficient) =
    ∑ i, coefficient i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ
      (firstBulkPhysicalSlotField (S i) field x))).prod := by
  simp only [firstBulkOriginalInsertion,map_sum,map_smul,map_list_prod,List.map_map,
    Function.comp_def,ExteriorAlgebra.map_apply_ι,firstBulkOccurrencePhysicalMap_slot]

set_option backward.isDefEq.respectTransparency false in
/-- Applying the physical field map to the actual whole finite
thin/fat/free family recovers the independently defined original action.
This supplies the insertion linkage needed before matching recovery. -/
theorem firstBulkFiniteOriginalInsertion_physical
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (A : (HexVertex × HexVertex) → ℂ)
    (P : Finset RGPlanarPattern) (J : Finset FirstSourceEdge) (Afree : FirstSourceEdge → ℂ)
    {d : ℕ} (field : HexVertex → GeneratorSpace d) :
    letI : LinearOrder (FirstBulkFinitePhysicalInput P J) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    let input := firstBulkFinitePhysicalInputMap P J
    let S := fun i => (firstSourceCombinedData L T (input i)).2.2
    ExteriorAlgebra.map (firstBulkOccurrencePhysicalMap S field)
      (firstBulkOriginalInsertion S (fun i => firstSourceCombinedWord L T (input i))
        (firstSourceCombinedCoefficient Q w twist A J Afree ∘ input)) =
      firstBulkOriginalPhysicalAction F β ξ w twist A P J Afree field := by
  letI : LinearOrder (FirstBulkFinitePhysicalInput P J) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  dsimp only
  rw [firstBulkOriginalInsertion_physical]
  exact firstBulkCanonicalPhysicalAction_eq_original Q L T w twist A P J Afree field

end TiltedIsing.Impl.RG
