-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreeWindow
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageOrder

/-! # The absorbed logarithm on the original native endpoint mask -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvField_zeroSourceReadout {m : ℕ}
    (Z : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) → Algebra m)
    (I : Finset (Fin (2*m))) :
    physicalT3PreparedInteractionReadout Z Fin.elim0 I = (monomialBasis m).coord I (Z 0) := by
  simp [physicalT3PreparedInteractionReadout, coefficientRgSourceTaylorReadout,
    iteratedFDeriv_zero_apply]

private theorem uvField_maskedLog_eq_assignedWords
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (U : Finset (UVNativeFieldEndpoint T))
    {m : ℕ} (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m)
    (k : ℕ) :
    let J := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let A := {h : PhysicalTorusOuterHistory J (k+1) m // ∀ v, h.1 v ∈ U}
    let : Fintype A := by unfold A PhysicalTorusOuterHistory; infer_instance
    physicalT3OuterLogOrderAtInputs F β ξ hT cut y
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) U C L (k+1) =
      ∑ h : A, physicalT3OuterAllocatedAmplitude F β ξ hT cut y C
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) L h.val Fin.elim0 •
          physicalT3OuterEmittedWord h.val := by
  intro J A
  let : Fintype A := by unfold A PhysicalTorusOuterHistory; infer_instance
  let w : Fin 0 → (∅ : Finset CoefficientRgEdge) := Fin.elim0
  apply (monomialBasis m).ext_elem
  intro I
  change (monomialBasis m).coord I _ = (monomialBasis m).coord I _
  have h := physicalT3OuterLogOrderAtInputs_eq_emittedWordSum F β ξ hT cut y w U C L k I
  rw [uvField_zeroSourceReadout] at h
  refine h.trans (congrArg ((monomialBasis m).coord I) ?_)
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin (k+1))]
  · intro x _ hx
    exact (hx (Subsingleton.elim _ _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem uvField_sum_masked_sigma
    {A J B : Type*} {I : J → Type*}
    [Fintype A] [Fintype J] [∀ j, Fintype (I j)] [AddCommMonoid B]
    (e : A ≃ Σ j, I j) (p : A → Prop) (q : J → Prop)
    [DecidablePred p] [DecidablePred q]
    (hp : ∀ j u, p (e.symm ⟨j,u⟩) ↔ q j) (f : A → B) :
    (∑ h : {h // p h}, f h.val) =
      ∑ j ∈ Finset.univ.filter q, ∑ u : I j, f (e.symm ⟨j,u⟩) := by
  let g (h : A) := if p h then f h else 0
  calc
    (∑ h : {h // p h}, f h.val) = ∑ h, g h := by
      simp only [g, ← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ a : (Σ j, I j), g (e.symm a) := (e.symm.sum_comp g).symm
    _ = _ := by
      rw [Fintype.sum_sigma, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      simp only [g, hp]
      split_ifs <;> simp only [Finset.sum_const_zero]

private theorem uvField_masked_sum_assignment
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k m : ℕ}
    {B : Type*} [AddCommMonoid B] (U : Finset (TorusFirstTreesInput T J))
    (f : PhysicalTorusOuterHistory J k m → B) :
    (∑ h : {h : PhysicalTorusOuterHistory J k m // ∀ v, h.1 v ∈ U}, f h.val) =
      ∑ h ∈ Finset.univ.filter
        (fun h : {h : PhysicalTorusOuterHistory J k 1 // h.2.2.2.2 = fun _ => 0} =>
          ∀ v, h.val.1 v ∈ U),
        ∑ u : Fin (physicalT3OuterEmittedDegree h.val) → Fin (2*m),
          f (h.val.withModeAssignment u) := by
  exact uvField_sum_masked_sigma (uvFieldModeEquiv (J := J) k m)
    (fun h => ∀ v, h.1 v ∈ U) (fun h => ∀ v, h.val.1 v ∈ U)
    (fun _ _ => Iff.rfl) f

/-- On any set of primitive inputs, the absorbed positive-order logarithm
uses precisely the histories with every original owner in the mask.
Grouping the auxiliary mode assignments leaves one ordered exterior
word per history. The covariance and emitting linear map may both be
the principal ones pulled back from a single planar section. -/
theorem physicalT3_uvMaskedAbsorbedLog_eq_historyWords
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (U : Finset (UVNativeFieldEndpoint T))
    {m : ℕ} (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m)
    (slot : Fin (2*m)) (k : ℕ) :
    let H := UVNativeFieldHistory T k
    let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    physicalT3OuterLogOrderAtInputs F β ξ hT cut y
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) U C L (k+1) =
      ∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U),
        physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0 •
          ExteriorAlgebra.ιMulti ℂ (physicalT3OuterEmittedDegree h.val)
            (fun i => L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val i))) := by
  intro H
  let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  let w : Fin 0 → (∅ : Finset CoefficientRgEdge) := Fin.elim0
  let J := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let A := {h : PhysicalTorusOuterHistory J (k+1) m // ∀ v, h.1 v ∈ U}
  let : Fintype A := by unfold A PhysicalTorusOuterHistory; infer_instance
  let term (h : PhysicalTorusOuterHistory J (k+1) m) :=
    physicalT3OuterAllocatedAmplitude F β ξ hT cut y C w L h Fin.elim0 •
      physicalT3OuterEmittedWord h
  have hlog : physicalT3OuterLogOrderAtInputs F β ξ hT cut y 0 U C L (k+1) =
      ∑ h : A, term h.val := uvField_maskedLog_eq_assignedWords F β ξ hT cut y U C L k
  refine hlog.trans ((uvField_masked_sum_assignment U term).trans ?_)
  apply Finset.sum_congr rfl
  intro h _
  exact physicalT3_outerAllocated_sum_fourier_eq_word F β ξ hT cut y C w L
    (h.val.withModeAssignment (fun _ => slot)) Fin.elim0

end TiltedIsing.Impl.RG.Packet3
