-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldMaskedAbsorbedWord

/-! # Principal readback on the original native history addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Evaluate an original native history in a principal covariance, with the
receivers in emitting order. The exterior permutation is applied after this
row, so that its length and the marked changes can use the same ordered
receiving occurrences as the native row. -/
@[expose] noncomputable def uvFieldPrincipalHistoryRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {A : Type*}
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (word : Fin d → A) : ℂ :=
  if e : d = physicalT3OuterEmittedDegree h.val then
    physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0 *
      ∏ j, receive (physicalT3OuterEmittingLabel h.val j) (word (Fin.cast e.symm j))
  else 0

private theorem uvField_receive_perm_sum {A : Type*} {d l : ℕ}
    (e : d = l) (b : ℂ) (v : Fin l → A → ℂ) (x : Fin d → A) :
    (∑ σ : Equiv.Perm (Fin d), (b * (σ.sign : ℂ)) *
      ∏ j, v (Fin.cast e (σ j)) (x j)) =
    ∑ σ : Equiv.Perm (Fin d), (σ.sign : ℂ) *
      (b * ∏ j, v j ((x ∘ σ) (Fin.cast e.symm j))) := by
  subst l
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d)))]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.inv_apply, Equiv.Perm.inv_def, Equiv.Perm.sign_symm, Fin.cast_eq_self,
    Function.comp_apply]
  rw [← Equiv.prod_comp σ.symm (fun j => v j (x (σ j)))]
  simp only [Equiv.apply_symm_apply]
  ring

/-- At every exterior degree, the principal section test is the signed sum
of the original native-address rows. The reindexing moves the permutation
from the emitting occurrences to the receiving word and keeps its sign,
even when receiving sites coincide. -/
theorem physicalT3_uvMaskedPrincipal_word_eq_historyRows
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (U : Finset (UVNativeFieldEndpoint T))
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m)
    (slot : Fin (2*m)) (k : ℕ) (word : Fin d → JetLeg × V) :
    let H := UVNativeFieldHistory T k
    let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let test := (uvFieldSectionCoefficientTest word).comp
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))).toLinearMap
    let receive (p : Fin (Fintype.card X[T]) × Fin 2) (u : JetLeg × V) :=
      L (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u)
    test (physicalT3OuterLogOrderAtInputs F β ξ hT cut y
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) U C L (k+1)) =
      ∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U),
        ∑ σ : Equiv.Perm (Fin d), (σ.sign : ℂ) *
          uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h (word ∘ σ) := by
  intro H hFintype test receive
  let : Fintype H := hFintype
  have hRead := physicalT3_uvMaskedAbsorbedLog_word_eq_historySum F β ξ hT cut y U ix C L slot k word
  refine hRead.trans ?_
  apply Finset.sum_congr rfl
  intro h _
  by_cases e : d = physicalT3OuterEmittedDegree h.val
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_left e]
    exact uvField_receive_perm_sum e _ (fun j => receive (physicalT3OuterEmittingLabel h.val j)) word
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_right e, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3
