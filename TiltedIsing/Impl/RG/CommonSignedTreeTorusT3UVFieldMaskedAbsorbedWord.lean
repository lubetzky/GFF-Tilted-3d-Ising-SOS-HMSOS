-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldMaskedAbsorbedLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionReceivingFactors

/-! # Ordered tests of the principal logarithm on a native mask -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvField_sectionTest_of_wedge {V : Finset Pt} {m d l : ℕ}
    (ix : Fin m ≃ JetLeg × V) (word : Fin d → JetLeg × V)
    (v : Fin l → GeneratorSpace m) (b : ℂ) :
    let test := (uvFieldSectionCoefficientTest word).comp
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))).toLinearMap
    test (b • ExteriorAlgebra.ιMulti ℂ l v) =
      if e : d = l then ∑ σ : Equiv.Perm (Fin d), (b * (σ.sign : ℂ)) *
        ∏ j, v (Fin.cast e (σ j)) (uvResidualSectionSlot ix (word j)) else 0 := by
  intro test
  by_cases he : d = l
  · subst l
    rw [dite_eq_left rfl]
    simp only [Fin.cast_eq_self]
    exact uvFieldSection_word_eq_signed_receivingFactors ix word v b
  · rw [dite_eq_right he]
    simp only [test, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul,
      ExteriorAlgebra.map_apply_ιMulti, uvFieldSectionCoefficientTest_otherDegree word (Ne.symm he),
      smul_zero]

/-- Test the masked absorbed logarithm on an ordered derivative-labelled
section word. Only histories of the tested exterior degree contribute.
The exterior sign acts on the receiving factors while the BBF multiplier
keeps the original selected lines, determinant and connected factorial. -/
theorem physicalT3_uvMaskedAbsorbedLog_word_eq_historySum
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
    let b (h : H) := physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let receive (h : H) (j : Fin (physicalT3OuterEmittedDegree h.val)) (u : JetLeg × V) :=
      L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val j))
        (uvResidualSectionSlot ix u)
    test (physicalT3OuterLogOrderAtInputs F β ξ hT cut y
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) U C L (k+1)) =
      ∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U),
        if e : d = physicalT3OuterEmittedDegree h.val then
          ∑ σ : Equiv.Perm (Fin d), (b h * (σ.sign : ℂ)) *
            ∏ j, receive h (Fin.cast e (σ j)) (word j)
        else 0 := by
  intro H hFintype test b receive
  let : Fintype H := hFintype
  let mask := Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U)
  let v (h : H) (j : Fin (physicalT3OuterEmittedDegree h.val)) :=
    L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val j))
  let term (h : H) := b h • ExteriorAlgebra.ιMulti ℂ (physicalT3OuterEmittedDegree h.val) (v h)
  have hLog :
      physicalT3OuterLogOrderAtInputs F β ξ hT cut y
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) U C L (k+1) =
      ∑ h ∈ mask, term h :=
    physicalT3_uvMaskedAbsorbedLog_eq_historyWords F β ξ hT cut y U C L slot k
  refine (congrArg test hLog).trans ((map_sum test term mask).trans ?_)
  apply Finset.sum_congr rfl
  intro h _
  exact uvField_sectionTest_of_wedge ix word (v h) (b h)

end TiltedIsing.Impl.RG.Packet3
