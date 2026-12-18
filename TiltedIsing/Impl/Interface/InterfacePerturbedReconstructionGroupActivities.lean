-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionRegrouping
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent

/-! # Perturbed group activities at a fixed pattern -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- The total excess of the complete states in a geometric group, independent of
how many first-stage blocks were merged into it. -/
def interfacePerturbedGroupEnergy (G : Finset (Finset Atom)) : ℝ :=
  ∑ g ∈ G.biUnion id, interfaceProposedGroupEnergy g

/-- A group activity including the area and energy losses from deletion and
summation over attached marks. Geometry stays fixed as the temperature varies. -/
def interfacePerturbedGroupActivity (t κ : ℝ) (P : Finset Face)
    (G : Finset (Finset Atom)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (κ * P.card - t * interfacePerturbedGroupEnergy G))

/-- The unenhanced group envelope at fixed pattern (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The bound uses the interface positive-budget theorem. -/
theorem interfacePerturbedGroupActivity_le :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t ≥ t₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
        {hφ : IsMonotoneSurface φ.1},
      let AtomCarrier := @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
      let FaceCarrier := QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      ∀ (enlarge : Finset AtomCarrier → Finset FaceCarrier),
      (∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B) →
      ∀ κ (P : Finset FaceCarrier)
      (select : Finset (Finset AtomCarrier) → Prop), (P : Set FaceCarrier) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (∑' G : InterfacePerturbedGeometricGroupsAtPattern enlarge P select,
        interfacePerturbedGroupActivity t κ P G.1) ≤
        ENNReal.ofReal (Real.exp ((κ + interfacePositiveBudgetRate C t) * P.card)) := by
  obtain ⟨C, t₀, hC, hb⟩ := interfacePositiveBudget_prop
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ _ _ enlarge hcover κ P select hP
  let w := fun G : InterfacePerturbedGeometricGroupsAtPattern enlarge P select =>
    interfaceCompatibleComponentCollectionWeight t (G.1.biUnion id)
  have hw : (∑' G, w G) ≤
      ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * P.card)) :=
    (interfacePerturbedActualRegroupedHistorySum_le_of_enlargement enlarge hcover
      P select t).trans ((hb t ht n Θ₁ Θ₂ φ hφ).1 P hP)
  have hfactor (G : InterfacePerturbedGeometricGroupsAtPattern enlarge P select) :
      interfacePerturbedGroupActivity t κ P G.1 =
      ENNReal.ofReal (Real.exp (κ * P.card)) * w G := by
    unfold w interfaceCompatibleComponentCollectionWeight interfacePerturbedGroupActivity
      interfacePerturbedGroupEnergy
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, sub_eq_add_neg, neg_mul]
  simp_rw [hfactor, ENNReal.tsum_mul_left]
  refine (mul_le_mul_right hw _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_mul]

/-- The thin group envelope with half the shifted inverse temperature reserved
for the energy floor, as in §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The exact
budget dependency is the parent proposition. -/
theorem interfacePerturbedThinGroupActivity_le :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t ≥ 0, t₀ ≤ t / 2 →
      ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
        {hφ : IsMonotoneSurface φ.1},
      let AtomCarrier := @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
      let FaceCarrier := QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      ∀ (enlarge : Finset AtomCarrier → Finset FaceCarrier),
      (∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B) →
      ∀ (κ floor : ℝ) (P : Finset FaceCarrier) (thin : Finset (Finset AtomCarrier) → Prop),
      (P : Set FaceCarrier) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (∀ G : InterfacePerturbedGeometricGroupsAtPattern enlarge P thin,
        floor * P.card ≤ interfacePerturbedGroupEnergy G.1) →
      (∑' G : InterfacePerturbedGeometricGroupsAtPattern enlarge P thin,
        interfacePerturbedGroupActivity t κ P G.1) ≤
        ENNReal.ofReal (Real.exp ((κ - (t / 2) * floor +
          interfacePositiveBudgetRate C (t / 2)) * P.card)) := by
  obtain ⟨C, t₀, hC, hb⟩ := interfacePerturbedGroupActivity_le
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht ht₀ n Θ₁ Θ₂ φ hφ _ _ enlarge hcover κ floor P thin hP hfloor
  refine (ENNReal.tsum_le_tsum (g := fun G : InterfacePerturbedGeometricGroupsAtPattern enlarge P thin =>
    interfacePerturbedGroupActivity (t / 2) (κ - t / 2 * floor) P G.1) ?_).trans
      (hb (t / 2) ht₀ enlarge hcover (κ - t / 2 * floor) P thin hP)
  intro G
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (hfloor G) (show 0 ≤ t / 2 by linarith)
  nlinarith only [h]

end

end TiltedIsing.Impl.Interface
