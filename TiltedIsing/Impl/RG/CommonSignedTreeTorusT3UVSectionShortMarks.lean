-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalHistoryTelescope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortBounds
import Mathlib.Tactic

/-! # The marks of the field first changes

The first changes of a native field history against its principal row
(`uvFieldPrincipalHistoryFirstChanges`) are marked endpoint, selected line and residual column
terms of `outerBBFFirstChange`. The endpoints are the primitive amplitudes followed by the emitted
receivers. Native and principal rows share the primitive amplitudes, so the marks at primitive
endpoints vanish; only the marks at emitted receivers, selected lines and residual columns remain.
These bookkeeping identities and the factor bounds are the algebraic part of the short term of the
finite-section comparison (Plan B).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- A first changed factor vanishes when the physical and principal entries agree at the marked
index. -/
theorem outerFirstChangedFactor_eq_zero_of_eq {n : ℕ} (physical principal : Fin n → ℂ) (i : Fin n)
    (h : physical i = principal i) : outerFirstChangedFactor physical principal i = 0 := by
  unfold outerFirstChangedFactor
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [h]

/-- With a common initial segment of endpoints, the marks at the common segment vanish. -/
theorem outerFirstChangedFactor_append_castAdd {a b : ℕ} (e : Fin a → ℂ) (r r' : Fin b → ℂ)
    (i : Fin a) :
    outerFirstChangedFactor (Fin.append e r) (Fin.append e r') (Fin.castAdd b i) = 0 :=
  outerFirstChangedFactor_eq_zero_of_eq _ _ _ (by simp)

/-- The first change at a primitive endpoint vanishes when native and principal rows share the
primitive amplitudes. -/
theorem outerBBFFirstChange_inl_castAdd {V : Type*} [Fintype V] [LinearOrder V] {q a b : ℕ}
    (S : Finset (ForestPair V)) (bs ws : Fin q → V) (h : ContractionHistory q S.toList.length)
    (sign : ℂ) (e : Fin a → ℂ) (r r' : Fin b → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ) (i : Fin a) :
    outerBBFFirstChange S bs ws h sign (Fin.append e r) (Fin.append e r') C C₀
      (.inl (Fin.castAdd b i)) = 0 := by
  simp only [outerBBFFirstChange, outerFirstChangedFactor_append_castAdd, mul_zero, zero_mul]

/-- The sum of the first changes of rows with a common initial segment of endpoints: the marks at
the emitted receivers, at the selected lines and at the residual columns. -/
theorem outerBBFFirstChange_sum_append {V : Type*} [Fintype V] [LinearOrder V] {q a b : ℕ}
    (S : Finset (ForestPair V)) (bs ws : Fin q → V) (h : ContractionHistory q S.toList.length)
    (sign : ℂ) (e : Fin a → ℂ) (r r' : Fin b → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ) :
    ∑ i, outerBBFFirstChange S bs ws h sign (Fin.append e r) (Fin.append e r') C C₀ i =
      (∑ s : Fin b, outerBBFFirstChange S bs ws h sign (Fin.append e r) (Fin.append e r') C C₀
        (.inl (Fin.natAdd a s))) +
      (∑ l : Fin S.toList.length, outerBBFFirstChange S bs ws h sign (Fin.append e r)
        (Fin.append e r') C C₀ (.inr (.inl l))) +
      ∑ c : Fin (q - S.toList.length), outerBBFFirstChange S bs ws h sign (Fin.append e r)
        (Fin.append e r') C C₀ (.inr (.inr c)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_add]
  simp only [outerBBFFirstChange_inl_castAdd, Finset.sum_const_zero, zero_add, add_assoc]

/-- The norm of the first change at an endpoint is the difference at that endpoint times the
product of the remaining mixed endpoints and the intact torus line product and residual. -/
theorem outerBBFFirstChange_inl_norm_le {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (S : Finset (ForestPair V)) (bs ws : Fin q → V) (h : ContractionHistory q S.toList.length)
    (sign : ℂ) (endpoint principalEndpoint : Fin ne → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ)
    (i : Fin ne) {δ : ℝ} (hδ : ‖endpoint i - principalEndpoint i‖ ≤ δ) :
    ‖outerBBFFirstChange S bs ws h sign endpoint principalEndpoint C C₀ (.inl i)‖ ≤
      ‖sign‖ * (δ * ∏ j ∈ Finset.univ.erase i,
        ‖if j < i then principalEndpoint j else endpoint j‖) *
      ‖contractionCovarianceProduct C h‖ * ‖outerResidualIntegral S bs ws h C‖ := by
  simp only [outerBBFFirstChange, norm_mul]
  gcongr
  exact vacuumShortSelectedLine_norm_le_of_imageMass i endpoint principalEndpoint hδ

/-- The norm of the first change at a selected line is the difference at that line times the
remaining mixed lines, the principal endpoint product and the intact torus residual. -/
theorem outerBBFFirstChange_inr_inl_norm_le {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (S : Finset (ForestPair V)) (bs ws : Fin q → V) (h : ContractionHistory q S.toList.length)
    (sign : ℂ) (endpoint principalEndpoint : Fin ne → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ)
    (l : Fin S.toList.length) {δ : ℝ}
    (hδ : ‖C (jetKernelOneStepHistoryBlackEmbedding h l) (jetKernelOneStepHistoryWhiteEmbedding h l) -
      C₀ (jetKernelOneStepHistoryBlackEmbedding h l) (jetKernelOneStepHistoryWhiteEmbedding h l)‖
      ≤ δ) :
    ‖outerBBFFirstChange S bs ws h sign endpoint principalEndpoint C C₀ (.inr (.inl l))‖ ≤
      ‖sign * ∏ v, principalEndpoint v‖ *
        (δ * ∏ j ∈ Finset.univ.erase l,
          ‖if j < l then C₀ (jetKernelOneStepHistoryBlackEmbedding h j)
              (jetKernelOneStepHistoryWhiteEmbedding h j)
            else C (jetKernelOneStepHistoryBlackEmbedding h j)
              (jetKernelOneStepHistoryWhiteEmbedding h j)‖) *
        ‖outerResidualIntegral S bs ws h C‖ := by
  simp only [outerBBFFirstChange, norm_mul]
  gcongr
  exact vacuumShortSelectedLine_norm_le_of_imageMass l
    (fun j => C (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j))
    (fun j => C₀ (jetKernelOneStepHistoryBlackEmbedding h j)
      (jetKernelOneStepHistoryWhiteEmbedding h j)) hδ

/-- The first changes of a native field history against its principal row, at the emitting degree,
are the marks at the emitted receivers, at the selected lines and at the residual columns: the
primitive amplitudes are common to both rows. -/
theorem uvFieldPrincipalHistoryFirstChanges_eq_marks
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C Cₚ : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T))))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)))) ℂ)
    {A : Type*} (receive receiveₚ : (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice
      (RGTorusShape.basis T))) × Fin 2) → A → ℂ)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (word : Fin d → A)
    (e : d = physicalT3OuterEmittedDegree h.val) :
    let words := physicalTorusOuterWords h.val.1
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role h.val.2.1.property)
    let bs := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let ws := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let endpoint (i : Fin (k+1)) :=
      physicalTorusOuterAmplitude F β ξ hT cut y
        (torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0) (h.val.1 i)
    let hist := h.val.2.2.2.1.val
    let sign := ((k+1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    let outgoing (R : (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T))) ×
        Fin 2) → A → ℂ) (j : Fin (physicalT3OuterEmittedDegree h.val)) :=
      R (physicalT3OuterEmittingLabel h.val j) (word (Fin.cast e.symm j))
    uvFieldPrincipalHistoryFirstChanges F β ξ hT cut y C Cₚ receive receiveₚ h word =
      (∑ s : Fin (physicalT3OuterEmittedDegree h.val),
        outerBBFFirstChange h.val.2.2.1.val f.blackVertex f.whiteVertex hist sign
          (Fin.append endpoint (outgoing receive)) (Fin.append endpoint (outgoing receiveₚ))
          (C.submatrix bs ws) (Cₚ.submatrix bs ws) (.inl (Fin.natAdd (k+1) s))) +
      (∑ l, outerBBFFirstChange h.val.2.2.1.val f.blackVertex f.whiteVertex hist sign
          (Fin.append endpoint (outgoing receive)) (Fin.append endpoint (outgoing receiveₚ))
          (C.submatrix bs ws) (Cₚ.submatrix bs ws) (.inr (.inl l))) +
      ∑ c, outerBBFFirstChange h.val.2.2.1.val f.blackVertex f.whiteVertex hist sign
          (Fin.append endpoint (outgoing receive)) (Fin.append endpoint (outgoing receiveₚ))
          (C.submatrix bs ws) (Cₚ.submatrix bs ws) (.inr (.inr c)) := by
  intro words label role f bs ws endpoint hist sign outgoing
  simp only [uvFieldPrincipalHistoryFirstChanges, dite_eq_left e]
  exact outerBBFFirstChange_sum_append _ _ _ _ _ _ _ _ _ _

end TiltedIsing.Impl.RG.Packet3
