-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedValences
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryAbsoluteAnchors
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import Mathlib.Tactic

/-! # Move the common physical anchor through the full signed charge sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private noncomputable def anchoredSelection {s d : ℕ}
    (A : PlaneWickDatum (s + 1) d) (C : Leg → Leg → ℂ)
    (L : Fin (2 * (d + 1)) → PlaneField →ₗ[ℂ] ℂ) :
    MultilinearMap ℂ (fun _ : PlaneSlot A.degree => PlaneField) ℂ := by
  classical
  let S := planeInternalSlots A
  have hS : S.Nodup := (planeSlots_nodup A.degree).filter _
  let G (F : PlaneSlot A.degree → PlaneField) :=
    planeGroupedConnectedPfaffian C Sigma.fst S F
  let T (F : PlaneSlot A.degree → PlaneField) := ∏ i, L i (F (A.external i))
  let v (F : PlaneSlot A.degree → PlaneField) :=
    if S.isEmpty then 0 else planeExternalSign A * G F * T F
  have hG (F : PlaneSlot A.degree → PlaneField) (i : Fin (2 * (d + 1))) (x : PlaneField) :
      G (Function.update F (A.external i) x) = G F := by
    apply planeGroupedConnectedPfaffian_congr
    intro b hb
    exact Function.update_of_ne (fun h => (planeInternalSlots_mem A b).mp hb ⟨i, h.symm⟩) _ _
  have hT (F : PlaneSlot A.degree → PlaneField) {i : PlaneSlot A.degree}
      (hi : i ∉ Set.range A.external) (x : PlaneField) :
      T (Function.update F i x) = T F :=
    Finset.prod_congr rfl fun l _ => by rw [Function.update_of_ne (fun h => hi ⟨l, h⟩)]
  have hT_ret (F : PlaneSlot A.degree → PlaneField) (i : Fin (2 * (d + 1))) (x : PlaneField) :
      T (Function.update F (A.external i) x) = L i x *
        ∏ k ∈ Finset.univ.erase i, L k (F (A.external k)) := by
    dsimp only [T]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (fun h => (Finset.mem_erase.mp hk).1 (A.external.injective h))]
  let eqSlots : DecidableEq (PlaneSlot A.degree) := inferInstance
  refine ⟨v, ?_, ?_⟩
  · intro dec F i x y
    have he : dec = eqSlots := Subsingleton.elim _ _
    subst dec
    simp only [v]
    split_ifs
    · simp
    · by_cases hi : i ∈ Set.range A.external
      · obtain ⟨k, rfl⟩ := hi
        simp only [hG, hT_ret, map_add]
        ring
      · have h := planeGroupedConnectedPfaffian_difference C Sigma.fst
          ((planeInternalSlots_mem A i).mpr hi) hS
          (F := Function.update F i x) (G := Function.update F i (x + y))
          (H := Function.update F i y)
          (by simp only [Function.update_self, add_sub_cancel_right])
          (fun b hb => by simp only [Function.update_of_ne hb, and_self])
        change G (Function.update F i x) =
          G (Function.update F i (x + y)) - G (Function.update F i y) at h
        rw [eq_add_of_sub_eq h.symm]
        simp only [hT F hi]
        ring
  · intro dec F i a x
    have he : dec = eqSlots := Subsingleton.elim _ _
    subst dec
    simp only [v]
    split_ifs
    · simp
    · by_cases hi : i ∈ Set.range A.external
      · obtain ⟨k, rfl⟩ := hi
        simp only [hG, hT_ret, map_smul, smul_eq_mul]
        ring
      · have h := groupedPfaffian_update_smul C Sigma.fst hS
          ((planeInternalSlots_mem A i).mpr hi) F x a
        change G (Function.update F i (a • x)) = a • G (Function.update F i x) at h
        simp only [h, hT F hi, smul_eq_mul]
        ring

private theorem anchoredSelection_apply {s d : ℕ} (A : PlaneWickDatum (s + 1) d)
    (C : Leg → Leg → ℂ) (L : Fin (2 * (d + 1)) → PlaneField →ₗ[ℂ] ℂ)
    (F : PlaneSlot A.degree → PlaneField) :
    anchoredSelection A C L F =
      if (planeInternalSlots A).isEmpty then 0 else
        planeExternalSign A *
          planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots A) F *
          ∏ i, L i (F (A.external i)) := rfl

private theorem anchoredSelection_chargeSum {s j d : ℕ}
    (A : PlaneWickDatum (s + 1) d) (z : ℂ) (hz : ‖z‖ < 1)
    (L : Fin (2 * (d + 1)) → PlaneField →ₗ[ℂ] ℂ) (F : PlaneSlot A.degree → PlaneField) :
    anchoredSelection A (chartNativeFourierLine j z) L F =
      ∑ α : PlaneSlot A.degree → Fin 4, preparedParentChargeFastWeight A j z α F *
        ∏ i, L i (preparedParentChargeComponent (α (A.external i)) (F (A.external i))) := by
  classical
  have h := (anchoredSelection A (chartNativeFourierLine j z) L).map_sum
    (fun (b : PlaneSlot A.degree) α => preparedParentChargeComponent α (F b))
  simp only [preparedParentChargeComponent_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro α _
  rw [anchoredSelection_apply, preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz]
  split <;> simp_all

private theorem printedFieldTranslate_zero_apply (F : PlaneField) :
    printedFieldTranslate 0 F = F := by
  have h : printedFieldTranslate 0 = LinearMap.id := by
    apply Finsupp.basisSingleOne.ext
    intro v
    change printedFieldTranslate 0 (planeFieldAt v) = planeFieldAt v
    rw [printedFieldTranslate_at]
    simp [fermiPhase, positionCharacter]
  exact DFunLike.congr_fun h F

private theorem restoredCellFieldTest_repin (D : InfraredShellData) {j n : ℕ}
    (hj : 1 ≤ j) (q : Probe j n) (t : Position) (i : Fin n) (F : PlaneField) :
    preparedParentRestoredCellFieldTest D q t i F =
      preparedParentRestoredCellFieldTest D q 0 i (printedFieldTranslate t F) := by
  rw [← preparedParent_restoredCellFieldTest_eq D hj q t,
    ← preparedParent_restoredCellFieldTest_eq D hj q 0]
  simp only [printedFieldTranslate_zero_apply]

/-- The common physical anchor may be moved into all original Majorana
fields of a signed selection. The complete charge resolution is summed
before moving the anchor, so no artificial fixed-charge condition is used. -/
theorem printedPreparedBranch_chargeSelection_repin {s j l d : ℕ}
    (D : InfraredShellData) (hl : 1 ≤ l) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (s + 1) d) (F : PlaneSlot A.degree → PlaneField)
    (q : Probe l (2 * (d + 1))) (t : Position) :
    let value (u : Position) (G : PlaneSlot A.degree → PlaneField) :=
      ∑ α : PlaneSlot A.degree → Fin 4, preparedParentChargeFastWeight A j z α G *
        ∏ i, preparedParentRestoredCellFieldTest D q u i
          (preparedParentChargeComponent (α (A.external i)) (G (A.external i)))
    value t F = value 0 (fun b => printedFieldTranslate t (F b)) := by
  classical
  intro value
  let C := chartNativeFourierLine j z
  let L (u : Position) := preparedParentRestoredCellFieldTest D q u
  let T := printedFieldTranslate t
  have hvalue (u : Position) (G : PlaneSlot A.degree → PlaneField) :
      value u G = anchoredSelection A C (L u) G := by
    exact (anchoredSelection_chargeSum (j := j) A z hz (L u) G).symm
  rw [hvalue, hvalue, anchoredSelection_apply, anchoredSelection_apply]
  have hG : planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots A) (fun b => T (F b)) =
      planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots A) F := by
    simp only [planeGroupedConnectedPfaffian, C, T, freshBinary_covariance_translate j z hz t]
  rw [hG]
  simp only [L, restoredCellFieldTest_repin D hl q t]

private theorem printedFieldTranslate_add_apply (x t : Position) (F : PlaneField) :
    printedFieldTranslate t (printedFieldTranslate x F) = printedFieldTranslate (x + t) F := by
  have h : (printedFieldTranslate t).comp (printedFieldTranslate x) = printedFieldTranslate (x + t) := by
    apply Finsupp.basisSingleOne.ext
    intro u
    change printedFieldTranslate t (printedFieldTranslate x (planeFieldAt u)) =
      printedFieldTranslate (x + t) (planeFieldAt u)
    rw [printedFieldTranslate_at, map_smul, printedFieldTranslate_at, smul_smul,
      printedFieldTranslate_at, fermiPhase_add, add_assoc]
  exact DFunLike.congr_fun h F

/-- The physical point row at absolute starts equals the same signed
selection sum formed at relative starts and evaluated at the common
anchor. This moves the anchor at the fixed original point addresses. -/
theorem printedPreparedPointForestRowOn_eq_relativeAnchor {r j d l : ℕ}
    (D : InfraredShellData) (z : ℂ) (hz : ‖z‖ < 1) (degree : Fin (r + 2) → ℕ)
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (hl : 1 ≤ l) (q : Probe l (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) (t : Position) :
    let F (b : PlaneSlot degree) :=
      printedFieldTranslate (x b.1) (planeFieldAt (offset b, majorana b))
    printedPreparedPointForestRowOn (j := j) D z degree majorana offset q c (fun i => x i + t) =
      c * ∑ α : PlaneSlot degree → Fin 4,
        ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
          preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α F *
            ∏ i, preparedParentRestoredCellFieldTest D q t i
              (preparedParentChargeComponent (α (e i)) (F (e i))) := by
  classical
  intro F
  let E := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let I := PlaneSlot degree → Fin 4
  let A (e : E) : PlaneWickDatum (r + 2) d := ⟨degree, e, fun _ => (0, 0)⟩
  let row (u : Position) (G : PlaneSlot degree → PlaneField) (α : I) (e : E) :=
    preparedParentChargeFastWeight (A e) j z α G *
      ∏ i, preparedParentRestoredCellFieldTest D q u i
        (preparedParentChargeComponent (α (e i)) (G (e i)))
  let T := printedFieldTranslate t
  have he (b : PlaneSlot degree) : printedFieldTranslate (x b.1 + t)
      (planeFieldAt (offset b, majorana b)) = T (F b) :=
    (printedFieldTranslate_add_apply _ _ _).symm
  change c * (∑ α : I, ∑ e : E, row 0
    (fun b => printedFieldTranslate (x b.1 + t) (planeFieldAt (offset b, majorana b))) α e) =
      c * (∑ α : I, ∑ e : E, row t F α e)
  apply congrArg (c * ·)
  simp_rw [he]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)),
    Finset.sum_comm (s := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro e _
  exact (printedPreparedBranch_chargeSelection_repin (j := j) D hl z hz (A e) F q t).symm

/-- The physical point row at absolute starts equals the same signed
selection sum formed at relative starts and evaluated at the common
anchor. This moves the anchor at the fixed original point addresses. -/
theorem printedPreparedPointForestRow_eq_relativeAnchor {r j d : ℕ}
    (D : InfraredShellData) (z : ℂ) (hz : ‖z‖ < 1) (degree : Fin (r + 2) → ℕ)
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) (t : Position) :
    let F (b : PlaneSlot degree) :=
      printedFieldTranslate (x b.1) (planeFieldAt (offset b, majorana b))
    printedPreparedPointForestRow D z degree majorana offset q c (fun i => x i + t) =
      c * ∑ α : PlaneSlot degree → Fin 4,
        ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
          preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α F *
            ∏ i, preparedParentRestoredCellFieldTest D q t i
              (preparedParentChargeComponent (α (e i)) (F (e i))) :=
  printedPreparedPointForestRowOn_eq_relativeAnchor (j := j) D z hz degree majorana offset
    (Nat.succ_pos j) q c x t

end TiltedIsing.Impl.Reference.GMT17Printed
