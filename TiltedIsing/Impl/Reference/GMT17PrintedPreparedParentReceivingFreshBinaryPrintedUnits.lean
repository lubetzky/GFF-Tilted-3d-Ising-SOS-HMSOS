-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentResponse
import TiltedIsing.Impl.Reference.GMT17NativeChartReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryAlternation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFoldedSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeOccurrences
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeWords
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSelection
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! # Charge normalization of the printed binary onsite parent -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem freshChildResponse_charge_det
    (C : Leg → Leg → ℂ) (hC : ∀ x y, C x y = - C y x)
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (i : Fin 2) (x : Position) (F : PlaneSlot (fun _ : Fin 2 => 1) → PlaneField) :
    let L := secondParentChildResponse C c k i F
    L (fun j => preparedParentPhysicalCharge j x) =
      4 * L (fun j => planeFieldAt (x, j)) := by
  classical
  intro L
  let V := Fin 4 → ℂ
  let b := Pi.basisFun ℂ (Fin 4)
  let χ (u : Fin 4) : V := chartMajoranaEntry u
  let ℓ : V →ₗ[ℂ] PlaneField := b.constr ℂ (fun j => planeFieldAt (x, j))
  have hℓ (j : Fin 4) : ℓ (b j) = planeFieldAt (x, j) := b.constr_basis ℂ _ j
  have hχ (j : Fin 4) : ℓ (χ j) = preparedParentPhysicalCharge j x := by
    calc
      _ = ℓ (∑ l, (χ j) l • b l) := by
        congr 1
        have hb : (∑ l, (χ j) l • b l) = χ j := by
          simpa only [b, Pi.basisFun_repr] using b.sum_repr (χ j)
        exact hb.symm
      _ = _ := by simp only [map_sum, map_smul, hℓ, preparedParentPhysicalCharge, χ]
  let N : V [⋀^Fin 4]→ₗ[ℂ] ℂ :=
    (preparedParentAlternatingResponse C hC c k i F).compLinearMap ℓ
  have hdet : b.det χ = 4 := by
    rw [b.det_apply]
    have hm : b.toMatrix χ = (Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ).transpose := by
      ext i j
      simp [Module.Basis.toMatrix_apply, b, χ]
    rw [hm, Matrix.det_transpose, chartMajoranaEntry_det]
  have he := congrArg (fun A : V [⋀^Fin 4]→ₗ[ℂ] ℂ => A χ)
    (N.eq_smul_basis_det b)
  change L (fun j => ℓ (χ j)) = L (fun j => ℓ (b j)) * b.det χ at he
  simp_rw [hdet, hχ, hℓ, mul_comm _ (4 : ℂ)] at he
  exact he

private theorem freshChildResponse_apply
    (C : Leg → Leg → ℂ) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (i : Fin 2) (F : PlaneSlot (fun _ : Fin 2 => 1) → PlaneField)
    (v : Fin 4 → PlaneField) :
    secondParentChildResponse C c k i F v =
      secondParentMultilinear C c k (fun a => if a.1 = i then v a.2 else F a) := by
  classical
  rw [secondParentChildResponse_apply]
  congr 1
  funext ⟨j, l⟩
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

/-- On a fixed printed binary placement, changing the two complete
onsite Majorana words to their ordered charges contributes one quarter
per word. The connected expectation keeps its separate insertion
factorial and its original ordered outgoing embeddings. -/
theorem printedPreparedFreshBinary_sampledForest_eq_orderedCharge
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (h : Hist j) (z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (hr : KernelChart.z h = (z : ℂ))
    (w : Fin 2 → ℝ) (x : Fin 2 → Position) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    preparedParentSampledForestSymbol D h (fun i => localWord (w i) (x i)) c k =
      ((w 0 : ℂ) / 4 * ((w 1 : ℂ) / 4)) / 2 *
        ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 2 => 1),
          parentOrderedSymbol (chartNativeFourierLine j z)
            (fun a => preparedParentPhysicalCharge a.2 (x a.1)) e c k := by
  classical
  rw [preparedParentSampledForestSymbol_eq D hj h z hz hr, ← foldedPreparedParentSymbol_eq_signed_forest j z hz]
  let C := chartNativeFourierLine j z
  have hC (u v : Leg) : C u v = - C v u := by
    change chartNativeFourierLine j (z : ℂ) u v = -chartNativeFourierLine j (z : ℂ) v u
    rw [chartNativeFourierLine_eq_of_norm_lt_one j hz]
    exact planeCovariance_skew_of_norm_lt_one j hz u v
  let F (a : PlaneSlot (fun _ : Fin 2 => 1)) := planeFieldAt (x a.1, a.2)
  let G (a : PlaneSlot (fun _ : Fin 2 => 1)) :=
    if a.1 = 0 then preparedParentPhysicalCharge a.2 (x 0) else F a
  let Q (a : PlaneSlot (fun _ : Fin 2 => 1)) := preparedParentPhysicalCharge a.2 (x a.1)
  let L := secondParentMultilinear (degree := fun _ : Fin 2 => 1) C c k
  have h0 : L G = 4 * L F := by
    have he := freshChildResponse_charge_det C hC d c k (0 : Fin 2) (x 0) F
    simp only [freshChildResponse_apply] at he
    change L G = 4 * L _ at he
    have hF : (fun a : PlaneSlot (fun _ : Fin 2 => 1) =>
        if a.1 = 0 then planeFieldAt (x 0, a.2) else F a) = F := by
      funext a
      split_ifs with ha
      · simp [F, ha]
      · rfl
    rw [hF] at he
    exact he
  have h1 : L Q = 4 * L G := by
    have he := freshChildResponse_charge_det C hC d c k (1 : Fin 2) (x 1) G
    simp only [freshChildResponse_apply] at he
    have hv : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have hQ : (fun a : PlaneSlot (fun _ : Fin 2 => 1) =>
        if a.1 = 1 then preparedParentPhysicalCharge a.2 (x 1) else G a) = Q := by
      funext a
      rcases hv a.1 with h | h <;> simp [h, G, Q]
    have hG : (fun a : PlaneSlot (fun _ : Fin 2 => 1) =>
        if a.1 = 1 then planeFieldAt (x 1, a.2) else G a) = G := by
      funext a
      rcases hv a.1 with h | h <;> simp [h, G, F]
    rw [hQ, hG] at he
    exact he
  have hscale : L F = L Q / 16 := by rw [h1, h0]; ring
  have hprinted : foldedPreparedParentSymbol j z (fun i => localWord (w i) (x i)) c k =
      ((w 0 : ℂ) * (w 1 : ℂ)) / 2 * L F := by
    unfold foldedPreparedParentSymbol
    dsimp only
    simp only [one_ne_zero, ite_false, zero_add]
    let t₀ : (i : Fin 2) → Fin (localWord (w i) (x i)).length :=
      fun i => ⟨0, by simp [localWord]⟩
    rw [Finset.sum_eq_single t₀]
    · change _ * ((∏ i : Fin 2, (w i : ℂ)) *
        ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 2 => 1) =>
          StrictMono fun i => (planeSlots _).idxOf (e i)),
          parentSelectionSymbol C F e c k) = _
      rw [parentSelectionSymbol_sum_increasing, sum_parentSelections_eq_ordered]
      rw [← secondParentMultilinear_apply]
      have hf : (((2 * (d + 1)).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← mul_assoc ((↑((2 * (d + 1)).factorial) : ℂ)⁻¹) _, inv_mul_cancel₀ hf, one_mul]
      norm_num [Fin.prod_univ_two, Nat.factorial]
      ring
    · intro t _ ht
      exfalso
      apply ht
      funext i
      apply Fin.ext
      have hv := (t i).isLt
      change (t i).val < 1 at hv
      change (t i).val = 0
      omega
    · simp
  rw [hprinted, hscale]
  have hLQ : L Q = ∑ e, parentOrderedSymbol (chartNativeFourierLine j z) Q e c k :=
    secondParentMultilinear_apply C c k Q
  rw [← hLQ]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
