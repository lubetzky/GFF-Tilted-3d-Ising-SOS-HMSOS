-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalDegreeProfile
import Mathlib.Tactic

/-! # Joint order and degree budgets from the extended principal root profile -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer PhysicalT3Successor
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem joint_degree_budget
    {J : ℕ → Type*} (deg : ∀ k, J k → ℕ) (hpos : ∀ k j, 0 < deg k j)
    (keep : ∀ k, J k → Prop) [decKeep : ∀ k j, Decidable (keep k j)]
    (amp : ∀ k (j : J k), Fin (deg k j) → ℝ≥0∞)
    (M budget : ℝ≥0∞) (weight : ℕ → ℕ → ℝ≥0∞)
    (hz : ∀ n, weight 0 n = 0)
    (hdeg : ∀ k n, ∃ r : ∀ j : {j : J k // keep k j ∧ deg k j = n+2}, Fin (n+2),
      weight (k+1) n ≤ M * ∑' j : {j : J k // keep k j ∧ deg k j = n+2},
        amp k j.val (Fin.cast j.property.2.symm (r j)))
    (hglobal : ∀ slot : ∀ k (j : J k), Fin (deg k j),
      (∑' k, ∑' j : J k, if keep k j then amp k j (slot k j) else 0) ≤ budget) :
    (∑' k, ∑' n, weight k n) ≤ M * budget := by
  choose r hr using hdeg
  let slot (k : ℕ) (j : J k) : Fin (deg k j) :=
    if h : keep k j ∧ 2 ≤ deg k j then
      Fin.cast (by omega : deg k j - 2 + 2 = deg k j) (r k _ ⟨j, h.1, by omega⟩)
    else ⟨0, hpos k j⟩
  have hslot {k n : ℕ} (j : {j : J k // keep k j ∧ deg k j = n+2}) :
      slot k j.val = Fin.cast j.property.2.symm (r k n j) := by
    rcases j with ⟨j, hk, hn⟩
    have hd : n = deg k j - 2 := by omega
    subst n
    dsimp only [slot]
    rw [dite_eq_left (show keep k j ∧ 2 ≤ deg k j from ⟨hk, by omega⟩)]
  let f (k n : ℕ) (j : J k) :=
    if keep k j ∧ deg k j = n+2 then amp k j (slot k j) else 0
  have hf k n : weight (k+1) n ≤ M * ∑' j : J k, f k n j := by
    refine (hr k n).trans (mul_le_mul' le_rfl (le_of_eq ?_))
    simp_rw [← hslot]
    refine (tsum_subtype {j | keep k j ∧ deg k j = n+2}
      (fun j => amp k j (slot k j))).trans (tsum_congr fun j => ?_)
    dsimp only [f]
    by_cases hj : keep k j ∧ deg k j = n+2
    · rw [Set.indicator_of_mem (show j ∈ {j | keep k j ∧ deg k j = n+2} from hj), ite_eq_left hj]
    · rw [Set.indicator_of_notMem (show j ∉ {j | keep k j ∧ deg k j = n+2} from hj), ite_eq_right hj]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [hz, tsum_zero, zero_add]
  refine (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum (hf k)).trans ?_
  simp only [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl (le_trans ?_ (hglobal slot))
  apply ENNReal.tsum_le_tsum
  intro k
  refine (uv_tsum_by_degree (deg k) (f k) (fun n j h => by simp [f, h])).trans ?_
  apply ENNReal.tsum_le_tsum
  intro j
  dsimp only [f]
  by_cases hj : keep k j
  · rw [ite_eq_left hj]
    split <;> simp only [zero_le, le_refl]
  · simp only [hj, false_and, ite_false, le_refl]

/-- Group the actual principal chart budgets by emitted degree, using the root profile
on the same retained small histories with one chosen receiving slot per history. -/
theorem uvFieldLongPrincipal_jointBudget_of_rootProfile
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (V : Finset (UVNativeFieldEndpoint T)) (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    {a s ρ A cap : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hcap : 0 < cap) (hAcap : A ≤ cap)
    (budget : ℝ≥0∞) :
    let recv e (z : JetLeg × S) := ‖receive e z‖ * s ^ z.1.2.order *
      Real.exp (a * Real.sqrt (s * uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) e z.2.val))
    let pin e := ∑ α : JetLeg, recv e (α, ⟨0, hRoot⟩)
    let keep {k : ℕ} (j : UVSmallTupleCarrier D T k) :=
      uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V
    let amp {k : ℕ} (j : UVSmallTupleCarrier D T k) (r : Fin j.2.val.degree) :=
      ENNReal.ofReal ((ρ * Real.sqrt s * cap) ^ j.2.val.degree *
        ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
          (uvSmallTupleToField j).val Fin.elim0‖ *
        Real.exp (a * Real.sqrt (s * (j.2.val.regularLength D hT j.1 +
          uvSectionEmitterDistance T 0 (j.2.val.emitter r).2 + 1))) *
        pin (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val r))
    (∀ e, ∑ z, recv e z ≤ A) →
    (∀ slot : ∀ k (j : UVSmallTupleCarrier D T k), Fin j.2.val.degree,
      (∑' k, ∑' j : UVSmallTupleCarrier D T k,
        if keep j then amp j (slot k j) else 0) ≤ budget) →
    ∃ B : ℕ → ℕ → ℝ≥0∞,
      (∀ k n, (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ s ⟨n, α, q⟩ *
          (match k with
          | 0 => 0
          | k+1 => if Even (n+2) then
              uvFieldLongPrincipalImageMass D β ξ hT cut y C (k := k) V ⟨n, α, q⟩ S hRoot
                receive (uvSectionFieldLength D hT 0)
            else 0))) ≤ B k n) ∧
      (∑' k, ∑' n, B k n) ≤
        ENNReal.ofReal (Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4))) *
          (s⁻¹ ^ 2 * cap⁻¹)) * budget := by
  intro recv pin keep amp hRecv hRootProfile
  let M := ENNReal.ofReal (Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4))) *
    (s⁻¹ ^ 2 * cap⁻¹))
  let weight (k n : ℕ) :=
    ∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
      ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ s ⟨n, α, q⟩ *
        (match k with
        | 0 => 0
        | k+1 => if Even (n+2) then
            uvFieldLongPrincipalImageMass D β ξ hT cut y C (k := k) V ⟨n, α, q⟩ S hRoot
              receive (uvSectionFieldLength D hT 0)
          else 0))
  refine ⟨weight, fun _ _ => le_rfl, ?_⟩
  change (∑' k, ∑' n, weight k n) ≤ M * budget
  refine joint_degree_budget (J := UVSmallTupleCarrier D T) (fun _ j => j.2.val.degree)
    (fun _ j => j.2.property) (fun _ j => keep j)
    (decKeep := fun k j => Finset.decidableMem (uvSmallTupleToField j) (uvFieldLongPrincipalHistories k V))
    (fun _ j r => amp j r)
    M budget weight (fun n => by simp only [weight, mul_zero, ENNReal.ofReal_zero, Finset.sum_const_zero])
    ?_ hRootProfile
  intro k n
  by_cases he : Even (n+2)
  · obtain ⟨r, hr⟩ :=
      uvFieldLongPrincipal_orderDegree_le_of_receivingMass β ξ hT cut y C (k := k) (n := n)
        V S hRoot receive ha hs hρ hA hcap hAcap hRecv
    refine ⟨r, ?_⟩
    simp only [weight, he, ite_true]
    refine hr.trans (mul_le_mul' le_rfl (le_of_eq (tsum_congr fun j => ?_)))
    have hj : j.val.2.val.degree = n+2 := j.property.2
    have hrj : uvSlotOfDegree n (r j) j.val = Fin.cast hj.symm (r j) :=
      Fin.ext (uvSlotOfDegree_val (r j) j.val hj)
    have hp : (ρ * Real.sqrt s * cap) ^ j.val.2.val.degree =
        (ρ * Real.sqrt s * cap) ^ (n+2) :=
      congrArg (fun d : ℕ => (ρ * Real.sqrt s * cap) ^ d) hj
    simp only [amp, hrj, hp, finCongr_symm_apply, pin, recv]
  · exact ⟨fun _ => 0, by
      simp only [weight, he, ite_false, mul_zero, ENNReal.ofReal_zero, Finset.sum_const_zero, zero_le]⟩

end TiltedIsing.Impl.RG.Packet3
