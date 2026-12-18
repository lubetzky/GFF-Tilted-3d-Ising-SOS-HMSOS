-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalHistoryBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowMass
import Mathlib.Tactic

/-! # The chart price at each retained order and degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer PhysicalT3Successor
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem principal_chart_fubini
    {A Q P : Type*} [Fintype A] [Fintype Q] [Fintype P]
    (f : P → A → Q → ℝ) (hf : ∀ p a q, 0 ≤ f p a q)
    (d c : ℝ) (hc : 0 ≤ d / c) :
    (∑ a, ∑ q, ∑ p, ENNReal.ofReal ((d / c) * f p a q)) =
      ENNReal.ofReal (d * ((∑ p, ∑ a, ∑ q, f p a q) / c)) := by
  have hq p a : 0 ≤ ∑ q, (d / c) * f p a q :=
    Finset.sum_nonneg fun q _ => mul_nonneg hc (hf p a q)
  have he p a q : 0 ≤ (d / c) * f p a q := mul_nonneg hc (hf p a q)
  calc
    _ = ∑ p, ∑ a, ∑ q, ENNReal.ofReal ((d / c) * f p a q) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Q)) (t := (Finset.univ : Finset P))]
      exact Finset.sum_comm
    _ = ENNReal.ofReal (∑ p, ∑ a, ∑ q, (d / c) * f p a q) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => Finset.sum_nonneg fun a _ => hq p a)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => hq _ a),
        ENNReal.ofReal_sum_of_nonneg (fun q _ => he _ _ q)]
    _ = _ := by simp only [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]

/-- The absolute image sum at one permutation, jet word and quotient position tuple
of a small history. Only the literal section cutoff selects long rows. -/
@[expose] noncomputable def uvLongPrincipalSmallImageRow
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (σ : Equiv.Perm (Fin (n+2))) (α : Fin (n+2) → JetLeg)
    (q : Fin (n+1) → Pt ⧸ Γ[T]) (j : UVSmallTupleCarrier D T k) : ℝ :=
  if uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ (uvSmallTupleToField j))
    then ∑ u : (∀ i, UVFieldTailImage S (q i)),
      ‖uvFieldPrincipalHistoryRow D β ξ hT cut y C receive (uvSmallTupleToField j)
        ((@Fin.cons (n+1) (fun _ => JetLeg × S) (α 0, ⟨0, hRoot⟩)
          (fun i => (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i,(u i).val),
            (u i).property⟩))) ∘ σ)‖
    else 0

/-- Keep both finite chart indices and the permutation factorial when summing the
literal long image mass by small histories at the consumer degree. -/
theorem uvFieldLongPrincipal_weightedImageMass_eq_historySum
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (V : Finset (UVNativeFieldEndpoint T)) (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    let H := {j : UVSmallTupleCarrier D T k //
      uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V ∧ j.2.val.degree = n+2}
    (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ s ⟨n, α, q⟩ *
          uvFieldLongPrincipalImageMass D β ξ hT cut y C (k := k) V ⟨n, α, q⟩ S hRoot
            receive (uvSectionFieldLength D hT 0))) =
      ∑' j : H, ENNReal.ofReal
        (ρ ^ (n+2) * s ^ ((n+2 : ℝ) / 2 - 2) *
          ((∑ σ : Equiv.Perm (Fin (n+2)), ∑ α : Fin (n+2) → JetLeg,
            ∑ q : Fin (n+1) → Pt ⧸ Γ[T], s ^ jetWordOrder α *
              uvLongPrincipalSmallImageRow β ξ hT cut y C S hRoot receive σ α q j.val) /
            (n+2).factorial)) := by
  intro H
  let d : ℝ := ρ ^ (n+2) * s ^ ((n+2 : ℝ) / 2 - 2)
  let keep (j : UVSmallTupleCarrier D T k) :=
    uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V ∧ j.2.val.degree = n+2
  let f := uvLongPrincipalSmallImageRow β ξ hT cut y C (k := k) (n := n) S hRoot receive
  let g (σ : Equiv.Perm (Fin (n+2))) (α : Fin (n+2) → JetLeg)
      (q : Fin (n+1) → Pt ⧸ Γ[T]) (j : H) :=
    ENNReal.ofReal ((d / (n+2).factorial) * (s ^ jetWordOrder α * f σ α q j.val))
  have hf σ α q j : 0 ≤ f σ α q j := by
    dsimp only [f, uvLongPrincipalSmallImageRow]
    split
    · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · exact le_rfl
  have hweight α q :
      finiteVolumeJetChartWeight Γ[T] 0 ρ s ⟨n, α, q⟩ =
        (d / (n+2).factorial) * s ^ jetWordOrder α := by
    simp [finiteVolumeJetChartWeight, d]
  have he α q :
      ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ s ⟨n, α,q⟩ *
        uvFieldLongPrincipalImageMass D β ξ hT cut y C (k := k) V ⟨n, α,q⟩ S hRoot receive
          (uvSectionFieldLength D hT 0)) = ∑' j : H, ∑ σ, g σ α q j := by
    rw [ENNReal.ofReal_mul (finiteVolumeJetChartWeight_pos _ _ _ _ hρ hs _).le,
      uvFieldLongPrincipalImageMass_eq_smallDegree β ξ hT cut y C V S hRoot receive α q]
    have hF (j : UVSmallTupleCarrier D T k) : (∑ σ : Equiv.Perm (Fin (n+2)),
        if uvFieldLongPrincipalCut T (uvSectionFieldLength D hT 0 σ (uvSmallTupleToField j))
          then ENNReal.ofReal (∑ u : (∀ i, UVFieldTailImage S (q i)),
            ‖uvFieldPrincipalHistoryRow D β ξ hT cut y C receive (uvSmallTupleToField j)
              ((@Fin.cons (n+1) (fun _ => JetLeg × S) (α 0, ⟨0, hRoot⟩)
                (fun i => (α i.succ, ⟨infraredTorusImageEquiv Γ[T] (q i,(u i).val),
                  (u i).property⟩))) ∘ σ)‖)
          else 0) = ∑ σ, ENNReal.ofReal (f σ α q j) := by
      apply Finset.sum_congr rfl
      intro σ _
      dsimp only [f, uvLongPrincipalSmallImageRow]
      split <;> simp only [ite_true, ite_false, ENNReal.ofReal_zero]
    simp_rw [hF]
    have hmask : (∑' j : UVSmallTupleCarrier D T k, if keep j then
        ∑ σ, ENNReal.ofReal (f σ α q j) else 0) = ∑' j : H, ∑ σ, ENNReal.ofReal (f σ α q j.val) := by
      let F (j : UVSmallTupleCarrier D T k) := ∑ σ, ENNReal.ofReal (f σ α q j)
      change (∑' j, if keep j then F j else 0) = ∑' j : {j // keep j}, F j.val
      refine (tsum_congr fun j => ?_).trans (tsum_subtype {j | keep j} F).symm
      by_cases hj : keep j
      · rw [ite_eq_left hj, Set.indicator_of_mem (show j ∈ {x | keep x} from hj)]
      · rw [ite_eq_right hj, Set.indicator_of_notMem (show j ∉ {x | keep x} from hj)]
    change ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ s ⟨n, α,q⟩) *
      (∑' j : UVSmallTupleCarrier D T k, if keep j then
        ∑ σ, ENNReal.ofReal (f σ α q j) else 0) = _
    rw [hmask, hweight, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [f, g, uvLongPrincipalSmallImageRow]
    split
    · rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    · simp only [mul_zero, ENNReal.ofReal_zero]
  simp_rw [he]
  have hswap (α : Fin (n+2) → JetLeg) :
      (∑ q, ∑' j : H, ∑ σ, g σ α q j) = ∑' j : H, ∑ q, ∑ σ, g σ α q j :=
    (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
  simp only [hswap]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr
  intro j
  exact principal_chart_fubini (fun σ α q => s ^ jetWordOrder α * f σ α q j.val)
    (fun σ α q => mul_nonneg (pow_nonneg hs.le _) (hf σ α q j.val))
    d (n+2).factorial (by dsimp only [d]; positivity)

/-- At each connected order and chart degree the actual image mass is paid by
the same kept small-history BBF factors with one maximal receiver slot per history. -/
theorem uvFieldLongPrincipal_orderDegree_le_of_receivingMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k n : ℕ} (V : Finset (UVNativeFieldEndpoint T)) (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    {a s ρ A cap : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hcap : 0 < cap) (hAcap : A ≤ cap) :
    let recv e (z : JetLeg × S) := ‖receive e z‖ * s ^ z.1.2.order *
      Real.exp (a * Real.sqrt (s * uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) e z.2.val))
    let pin e := ∑ α : JetLeg, recv e (α, ⟨0, hRoot⟩)
    let H := {j : UVSmallTupleCarrier D T k //
      uvSmallTupleToField j ∈ uvFieldLongPrincipalHistories k V ∧ j.2.val.degree = n+2}
    (∀ e, ∑ z, recv e z ≤ A) →
    ∃ slot : ∀ j : H, Fin (n+2),
      (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ s ⟨n, α, q⟩ *
          uvFieldLongPrincipalImageMass D β ξ hT cut y C (k := k) V ⟨n, α, q⟩ S hRoot
            receive (uvSectionFieldLength D hT 0))) ≤
      ENNReal.ofReal (Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4))) *
        (s⁻¹ ^ 2 * cap⁻¹)) *
      ∑' j : H,
        ENNReal.ofReal ((ρ * Real.sqrt s * cap) ^ (n+2) *
          ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C
            (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
            (uvSmallTupleToField j.val).val Fin.elim0‖ *
          (Real.exp (a * Real.sqrt (s * (j.val.2.val.regularLength D hT j.val.1 +
            uvSectionEmitterDistance T 0 (j.val.2.val.emitter (uvSlotOfDegree n (slot j) j.val)).2 + 1)))) *
            pin (physicalT3OuterEmittingLabel (uvSmallTupleToField j.val).val
              ((finCongr j.property.2).symm (slot j)))) := by
  intro recv pin H hRec
  have hprof (j : H) :=
    uvLongPrincipal_historyAlternation_le_of_receivingMass β ξ hT cut y C j.val j.property.2
      S hRoot receive ha hs.le hA hRec
  choose slot hslot using hprof
  refine ⟨slot, ?_⟩
  rw [uvFieldLongPrincipal_weightedImageMass_eq_historySum β ξ hT cut y C (k := k)
    V S hRoot receive hs hρ]
  let d : ℝ := ρ ^ (n+2) * s ^ ((n+2 : ℝ) / 2 - 2)
  let f := uvLongPrincipalSmallImageRow β ξ hT cut y C (k := k) (n := n) S hRoot receive
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  let R := ∑ σ, ∑ α, ∑ q, s ^ jetWordOrder α * f σ α q j.val
  change ENNReal.ofReal (d * (R / (n+2).factorial)) ≤ _
  let decay := Real.exp (-a * Real.sqrt (s * (vacuumTreeSystole T / 4)))
  let B := ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C
    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j.val).val Fin.elim0‖
  let L := j.val.2.val.regularLength D hT j.val.1 +
    uvSectionEmitterDistance T 0 (j.val.2.val.emitter (uvSlotOfDegree n (slot j) j.val)).2 + 1
  let p := pin (physicalT3OuterEmittingLabel (uvSmallTupleToField j.val).val
    ((finCongr j.property.2).symm (slot j)))
  let P := Real.exp (a * Real.sqrt (s * L)) * p
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => by
    dsimp only [recv]
    positivity
  have hprice : R / (n+2).factorial ≤ decay * B * P * A^(n+1) := by
    dsimp only [R, f, uvLongPrincipalSmallImageRow]
    have h := hslot j
    convert h using 2
    apply Finset.sum_congr rfl
    intro σ _
    split
    · simp only [show uvFieldLongPrincipalCut T
          (uvSectionFieldLength D hT 0 σ (uvSmallTupleToField j.val)) = true by assumption,
        ite_true, Finset.mul_sum]
    · simp_all only [ite_false, Finset.sum_const_zero, mul_zero]
  change _ ≤ ENNReal.ofReal (decay * (s⁻¹ ^ 2 * cap⁻¹)) *
    ENNReal.ofReal ((ρ * Real.sqrt s * cap) ^ (n+2) * B * Real.exp (a * Real.sqrt (s * L)) * p)
  rw [mul_assoc ((ρ * Real.sqrt s * cap) ^ (n+2) * B)]
  change _ ≤ ENNReal.ofReal (decay * (s⁻¹ ^ 2 * cap⁻¹)) *
    ENNReal.ofReal ((ρ * Real.sqrt s * cap) ^ (n+2) * B * P)
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hprice (by dsimp only [d]; positivity))).trans ?_
  rw [← ENNReal.ofReal_mul (by dsimp only [decay]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hw := uv_weight_algebra hρ hs hA hcap hAcap (d := n+2) (by omega)
  have hother : 0 ≤ decay * B * P :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (mul_nonneg (Real.exp_nonneg _) hp)
  calc
    _ = (d * A ^ (n+2-1)) * (decay * B * P) := by
      rw [show n+2-1 = n+1 by omega]
      ring
    _ ≤ ((s⁻¹ ^ 2 * cap⁻¹) * (ρ * Real.sqrt s * cap) ^ (n+2)) * (decay * B * P) :=
      mul_le_mul_of_nonneg_right (by simpa only [d, Nat.cast_add, Nat.cast_ofNat] using hw) hother
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
