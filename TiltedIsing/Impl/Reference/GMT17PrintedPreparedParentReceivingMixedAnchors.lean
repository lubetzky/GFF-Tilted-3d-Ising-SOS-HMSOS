-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshStarts
public import TiltedIsing.Impl.RG.DiracParityWickGraphs
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshStarts
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import TiltedIsing.Impl.RG.DiracParityGraphSums
import Mathlib.Tactic

/-! # Physical starts on a connected mixed Wick row -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The directed fast packets and ordered retained packets of one Wick matching. -/
@[expose] def printedPreparedWickAnchorPackets {I : Type} {j m d : ℕ}
    (black white : Fin m → I) (σ : Equiv.Perm (Fin m)) (retained : Fin (d + 1) → I)
    (fastOffset : Fin m → Position) (slowOffset : Fin (d + 1) → Position)
    (fast : Fin m → Packet j) (slow : Fin (d + 1) → Packet j) :
    Fin m ⊕ Fin (d + 1) → PrintedBranchAnchorPacket I j
  | .inl l => ⟨black (σ l), some (white l), fastOffset l, fast l⟩
  | .inr l => ⟨retained l, none, slowOffset l, slow l⟩

private theorem wickAnchor_increments_injective {I : Type} {m d : ℕ}
    (black white : Fin m → I) (σ : Equiv.Perm (Fin m)) (retained : Fin (d + 1) → I)
    (hc : (diracWickContractionGraph black white σ).reachableSetoid = ⊤) :
    Function.Injective (fun x : I → Position =>
      Sum.elim (fun l => x (black (σ l)) - x (white l)) (fun l => x (retained l))) := by
  intro x y h
  let G := diracWickContractionGraph black white σ
  have hed (u v : I) (huv : G.Adj u v) : x u - y u = x v - y v := by
    change u ≠ v ∧ ∃ l, (black (σ l) = u ∧ white l = v) ∨
      (black (σ l) = v ∧ white l = u) at huv
    rcases huv with ⟨_, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact sub_eq_sub_iff_sub_eq_sub.mp (congrFun h (.inl l))
    · exact (sub_eq_sub_iff_sub_eq_sub.mp (congrFun h (.inl l))).symm
  have hr : x (retained 0) = y (retained 0) := congrFun h (.inr 0)
  funext v
  have hv : G.Reachable (retained 0) v := by
    change (diracWickContractionGraph black white σ).reachableSetoid (retained 0) v
    rw [hc]
    trivial
  have hh : x (retained 0) - y (retained 0) = x v - y v := by
    have walk := (G.reachable_iff_reflTransGen (retained 0) v).mp hv
    clear hv
    induction walk with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hed _ _ hab)
  exact sub_eq_zero.mp (hh.symm.trans (sub_eq_zero.mpr hr))

/-- At fixed valences, connectivity and one retained packet make the
absolute anchor sum finite. This pays the fresh-start reindexing on an
actual connected matching with arbitrary inherited vertices and offsets.
The estimate is per matching at a fixed ordered word. -/
theorem printedPreparedFreshStarts_tsum_of_connectedWick
    {I : Type} [DecidableEq I] {j m d : ℕ} (hj : 1 ≤ j) (fresh : Finset I)
    (black white : Fin m → I) (σ : Equiv.Perm (Fin m)) (retained : Fin (d + 1) → I)
    (hc : (diracWickContractionGraph black white σ).reachableSetoid = ⊤)
    (fastOffset : Fin m → Position) (slowOffset : Fin (d + 1) → Position)
    (fast : Fin m → Packet j) (slow : Fin (d + 1) → Packet j)
    (A : (I → Position) → ℂ) {B : ℝ} (hB : ∀ x, ‖A x‖ ≤ B)
    (hA : ∀ i ∈ fresh, ∀ x t, A (Function.update x i t) = A x) :
    let p := printedPreparedWickAnchorPackets black white σ retained fastOffset slowOffset fast slow
    let F (x : I → Position) := A x * ∏ l, (p l).value x
    (∀ i ∈ fresh,
      let s := Finset.univ.filter (fun l => (p l).incident i)
      0 < s.card ∧ s.card ≤ 4) →
    Summable (fun x => ‖F x‖) ∧
      (∑' x, F x) = (2 : ℂ) ^ fresh.card * ∑' x : I → Position,
        F (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  classical
  intro p F hcount
  let L := Fin m ⊕ Fin (d + 1)
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let Δ (x : I → Position) : L → Position :=
    Sum.elim (fun l => x (black (σ l)) - x (white l)) (fun l => x (retained l))
  let g (l : L) (z : Position) := ‖packetAt (p l).packet ((p l).offset + z)‖
  have hg (l : L) : Summable (g l) :=
    (packetAt_summable_norm (p l).packet).comp_injective (Equiv.addLeft (p l).offset).injective
  have hprod := dirac_independent_edge_product_summable (Fintype.card L)
    (fun i => g (e i)) (fun i => hg (e i)) (fun i z => norm_nonneg _)
  have hinj : Function.Injective (fun x i => Δ x (e i)) := by
    intro x y h
    apply wickAnchor_increments_injective black white σ retained hc
    funext l
    simpa only [e.apply_symm_apply] using congrFun h (e.symm l)
  have he (l : L) (x : I → Position) : g l (Δ x l) = ‖(p l).value x‖ := by
    cases l <;> simp [g, Δ, p, printedPreparedWickAnchorPackets,
      PrintedBranchAnchorPacket.value, add_sub_assoc]
  have hp : Summable (fun x : I → Position => ‖∏ l, (p l).value x‖) := by
    apply (hprod.comp_injective hinj).congr
    intro x
    change (∏ i, g (e i) (Δ x (e i))) = _
    simp only [he, norm_prod]
    exact e.prod_comp (fun l => ‖(p l).value x‖)
  have hF : Summable (fun x => ‖F x‖) := by
    apply (hp.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  exact ⟨hF, printedPreparedFreshStarts_tsum_packetProduct hj fresh p A hA hcount hF.of_norm⟩

/-- Reindex the fresh physical starts of the signed replica moment at
fixed incoming valences. The inherited anchors and retained factors
are the same on both sides of the equality. -/
theorem printedPreparedFreshStarts_tsum_of_replicaMoment
    {I : Type} [Fintype I] [LinearOrder I] {j m d : ℕ} (hj : 1 ≤ j) (fresh : Finset I)
    (black white : Fin m → I) (retained : Fin (d + 1) → I)
    (fastOffset : Fin m → Fin m → Position) (slowOffset : Fin (d + 1) → Position)
    (fast : Fin m → Fin m → Packet j) (slow : Fin (d + 1) → Packet j)
    (A : (I → Position) → ℂ) {B : ℝ} (hB : ∀ x, ‖A x‖ ≤ B)
    (hA : ∀ i ∈ fresh, ∀ x t, A (Function.update x i t) = A x) :
    let p (σ : Equiv.Perm (Fin m)) := printedPreparedWickAnchorPackets black white σ retained
      (fun l => fastOffset (σ l) l) slowOffset (fun l => fast (σ l) l) slow
    let M (x : I → Position) := Matrix.of fun a b =>
      packetAt (fast a b) (fastOffset a b + x (black a) - x (white b))
    let C (x : I → Position) := A x * gaussianReplicaConnectedMoment black white (M x) *
      ∏ l, packetAt (slow l) (slowOffset l + x (retained l))
    (∀ σ, (diracWickContractionGraph black white σ).reachableSetoid = ⊤ →
      ∀ i ∈ fresh, let s := Finset.univ.filter (fun l => (p σ l).incident i)
        0 < s.card ∧ s.card ≤ 4) →
    Summable (fun x => ‖C x‖) ∧
      (∑' x, C x) = (2 : ℂ) ^ fresh.card * ∑' x : I → Position,
        C (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  classical
  intro p M C hcount
  let r (x : I → Position) (i : I) := if i ∈ fresh then chartCellDisplacement (x i) else x i
  let F (σ : Equiv.Perm (Fin m)) (x : I → Position) :=
    if (diracWickContractionGraph black white σ).reachableSetoid = ⊤ then
      (A x * (Equiv.Perm.sign σ : ℤ)) * ∏ l, (p σ l).value x
    else 0
  have hF (σ : Equiv.Perm (Fin m)) : Summable (fun x => ‖F σ x‖) ∧
      (∑' x, F σ x) = (2 : ℂ) ^ fresh.card * ∑' x, F σ (r x) := by
    by_cases hc : (diracWickContractionGraph black white σ).reachableSetoid = ⊤
    · let a (x : I → Position) : ℂ := A x * (Equiv.Perm.sign σ : ℤ)
      have hb (x) : ‖a x‖ ≤ B * ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ := by
        rw [show a x = A x * ((Equiv.Perm.sign σ : ℤ) : ℂ) from rfl, norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
      have ha (i) (hi : i ∈ fresh) (x : I → Position) (t : Position) :
          a (Function.update x i t) = a x := by simp only [a, hA i hi x t]
      simpa only [F, ite_eq_left hc, a, r] using
        printedPreparedFreshStarts_tsum_of_connectedWick hj fresh black white σ retained hc
          (fun l => fastOffset (σ l) l) slowOffset (fun l => fast (σ l) l) slow a hb ha (hcount σ hc)
    · simp [F, hc]
  have hC (x : I → Position) : C x = ∑ σ, F σ x := by
    unfold C
    rw [diracReplicaConnectedMoment_wick_graph_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hc : (diracWickContractionGraph black white σ).reachableSetoid = ⊤
    · simp only [F, ite_eq_left hc, Fintype.prod_sum_type, p, printedPreparedWickAnchorPackets,
        PrintedBranchAnchorPacket.value, Option.map_some, Option.getD_some, Option.map_none,
        Option.getD_none, sub_zero, gaussianMomentCoefficient, M, Matrix.of_apply]
      ac_rfl
    · simp [F, hc]
  have hr : Function.Injective r := by
    intro x y h
    funext i
    by_cases hi : i ∈ fresh
    · exact chartCellDisplacement_injective (by simpa only [r, ite_eq_left hi] using congrFun h i)
    · simpa only [r, ite_eq_right hi] using congrFun h i
  have hR (σ : Equiv.Perm (Fin m)) : Summable (fun x => F σ (r x)) :=
    (hF σ).1.of_norm.comp_injective hr
  refine ⟨((summable_sum fun σ _ => (hF σ).1.of_norm).congr (fun x => (hC x).symm)).norm, ?_⟩
  change (∑' x, C x) = (2 : ℂ) ^ fresh.card * ∑' x, C (r x)
  simp_rw [hC]
  rw [Summable.tsum_finsetSum (fun σ _ => (hF σ).1.of_norm),
    Summable.tsum_finsetSum (fun σ _ => hR σ), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun σ _ => (hF σ).2)

end TiltedIsing.Impl.Reference.GMT17Printed
