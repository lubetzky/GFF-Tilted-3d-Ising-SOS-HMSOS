-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchors
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchors
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshStarts
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import TiltedIsing.Impl.RG.DiracParityGraphSums
import Mathlib.Tactic

/-! # A fixed-valence anchor majorant uniform in the child offsets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The absolute start mass of one connected matching is bounded uniformly
over the offsets of its original slots. The bound uses a product of
summable packet norms on independent edge increments. It applies at fixed
valence, before the inherited child placement sums. -/
theorem printedPreparedWickAnchorProduct_mass_le
    {I : Type} {j m d : ℕ}
    (black white : Fin m → I) (σ : Equiv.Perm (Fin m)) (retained : Fin (d + 1) → I)
    (hc : (diracWickContractionGraph black white σ).reachableSetoid = ⊤)
    (fastOffset : Fin m → Position) (slowOffset : Fin (d + 1) → Position)
    (fast : Fin m → Packet j) (slow : Fin (d + 1) → Packet j)
    (A : (I → Position) → ℂ) {B : ℝ} (hB : ∀ x, ‖A x‖ ≤ B) :
    let p := printedPreparedWickAnchorPackets black white σ retained fastOffset slowOffset fast slow
    let Q (x : I → Position) := A x * ∏ l, (p l).value x
    let f : Fin m ⊕ Fin (d + 1) → Packet j := Sum.elim fast slow
    Summable (fun x => ‖Q x‖) ∧
      (∑' x, ‖Q x‖) ≤ B * ∑' u : (Fin m ⊕ Fin (d + 1)) → Position,
        ∏ l, ‖packetAt (f l) (u l)‖ := by
  classical
  intro p Q f
  let L := Fin m ⊕ Fin (d + 1)
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let Δ (x : I → Position) : L → Position :=
    Sum.elim (fun l => x (black (σ l)) - x (white l)) (fun l => x (retained l))
  let E (x : I → Position) (l : L) := (p l).offset + Δ x l
  let P (u : L → Position) := ∏ l, ‖packetAt (f l) (u l)‖
  have hP : Summable P := by
    let R := (Equiv.arrowCongr e (Equiv.refl Position))
    have h := dirac_independent_edge_product_summable (Fintype.card L)
      (fun i z => ‖packetAt (f (e i)) z‖)
      (fun i => packetAt_summable_norm (f (e i))) (fun _ _ => norm_nonneg _)
    apply (h.comp_injective R.symm.injective).congr
    intro u
    change (∏ i, ‖packetAt (f (e i)) (u (e i))‖) = _
    exact e.prod_comp (fun l => ‖packetAt (f l) (u l)‖)
  have he : Function.Injective E := by
    intro x y h
    apply wickAnchor_increments_injective black white σ retained hc
    funext l
    exact add_left_cancel (congrFun h l)
  have hp (x : I → Position) : ‖∏ l, (p l).value x‖ = P (E x) := by
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro l _
    cases l <;> simp [p, P, E, Δ, f, printedPreparedWickAnchorPackets,
      PrintedBranchAnchorPacket.value, add_sub_assoc]
  have hn (u : L → Position) : 0 ≤ P u := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hbound (x : I → Position) : ‖Q x‖ ≤ B * P (E x) := by
    dsimp only [Q]
    rw [norm_mul, hp]
    exact mul_le_mul_of_nonneg_right (hB x) (hn _)
  have hh := (hP.comp_injective he).mul_left B
  have hQ := hh.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ => 0))
  refine ⟨hQ, ?_⟩
  calc
    _ ≤ ∑' x, B * P (E x) := hQ.tsum_le_tsum hbound hh
    _ = B * ∑' x, P (E x) := (hP.comp_injective he).tsum_mul_left B
    _ ≤ _ := mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hP hn he) hB₀

private theorem mixedAnchor_tsum_prod_of_rows {P X : Type}
    (Q : P → X → ℂ) (ev : X → X) (hev : Function.Injective ev) (c : ℂ)
    (hQ : Summable (fun u : P × X => ‖Q u.1 u.2‖))
    (hrow : ∀ p, (∑' x, Q p x) = c * ∑' x, Q p (ev x)) :
    (∑' u : P × X, Q u.1 u.2) = c * ∑' u : P × X, Q u.1 (ev u.2) := by
  have h : Summable (fun u : P × X => Q u.1 (ev u.2)) :=
    hQ.of_norm.comp_injective ((Function.injective_id (α := P)).prodMap hev)
  rw [hQ.of_norm.tsum_prod' hQ.of_norm.prod_factor, h.tsum_prod' h.prod_factor]
  simp only [hrow, tsum_mul_left]

/-- A summable inherited-placement weight pays the joint start sum of
one fixed connected matching. The shifts at the two ends of a line
may depend on the inherited placement. The packet profiles remain
fixed, so the same bound applies before and after the even restriction. -/
theorem printedPreparedFreshStarts_tsum_of_connectedPlacementRows
    {P I : Type} [DecidableEq I] {j m d : ℕ} (hj : 1 ≤ j) (fresh : Finset I)
    (black white : Fin m → I) (σ : Equiv.Perm (Fin m)) (retained : Fin (d + 1) → I)
    (hc : (diracWickContractionGraph black white σ).reachableSetoid = ⊤)
    (fastOffset : P → Fin m → Position) (slowOffset : P → Fin (d + 1) → Position)
    (fast : Fin m → Packet j) (slow : Fin (d + 1) → Packet j)
    (A : P → (I → Position) → ℂ) (B : P → ℝ) (hB : Summable B)
    (hAB : ∀ p x, ‖A p x‖ ≤ B p)
    (hA : ∀ p i, i ∈ fresh → ∀ x t, A p (Function.update x i t) = A p x) :
    let packets (p : P) := printedPreparedWickAnchorPackets black white σ retained
      (fastOffset p) (slowOffset p) fast slow
    let row (p : P) (x : I → Position) := A p x * ∏ l, (packets p l).value x
    (∀ p i, i ∈ fresh →
      let s := Finset.univ.filter (fun l => (packets p l).incident i)
      0 < s.card ∧ s.card ≤ 4) →
    Summable (fun u : P × (I → Position) => ‖row u.1 u.2‖) ∧
      (∑' u : P × (I → Position), row u.1 u.2) =
        (2 : ℂ) ^ fresh.card * ∑' u : P × (I → Position),
          row u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i) := by
  classical
  intro packets row hcount
  let f : Fin m ⊕ Fin (d + 1) → Packet j := Sum.elim fast slow
  let M := ∑' u : (Fin m ⊕ Fin (d + 1)) → Position, ∏ l, ‖packetAt (f l) (u l)‖
  have hmass (p : P) : Summable (fun x => ‖row p x‖) ∧ (∑' x, ‖row p x‖) ≤ B p * M :=
    printedPreparedWickAnchorProduct_mass_le black white σ retained hc
      (fastOffset p) (slowOffset p) fast slow (A p) (hAB p)
  have hsum : Summable (fun u : P × (I → Position) => ‖row u.1 u.2‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun p => (hmass p).1, ?_⟩
    exact (hB.mul_right M).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (fun p => (hmass p).2)
  let ev (x : I → Position) (i : I) := if i ∈ fresh then chartCellDisplacement (x i) else x i
  have hev : Function.Injective ev := by
    intro x y h
    funext i
    by_cases hi : i ∈ fresh
    · exact chartCellDisplacement_injective (by simpa only [ev, ite_eq_left hi] using congrFun h i)
    · simpa only [ev, ite_eq_right hi] using congrFun h i
  have hw (p : P) : (∑' x, row p x) = (2 : ℂ) ^ fresh.card * ∑' x, row p (ev x) := by
    exact printedPreparedFreshStarts_tsum_packetProduct hj fresh (packets p) (A p)
      (hA p) (hcount p) (hmass p).1.of_norm
  exact ⟨hsum, mixedAnchor_tsum_prod_of_rows row ev hev ((2 : ℂ) ^ fresh.card) hsum hw⟩

end TiltedIsing.Impl.Reference.GMT17Printed
