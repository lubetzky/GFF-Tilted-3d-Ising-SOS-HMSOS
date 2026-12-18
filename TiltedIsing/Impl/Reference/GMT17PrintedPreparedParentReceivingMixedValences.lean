-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedJointForest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedRelativeAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchorMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshStarts
import Mathlib.Tactic

/-! # The joint spatial interchange with the actual finite valence ranges -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The mixed branch at its original translated point words, before
summing the common physical anchor. The scalar weight includes the
original prepared word coefficients and the insertion factorial. -/
@[expose] noncomputable def printedPreparedPointForestRowOn {r j d l : ℕ}
    (D : InfraredShellData) (z : ℂ) (degree : Fin (r + 2) → ℕ)
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (q : Probe l (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) : ℂ :=
  let field (u : PlaneSlot degree) :=
    printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))
  c * ∑ α : PlaneSlot degree → Fin 4,
    ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
      preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α field *
        ∏ i, preparedParentRestoredCellFieldTest D q 0 i
          (preparedParentChargeComponent (α (e i)) (field (e i)))

/-- The mixed branch at its original translated point words, before
summing the common physical anchor. The scalar weight includes the
original prepared word coefficients and the insertion factorial. -/
@[expose] noncomputable def printedPreparedPointForestRow {r j d : ℕ}
    (D : InfraredShellData) (z : ℂ) (degree : Fin (r + 2) → ℕ)
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) : ℂ :=
  printedPreparedPointForestRowOn (j := j) D z degree majorana offset q c x

private theorem printedPreparedPointForestRow_cast_degree {r j d : ℕ}
    (D : InfraredShellData) (z : ℂ) {degree degree' : Fin (r + 2) → ℕ} (h : degree = degree')
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) :
    printedPreparedPointForestRow D z degree' (h ▸ majorana) (h ▸ offset) q c x =
      printedPreparedPointForestRow D z degree majorana offset q c x := by
  cases h
  rfl

private theorem printedPreparedPointForestRowOn_cast_degree {r j d l : ℕ}
    (D : InfraredShellData) (z : ℂ) {degree degree' : Fin (r + 2) → ℕ} (h : degree = degree')
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (q : Probe l (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) :
    printedPreparedPointForestRowOn (j := j) D z degree' (h ▸ majorana) (h ▸ offset) q c x =
      printedPreparedPointForestRowOn (j := j) D z degree majorana offset q c x := by
  cases h
  rfl

/-- At a fixed tree, only finitely many incoming valence vectors occur.
Use the fixed-valence joint majorant separately on their disjoint fibres,
then sum their spatial series. -/
theorem printedPreparedPointForest_summable_of_valenceCap_of_packet_le {P : Type} {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (degree : P → Fin (r + 2) → ℕ) (cap : Fin (r + 2) → ℕ)
    (hcap : ∀ p i, degree p i < cap i)
    (majorana : ∀ p, PlaneSlot (degree p) → Fin 4)
    (offset : ∀ p, PlaneSlot (degree p) → Position)
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : P → ℂ) (hc : Summable fun p => ‖c p‖) :
    Summable (fun u : P × (Fin (r + 2) → Position) =>
      ‖printedPreparedPointForestRowOn (j := j) D z (degree u.1) (majorana u.1) (offset u.1) q (c u.1) u.2‖) := by
  classical
  let V := Fin (r + 2) → Position
  let K := ∀ i, Fin (cap i)
  let key (p : P) : K := fun i => ⟨degree p i, hcap p i⟩
  let B (k : K) := {p : P // key p = k}
  let row (p : P) (x : V) := printedPreparedPointForestRowOn (j := j) D z (degree p)
    (majorana p) (offset p) q (c p) x
  have hB (k : K) : Summable (fun u : B k × V => ‖row u.1 u.2‖) := by
    let deg (k : K) (i : Fin (r + 2)) := (k i).val
    have hd (p : B k) : degree p.val = deg k :=
      congrArg deg p.property
    let γ (p : B k) : PlaneSlot (deg k) → Fin 4 := hd p ▸ majorana p.val
    let y (p : B k) : PlaneSlot (deg k) → Position := hd p ▸ offset p.val
    have H := printedPreparedPointForest_summable_of_fixedDegree_of_packet_le D hj z hz (deg k)
      γ y hjl q (fun p => c p.val) (hc.comp_injective Subtype.val_injective)
    refine H.congr fun u => ?_
    change ‖printedPreparedPointForestRowOn (j := j) D z (deg k) (γ u.1) (y u.1) q (c u.1.val) u.2‖ = _
    exact congrArg norm (printedPreparedPointForestRowOn_cast_degree (j := j) D z (hd u.1)
      (majorana u.1.val) (offset u.1.val) q (c u.1.val) u.2)
  let e : (Σ k : K, B k × V) ≃ P × V :=
    (Equiv.sigmaProdDistrib B V).symm.trans ((Equiv.sigmaFiberEquiv key).prodCongr (Equiv.refl V))
  have h : Summable (fun u : Σ k : K, B k × V => ‖row u.2.1 u.2.2‖) :=
    (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
      ⟨hB, (hasSum_fintype _).summable⟩
  change Summable ((fun u : P × V => ‖row u.1 u.2‖) ∘ e) at h
  exact e.summable_iff.mp h

/-- At a fixed tree, only finitely many incoming valence vectors occur.
Use the fixed-valence joint majorant separately on their disjoint fibres,
then sum their spatial series. -/
theorem printedPreparedPointForest_summable_of_valenceCap {P : Type} {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (degree : P → Fin (r + 2) → ℕ) (cap : Fin (r + 2) → ℕ)
    (hcap : ∀ p i, degree p i < cap i)
    (majorana : ∀ p, PlaneSlot (degree p) → Fin 4)
    (offset : ∀ p, PlaneSlot (degree p) → Position)
    (q : Probe (j + 1) (2 * (d + 1))) (c : P → ℂ) (hc : Summable fun p => ‖c p‖) :
    Summable (fun u : P × (Fin (r + 2) → Position) =>
      ‖printedPreparedPointForestRow D z (degree u.1) (majorana u.1) (offset u.1) q (c u.1) u.2‖) :=
  printedPreparedPointForest_summable_of_valenceCap_of_packet_le D hj z hz degree cap hcap
    majorana offset (Nat.le_succ _) q c hc

/-- The full signed forest admits a joint physical-anchor sum, and
restriction to the even starts of the fresh quartics commutes with the
sum of the original point words. -/
theorem printedPreparedFreshStarts_hasSum_of_boundedPointForest_of_packet_le {P : Type} {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (degree : P → Fin (r + 2) → ℕ) (cap : Fin (r + 2) → ℕ)
    (hcap : ∀ p i, degree p i < cap i)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ p i, i ∈ fresh → degree p i = 1)
    (majorana : ∀ p, PlaneSlot (degree p) → Fin 4)
    (offset : ∀ p, PlaneSlot (degree p) → Position)
    (hlocal : ∀ p i, i ∈ fresh → Function.Bijective (fun k => majorana p ⟨i, k⟩))
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : P → ℂ) (hc : Summable fun p => ‖c p‖) :
    let row (p : P) := printedPreparedPointForestRowOn (j := j) D z (degree p) (majorana p) (offset p) q (c p)
    HasSum (fun u : P × ((Fin (r + 1) → Position) × Position) =>
      row u.1 (Fin.cases u.2.2 (fun i => u.2.1 i + u.2.2)))
      ((2 : ℂ) ^ fresh.card * ∑' u : P × (Fin (r + 2) → Position),
        row u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i)) := by
  classical
  intro row
  let V := Fin (r + 2) → Position
  let ev (x : V) (i : Fin (r + 2)) := if i ∈ fresh then chartCellDisplacement (x i) else x i
  have hev : Function.Injective ev := by
    intro x y h
    funext i
    by_cases hi : i ∈ fresh
    · exact chartCellDisplacement_injective (by simpa only [ev, ite_eq_left hi] using congrFun h i)
    · simpa only [ev, ite_eq_right hi] using congrFun h i
  let a := mixedParentAnchorEquiv r
  let e := Equiv.prodCongr (Equiv.refl P) a
  have hs : Summable (fun u : P × V => ‖row u.1 u.2‖) :=
    printedPreparedPointForest_summable_of_valenceCap_of_packet_le D hj z hz degree cap hcap
      majorana offset hjl q c hc
  have hrow (p : P) : (∑' x, row p x) = (2 : ℂ) ^ fresh.card * ∑' x, row p (ev x) := by
    have H := printedPreparedFreshStarts_hasSum_of_pointForest_of_packet_le D hj z hz (degree p) fresh
      (hdegree p) (majorana p) (offset p) (hlocal p) hjl q (c p)
    change HasSum (row p ∘ a) ((2 : ℂ) ^ fresh.card * ∑' x, row p (ev x)) at H
    exact ((a.hasSum_iff).mp H).tsum_eq
  have he := mixedAnchor_tsum_prod_of_rows row ev hev ((2 : ℂ) ^ fresh.card) hs hrow
  change HasSum ((fun u : P × V => row u.1 u.2) ∘ e) _
  exact (e.hasSum_iff).mpr (he ▸ hs.of_norm.hasSum)

/-- The full signed forest admits a joint physical-anchor sum, and
restriction to the even starts of the fresh quartics commutes with the
sum of the original point words. -/
theorem printedPreparedFreshStarts_hasSum_of_boundedPointForest {P : Type} {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (degree : P → Fin (r + 2) → ℕ) (cap : Fin (r + 2) → ℕ)
    (hcap : ∀ p i, degree p i < cap i)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ p i, i ∈ fresh → degree p i = 1)
    (majorana : ∀ p, PlaneSlot (degree p) → Fin 4)
    (offset : ∀ p, PlaneSlot (degree p) → Position)
    (hlocal : ∀ p i, i ∈ fresh → Function.Bijective (fun k => majorana p ⟨i, k⟩))
    (q : Probe (j + 1) (2 * (d + 1))) (c : P → ℂ) (hc : Summable fun p => ‖c p‖) :
    let row (p : P) := printedPreparedPointForestRow D z (degree p) (majorana p) (offset p) q (c p)
    HasSum (fun u : P × ((Fin (r + 1) → Position) × Position) =>
      row u.1 (Fin.cases u.2.2 (fun i => u.2.1 i + u.2.2)))
      ((2 : ℂ) ^ fresh.card * ∑' u : P × (Fin (r + 2) → Position),
        row u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i)) :=
  printedPreparedFreshStarts_hasSum_of_boundedPointForest_of_packet_le D hj z hz degree cap hcap
    fresh hdegree majorana offset hlocal (Nat.le_succ _) q c hc

end TiltedIsing.Impl.Reference.GMT17Printed
