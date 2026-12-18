-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryPointForest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedFinitePoints
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointIndex
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchorRepin
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnarySplit
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnarySplit
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredForest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import Mathlib.Tactic

/-! # The inherited unary fast forest on its original prepared word -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

/-- The complete signed fast selection at a physical anchor. All
original stencil occurrences and the test order are retained. -/
@[expose] noncomputable def printedPreparedUnaryFastStencil {l d k : ℕ}
    (D : InfraredShellData) (j : ℕ) (z : ℂ)
    (q : Probe l (2 * (d + 1))) (F : Fin (2 * (k + 1)) → PlaneField)
    (t : Position) : ℂ :=
  let degree : Fin 1 → ℕ := fun _ => k
  let G (b : PlaneSlot degree) := F b.2
  ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree, ∑ α : PlaneSlot degree → Fin 4,
    preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α G *
      ∏ i, preparedParentRestoredCellFieldTest D q t i
        (preparedParentChargeComponent (α (e i)) (G (e i)))

/-- Resolve the original prepared stencil and restore the common physical
anchor on every point of the same signed unary fast forest. -/
theorem printedPreparedUnaryFastStencil_sum_support {l d k : ℕ}
    (D : InfraredShellData) (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1) (hl : 1 ≤ l)
    (q : Probe l (2 * (d + 1))) (F : Fin (2 * (k + 1)) → PlaneField)
    (t : Position) :
    printedPreparedUnaryFastStencil D j z q F t =
      ∑ u : ∀ i, {v : Leg // v ∈ (F i).support},
        (∏ i, F i (u i).val) * printedPreparedUnaryFastStencil D j z q
          (fun i => printedFieldTranslate t (planeFieldAt (u i).val)) 0 := by
  let degree : Fin 1 → ℕ := fun _ => k
  let L := preparedParentRestoredCellFieldTest D q 0
  let X := PlaneSlot degree
  let R := Fin (2 * (d + 1)) ↪ X
  let A (e : R) : PlaneWickDatum 1 d := ⟨degree, e, fun _ => (0, 0)⟩
  let M : MultilinearMap ℂ (fun _ : X => PlaneField) ℂ :=
    ∑ e : R, anchoredSelection (A e) (chartNativeFourierLine j z) L
  have hM (H : Fin (2 * (k + 1)) → PlaneField) :
      M (fun (b : X) => H b.2) = printedPreparedUnaryFastStencil D j z q H 0 := by
    simp only [M, _root_.sum_apply, L, printedPreparedUnaryFastStencil, anchoredSelection_chargeSum (j := j) _ z hz]
    rfl
  have hrepin : printedPreparedUnaryFastStencil D j z q F t =
      M (fun (b : X) => printedFieldTranslate t (F b.2)) := by
    rw [hM (fun i => printedFieldTranslate t (F i))]
    unfold printedPreparedUnaryFastStencil
    refine Finset.sum_congr rfl fun e _ => ?_
    exact printedPreparedBranch_chargeSelection_repin (j := j) D hl z hz (A e) (fun b => F b.2) q t
  let g (b : X) (u : {v // v ∈ (F b.2).support}) :=
    F b.2 u.val • printedFieldTranslate t (planeFieldAt u.val)
  have hg (b : X) : (∑ v, g b v) = printedFieldTranslate t (F b.2) := by
    simp only [g, ← map_smul, ← map_sum]
    rw [pointField_sum_support]
  have H := M.map_sum g
  simp only [hg, g, M.map_smul_univ, smul_eq_mul] at H
  rw [hrepin, H]
  let E : X ≃ Fin (2 * (k + 1)) :=
    ⟨Sigma.snd, fun i => ⟨0, i⟩, fun ⟨b, i⟩ => by have hb := Fin.eq_zero b; cases hb; rfl,
      fun _ => rfl⟩
  let e := Equiv.piCongrLeft' (fun i : X => {v : Leg // v ∈ (F i.2).support}) E
  refine Fintype.sum_equiv e _ _ fun u => ?_
  have hu (i : X) : e u i.2 = u i := by
    obtain ⟨b, i⟩ := i
    have hb := Fin.eq_zero b
    cases hb
    rfl
  have hp : (∏ i : X, F i.2 (u i).val) = ∏ v, F v (e u v).val := by
    calc
      _ = ∏ i : X, F i.2 (e u i.2).val :=
        Finset.prod_congr rfl fun i _ => congrArg (fun p => F i.2 p.val) (hu i).symm
      _ = _ := E.prod_comp (fun v => F v (e u v).val)
  rw [hp, ← hM]
  congr 1
  apply congrArg (fun H : X → PlaneField => M H)
  funext i
  rw [hu]

/-- After removing the all-slow carry, the signed placed unary
forest has exactly the original prepared point expansion. -/
theorem printedPreparedUnaryFastAnchor_eq_pointRows {l d : ℕ}
    (D : InfraredShellData) (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (W : TreeWords) (hl : 1 ≤ l) (q : Probe l (2 * (d + 1))) (t : Position) :
    (∑ γ : Fin (2 * (d + 1)) → Fin 4,
      (preparedParentSignedForestAnchor (s := 0) j z (fun _ => W)
        (preparedParentChargeProbe q γ) t - W.anchorTest (preparedParentChargeProbe q γ) t)) =
      ∑ u : TreeWordPointIndex W, u.coefficient *
        printedPreparedUnaryFastStencil D j (z : ℂ) q
          (fun i => printedFieldTranslate t (planeFieldAt (u.2 i).val)) 0 := by
  classical
  let I := Fin (2 * (d + 1)) → Fin 4
  let prep (γ : I) := preparedParentChargeProbe q γ
  let M (i : Fin W.length) := W.get i
  let degree (i : Fin W.length) : Fin 1 → ℕ := fun _ => (M i).1
  let field (i : Fin W.length) (b : PlaneSlot (degree i)) := (M i).2.field b.2
  let A (i : Fin W.length) (e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree i)) : PlaneWickDatum 1 d :=
    ⟨degree i, e, fun _ => (0, 0)⟩
  let H (i : Fin W.length) (γ : I) :=
    (M i).2.weight * ∑ α : PlaneSlot (degree i) → Fin 4,
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree i),
        preparedParentChargeFastWeight (A i e) j z α (field i) *
          preparedParentOrderedAnchorTest (prep γ)
            (fun k => preparedParentChargeComponent (α (e k)) (field i (e k))) t
  have he (γ : I) : preparedParentSignedForestAnchor (s := 0) j z (fun _ => W) (prep γ) t
      - W.anchorTest (prep γ) t = ∑ i, H i γ := by
    unfold preparedParentSignedForestAnchor
    simp only [ite_true, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      add_sub_cancel_left]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin W.length)) _ _ fun u => ?_
    have hu : u = fun _ => u 0 := funext fun b => congrArg u (Fin.eq_zero b)
    rw [hu]
    simp only [H, A, field, degree, M]
    rw [show (∏ _ : Fin 1, (W.get (u 0)).2.weight) = (W.get (u 0)).2.weight from
      Fin.prod_univ_one _]
    rfl
  change (∑ γ : I, (preparedParentSignedForestAnchor (s := 0) j z (fun _ => W) (prep γ) t -
    W.anchorTest (prep γ) t)) = _
  simp_rw [he]
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [H, ← Finset.mul_sum]
  have hcharge (α : PlaneSlot (degree i) → Fin 4)
      (e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree i)) :=
    preparedParent_orderedAnchor_chargeSum D hl q
      (fun k => preparedParentChargeComponent (α (e k)) (field i (e k))) t
  rw [show (∑ γ : I, ∑ α : PlaneSlot (degree i) → Fin 4,
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree i),
        preparedParentChargeFastWeight (A i e) j z α (field i) *
          preparedParentOrderedAnchorTest (prep γ)
            (fun k => preparedParentChargeComponent (α (e k)) (field i (e k))) t) =
      printedPreparedUnaryFastStencil D j (z : ℂ) q (M i).2.field t by
    rw [Finset.sum_comm]
    calc
      _ = ∑ α : PlaneSlot (degree i) → Fin 4,
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree i),
            preparedParentChargeFastWeight (A i e) j z α (field i) *
              ∏ k, preparedParentRestoredCellFieldTest D q t k
                (preparedParentChargeComponent (α (e k)) (field i (e k))) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum]
        exact congrArg (_ * ·) (hcharge α e)
      _ = _ := Finset.sum_comm]
  rw [printedPreparedUnaryFastStencil_sum_support D j (z : ℂ) hz hl q _ t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [TreeWordPointIndex.coefficient, M, mul_assoc]

/-- At an inherited placement, the raw fast torus test is the absolutely
summable common-anchor series of its signed original prepared points. -/
theorem printedPreparedInheritedUnary_fast_hasSum_pointRows_onProbe
    (D : InfraredShellData) (a : ℝ) {j l : ℕ} (s : ShellHistory (j + 1))
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (p : τ.Positions j) (d : ℕ) (hl : 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let z := (s (Fin.last (j + 1))).2
    let W := preparedInheritedUnaryWords a s τ p
    HasSum (fun t : Position => ∑ u : TreeWordPointIndex W, u.coefficient *
      printedPreparedUnaryFastStencil D (j + 1) (z : ℂ) q
        (fun i => printedFieldTranslate t (planeFieldAt (u.2 i).val)) 0)
      (∑ γ : Fin (2 * (d + 1)) → Fin 4,
        torusPairing (preparedParentChargeProbe q γ)
          ((preparedInheritedUnaryFastWords a s τ p).symbol d γ)) := by
  intro z W
  let F := preparedInheritedUnaryFastWords a s τ p
  let T : ShellTree (j + 1) := .inl τ
  have H (γ : Fin (2 * (d + 1)) → Fin 4) :
      HasSum (fun t : Position =>
        preparedParentSignedForestAnchor (s := 0) (j + 1) z (fun _ => W)
          (preparedParentChargeProbe q γ) t - W.anchorTest (preparedParentChargeProbe q γ) t)
        (torusPairing (preparedParentChargeProbe q γ) (F.symbol d γ)) := by
    let Q := preparedParentChargeProbe q γ
    have HS := (preparedParentSignedForestAnchor_hasSum (s := 0) (j + 1) z (fun _ => W) Q).sub
      (W.hasSum_anchorTest Q)
    have he : preparedParentSignedForestSymbol (s := 0) (j + 1) z (fun _ => W) γ =
        fun k => W.symbol d γ k + F.symbol d γ k := by
      funext k
      have H := (T.signedForestSymbol_eq_folded a (j + 1) s hz p d γ k).trans
        (T.foldedParentSymbol_eq_words a (j + 1) s hz p d γ k)
      change preparedParentSignedForestSymbol (s := 0) (j + 1) z (fun _ => W) γ k =
        (T.words a (j + 1) s 0 p).symbol d γ k at H
      exact H.trans ((congrArg (fun X : TreeWords => X.symbol d γ k)
        (inheritedUnary_words_eq_append a s τ p)).trans (TreeWords.symbol_append_eq W F d γ k))
    change HasSum _ (torusPairing Q
      (preparedParentSignedForestSymbol (s := 0) (j + 1) z (fun _ => W) γ) -
      torusPairing Q (W.symbol d γ)) at HS
    have hadd : torusPairing Q (fun k => W.symbol d γ k + F.symbol d γ k) =
        torusPairing Q (W.symbol d γ) + torusPairing Q (F.symbol d γ) :=
      torusPairing_add_continuous (n := 2 * d + 1) Q _ _
        (W.continuous_symbol d γ) (F.continuous_symbol d γ)
    have hv :
        torusPairing Q (preparedParentSignedForestSymbol (s := 0) (j + 1) z (fun _ => W) γ) -
          torusPairing Q (W.symbol d γ) = torusPairing Q (F.symbol d γ) :=
      (congrArg (fun f => torusPairing Q f - torusPairing Q (W.symbol d γ)) he).trans
        ((congrArg (· - torusPairing Q (W.symbol d γ)) hadd).trans (add_sub_cancel_left _ _))
    exact hv ▸ HS
  exact (hasSum_sum (s := Finset.univ) fun γ _ => H γ).congr_fun
    (fun t => (printedPreparedUnaryFastAnchor_eq_pointRows D (j + 1) z hz W hl q t).symm)

/-- At an inherited placement, the raw fast torus test is the absolutely
summable common-anchor series of its signed original prepared points. -/
theorem printedPreparedInheritedUnary_fast_hasSum_pointRows
    (D : InfraredShellData) (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (p : τ.Positions j) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let z := (s (Fin.last (j + 1))).2
    let W := preparedInheritedUnaryWords a s τ p
    HasSum (fun t : Position => ∑ u : TreeWordPointIndex W, u.coefficient *
      printedPreparedUnaryFastStencil D (j + 1) (z : ℂ) q
        (fun i => printedFieldTranslate t (planeFieldAt (u.2 i).val)) 0)
      (∑ γ : Fin (2 * (d + 1)) → Fin 4,
        torusPairing (preparedParentChargeProbe q γ)
          ((preparedInheritedUnaryFastWords a s τ p).symbol d γ)) := by
  exact printedPreparedInheritedUnary_fast_hasSum_pointRows_onProbe D a s hz τ p d (by omega) q

end TiltedIsing.Impl.Reference.GMT17Printed
