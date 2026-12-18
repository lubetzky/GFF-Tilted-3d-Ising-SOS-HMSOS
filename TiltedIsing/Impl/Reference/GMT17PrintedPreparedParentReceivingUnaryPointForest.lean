-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryChargeRows
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryPfaffian
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import Mathlib.Tactic

/-! # The inherited unary fibre at its original point placements -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem unarySlots_length (k : ℕ) :
    (planeSlots (fun _ : Fin 1 => k)).length = 2 * (k + 1) := by
  have H := congrArg List.length (oneContourIndex_slots k)
  simpa only [List.length_map, List.length_finRange] using H

private theorem unarySlots_get_snd (k : ℕ)
    (i : Fin (planeSlots (fun _ : Fin 1 => k)).length) :
    ((planeSlots (fun _ : Fin 1 => k)).get i).2 = Fin.cast (unarySlots_length k) i := by
  have h := oneContourIndex_slots k
  change (planeSlots (fun _ : Fin 1 => k)).map (oneContourIndex k) = List.finRange (2 * (k + 1)) at h
  have hi : i.val < (List.finRange (2 * (k + 1))).length := by
    rw [List.length_finRange, ← unarySlots_length k]
    exact i.isLt
  have hi' : i.val < ((planeSlots (fun _ : Fin 1 => k)).map (oneContourIndex k)).length := by
    rwa [h]
  have he := congrArg (fun L : List (Fin (2 * (k + 1))) => L[i.val]?) h
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at he
  apply Fin.ext
  simpa only [oneContourIndex, List.getElem_map, List.getElem_finRange, List.get_eq_getElem,
    Fin.val_cast, Equiv.coe_fn_mk] using congrArg Fin.val (Option.some.inj he)

private theorem groupedUnary_eq_pfaffian {ι : Type*} (g : Leg → Leg → ℂ) (a : ι → Fin 1)
    (fast : List ι) (F : ι → PlaneField) :
    planeGroupedConnectedPfaffian g a fast F =
      planePfaffian (fun u v => planeFieldCovariance g (F u) (F v)) fast.length fast := by
  classical
  let P : Finpartition (Finset.univ : Finset (Fin 1)) := Finpartition.indiscrete (by simp)
  have h : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) = {P} := by
    ext Q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact finOne_partition_eq Q
  have hp (i : Fin 1) : P.part i = Finset.univ := indiscrete_part Finset.univ_nonempty.ne_empty i
  have hc : P.parts.card = 1 := by simp [P, Finpartition.indiscrete]
  unfold planeGroupedConnectedPfaffian
  rw [h, Finset.sum_singleton, hc]
  simp only [hp, ite_true, Nat.reduceSub, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]

/-- At positive fast valence, the unary chart point fibre sums the
signed printed fast weight at the original stencil points and physical
anchors. The two fast factorials are consumed by the fast orbit, and the
outgoing ordered packet factorial is still outside this formula. -/
theorem printedPreparedUnaryPointFibre_hasSum_signedPointForest_onProbe {j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (τ : ShellTree j) {m : ℕ} (hm : 0 < m) (d : ℕ) (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let k := m + d
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * k + 1) × Position
    let degree : Fin 1 → ℕ := fun _ => k
    let F (p : P) (i : PlaneSlot degree) :=
      printedFieldTranslate p.2 (planeFieldAt (branchPointLeg p.1.val (Fin.cast p.1.property.symm i.2)))
    HasSum (fun p : P => p.1.val.2.coefficient *
      ∑ e : Fin N ↪ PlaneSlot degree, ∑ α : PlaneSlot degree → Fin 4,
        preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ (j + 1) (KernelChart.z h) α (F p) *
          ∏ i, preparedParentRestoredCellFieldTest D q 0 i
            (preparedParentChargeComponent (α (e i)) (F p (e i))))
      ((pairNormalization m / (m.factorial : ℂ)^2) * printedPreparedUnaryPointFibre D a s w z h τ m d q) := by
  intro N k P degree F
  let M := 2 * (k + 1)
  let hN : m + m + N = M := by dsimp only [M, k, N]; omega
  let e := finCongr hN
  let α (β : Fin (m + m) → Fin 4) := Fin.append β q.color ∘ e.symm
  let b (i : Fin m) := e (Fin.castAdd N (Fin.castAdd m i))
  let v (i : Fin m) := e (Fin.castAdd N (Fin.natAdd m i))
  let r (i : Fin N) := e (Fin.natAdd (m + m) i)
  let B (β : Fin (m + m) → Fin 4) :=
    (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
      (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1)
  let leg (p : P) (i : Fin M) := branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
  let G (p : P) (i : Fin M) := printedFieldTranslate p.2 (planeFieldAt (leg p i))
  let row (β : Fin (m + m) → Fin 4) (π : Equiv.Perm (Fin M)) (p : P) :=
    (Matrix.of fun i l : Fin m =>
      preparedParentSampledFastEntry D h (α β (b i)) (α β (v l))
        (G p (π.symm (b i))) (G p (π.symm (v l)))).det *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α β (r i)) (G p (π.symm (r i))))
  let f (β : Fin (m + m) → Fin 4) (π : Equiv.Perm (Fin M)) (p : P) :=
    if B β then p.1.val.2.coefficient * row β π p else 0
  have hb (β) (i : Fin m) : α β (b i) = β (Fin.castAdd m i) := by
    simpa only [α, b, Function.comp_apply, Equiv.symm_apply_apply] using
      Fin.append_left β q.color (Fin.castAdd m i)
  have hw (β) (i : Fin m) : α β (v i) = β (Fin.natAdd m i) := by
    simpa only [α, v, Function.comp_apply, Equiv.symm_apply_apply] using
      Fin.append_left β q.color (Fin.natAdd m i)
  have hr (β) (i : Fin N) : α β (r i) = q.color i := by
    simp only [α, r, Function.comp_apply, Equiv.symm_apply_apply, Fin.append_right]
  have hs (β : Fin (m + m) → Fin 4) (π : Equiv.Perm (Fin M)) : Summable (f β π) := by
    by_cases hB : B β
    · let test (p : P) (x : Fin M → Position) :=
        printedPreparedUnarySampledPositionTest D h (α β) b v r q x *
          printedPreparedUnpinnedPointRow D (j + 1) (leg p)
            (α β ∘ π) p.1.val.2.coefficient p.2 (x ∘ π)
      have hsum := (printedPreparedSampledUnary_jointPoint_summable (n := 2 * k + 1)
        D a s hZ hD w z h hz τ (α β ∘ π) (π.symm ∘ b) (π.symm ∘ v) (π.symm ∘ r)
        (fun i => by simp only [Function.comp_apply, Equiv.apply_symm_apply, hb]; exact hB.1 i)
        (fun i => by simp only [Function.comp_apply, Equiv.apply_symm_apply, hw]; exact hB.2 i)
        hjl q).1
      let E := (Equiv.refl P).prodCongr (jetOccurrencePermute (A := Position) π)
      have htest : Summable (fun u : P × (Fin M → Position) => test u.1 u.2) := by
        apply (hsum.comp_injective E.injective).congr
        intro u
        have htest :
            printedPreparedUnarySampledPositionTest D h (α β ∘ π) (π.symm ∘ b) (π.symm ∘ v)
              (π.symm ∘ r) q (u.2 ∘ π) =
            printedPreparedUnarySampledPositionTest D h (α β) b v r q u.2 := by
          simp only [printedPreparedUnarySampledPositionTest, Function.comp_apply, Equiv.apply_symm_apply]
        exact congrArg (fun a : ℂ => a * _) htest
      have hp (p : P) : HasSum (test p) (f β π p) := by
        have H := printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint_of_degree_onProbe D h hz hjl q
          (show m + m + (2 * d + 1 + 1) = (2 * k + 1) + 1 by dsimp only [k]; omega)
          (leg p) (α β) π p.1.val.2.coefficient p.2
          (fun i => by change (α β (b i)).val % 2 = 0; rw [hb]; exact hB.1 i)
          (fun i => by change (α β (v i)).val % 2 = 1; rw [hw]; exact hB.2 i)
        rw [show f β π p = p.1.val.2.coefficient * row β π p from ite_eq_left hB]
        exact H
      exact (htest.hasSum.prod_fiberwise hp).summable
    · simp [f, hB]
  have hPoint : printedPreparedUnaryPointFibre D a s w z h τ m d q =
      ∑' p : P, ∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) *
        ∑ β : Fin (m + m) → Fin 4, f β π p := by
    have H := printedPreparedUnaryPointFibre_eq_directedPoints_onProbe D a s w z h hz τ m d hjl q
    rw [H]
    calc
      _ = ∑ β : Fin (m + m) → Fin 4, ∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) *
          ∑' p : P, f β π p := by
        apply Finset.sum_congr rfl
        intro β _
        change (if B β then ∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) *
          ∑' p : P, p.1.val.2.coefficient * row β π p else 0) = _
        by_cases hB : B β
        · simp only [f, ite_eq_left hB]
        · simp only [f, ite_eq_right hB, tsum_zero, mul_zero, Finset.sum_const_zero]
      _ = ∑ β : Fin (m + m) → Fin 4, ∑' p : P, ∑ π : Equiv.Perm (Fin M),
          (π.sign : ℂ) * f β π p := by
        apply Finset.sum_congr rfl
        intro β _
        rw [Summable.tsum_finsetSum (fun π _ => (hs β π).mul_left _)]
        simp only [tsum_mul_left]
      _ = ∑' p : P, ∑ β : Fin (m + m) → Fin 4, ∑ π : Equiv.Perm (Fin M),
          (π.sign : ℂ) * f β π p :=
        (Summable.tsum_finsetSum (fun β _ =>
          (hasSum_sum (s := Finset.univ) fun π _ => (hs β π).hasSum.mul_left (π.sign : ℂ)).summable)).symm
      _ = _ := by
        apply tsum_congr
        intro p
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
  let rows (p : P) := ∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) * ∑ β, f β π p
  have hsRows : Summable rows := by
    simp only [rows, Finset.mul_sum]
    exact (hasSum_sum (s := Finset.univ) fun π : Equiv.Perm (Fin M) => fun _ =>
      hasSum_sum (s := Finset.univ) fun β _ => (hs β π).hasSum.mul_left (π.sign : ℂ)).summable
  rw [hPoint]
  refine (hsRows.hasSum.mul_left (pairNormalization m / (m.factorial : ℂ)^2)).congr_fun fun p => ?_
  dsimp only [rows]
  let hl : (planeSlots degree).length = m + m + N := (unarySlots_length k).trans hN.symm
  let Y (i : Fin (m + m + N)) := (planeSlots degree).get (Fin.cast hl.symm i)
  let A := (finCongr hN).permCongr
  have hY (i : Fin (m + m + N)) : (Y i).2 = e i := unarySlots_get_snd k _
  have hF (i : Fin (m + m + N)) : F p (Y i) = G p (e i) := by simp only [F, G, leg, hY]
  have HH := printedPreparedUnary_directedChargeSum_eq_pfaffianSelection_onProbe D h hz (by omega) q degree hl (F p)
  -- Reindex the signed input order by inversion and the valence cast.
  let E := (Equiv.inv (Equiv.Perm (Fin (m + m + N)))).trans A
  have hE (π : Equiv.Perm (Fin (m + m + N))) (i : Fin (m + m + N)) :
      (E π).symm (e i) = e (π i) := by
    change e (π (e.symm (e i))) = _
    rw [Equiv.symm_apply_apply]
  have hsign (π : Equiv.Perm (Fin (m + m + N))) : (E π).sign = π.sign := by
    change (A π⁻¹).sign = π.sign
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_inv]
  let J (π : Equiv.Perm (Fin (m + m + N))) (β : Fin (m + m) → Fin 4) :=
    if B β then
      (Matrix.of fun i l : Fin m => preparedParentSampledFastEntry D h
        (β (Fin.castAdd m i)) (β (Fin.natAdd m l))
        (F p (Y (π (Fin.castAdd N (Fin.castAdd m i)))))
        (F p (Y (π (Fin.castAdd N (Fin.natAdd m l)))))).det *
          ∏ i, preparedParentRestoredCellFieldTest D q 0 i
            (preparedParentChargeComponent (q.color i)
              (F p (Y (π (Fin.natAdd (m + m) i)))))
    else 0
  have hf (π : Equiv.Perm (Fin (m + m + N))) (β : Fin (m + m) → Fin 4) :
      f β (E π) p = p.1.val.2.coefficient * J π β := by
    simp only [f, row, hb, hw, hr, b, v, r, hE, ← hF, J, mul_ite, mul_zero]
  have hsum : (∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) * ∑ β, f β π p) =
      p.1.val.2.coefficient * ∑ π : Equiv.Perm (Fin (m + m + N)), (π.sign : ℂ) * ∑ β, J π β := by
    rw [← E.sum_comp (fun π : Equiv.Perm (Fin M) => (π.sign : ℂ) * ∑ β, f β π p),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [hsign, hf, ← Finset.mul_sum, mul_left_comm (π.sign : ℂ)]
  change (pairNormalization m / (m.factorial : ℂ)^2) *
    (∑ π : Equiv.Perm (Fin (m + m + N)), (π.sign : ℂ) * ∑ β, J π β) = _ at HH
  rw [hsum, mul_left_comm _ p.1.val.2.coefficient, HH]
  congr 1
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun c _ => ?_
  let D' : PlaneWickDatum 1 d := ⟨degree, R, fun _ => (0, 0)⟩
  have hLength := barePrinted_slotLength D'
  have hfast : (planeInternalSlots D').length = m + m := by
    change (planeSlots degree).length = _ at hLength
    rw [hl] at hLength
    dsimp only [N] at hLength
    omega
  have hne : (planeInternalSlots D').isEmpty = false := by
    cases H : planeInternalSlots D' with
    | nil =>
      simp [H] at hfast
      omega
    | cons i is => rfl
  rw [preparedParentChargeFastWeight_eq_pfaffian D' _ _ hz, hne]
  simp only [Bool.false_eq_true, ↓reduceIte, groupedUnary_eq_pfaffian]
  rfl

/-- At positive fast valence, the unary chart point fibre sums the
signed printed fast weight at the original stencil points and physical
anchors. The two fast factorials are consumed by the fast orbit, and the
outgoing ordered packet factorial is still outside this formula. -/
theorem printedPreparedUnaryPointFibre_hasSum_signedPointForest {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (τ : ShellTree j) {m : ℕ} (hm : 0 < m) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let k := m + d
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * k + 1) × Position
    let degree : Fin 1 → ℕ := fun _ => k
    let F (p : P) (i : PlaneSlot degree) :=
      printedFieldTranslate p.2 (planeFieldAt (branchPointLeg p.1.val (Fin.cast p.1.property.symm i.2)))
    HasSum (fun p : P => p.1.val.2.coefficient *
      ∑ e : Fin N ↪ PlaneSlot degree, ∑ α : PlaneSlot degree → Fin 4,
        preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ (j + 1) (KernelChart.z h) α (F p) *
          ∏ i, preparedParentRestoredCellFieldTest D q 0 i
            (preparedParentChargeComponent (α (e i)) (F p (e i))))
      ((pairNormalization m / (m.factorial : ℂ)^2) * printedPreparedUnaryPointFibre D a s w z h τ m d q) := by
  exact printedPreparedUnaryPointFibre_hasSum_signedPointForest_onProbe D a s hZ hD w z h hz τ hm d (by omega) q

end TiltedIsing.Impl.Reference.GMT17Printed
