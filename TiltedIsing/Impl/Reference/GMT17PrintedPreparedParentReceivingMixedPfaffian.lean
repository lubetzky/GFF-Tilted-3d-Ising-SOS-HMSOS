-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopFastColors
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDeterminant
import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import Mathlib.Tactic

/-! # The signed mixed Pfaffian row on the original child starts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- At a fixed charge resolution and fixed inherited offsets, the signed
printed Pfaffian row can be tested using even anchors at the fresh vertices.
The proof keeps the same fast-complement permutation, pair sign, external
shuffle, and input word factor throughout the two sums. -/
theorem printedPreparedFreshStarts_tsum_of_signedPfaffianRow_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : (Fin (r + 2) → Position) → ℂ) {B : ℝ}
    (hB : ∀ x, ‖c x‖ ≤ B)
    (hc : ∀ i ∈ fresh, ∀ x t, c (Function.update x i t) = c x) :
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentPhysicalCharge (charge u) (offset u + x u.1)
    let row (x : Fin (r + 2) → Position) := c x * planeExternalSign A *
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i))
    Summable (fun x => ‖row x‖) ∧
      (∑' x, row x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  classical
  intro field row
  let fast := planeInternalSlots A
  let black (u : PlaneSlot A.degree) := (charge u).val % 2 == 0
  let l := fast.filter (fun u => black u == true)
  let w := fast.filter (fun u => black u == false)
  let b (i : Fin l.length) := l.get i
  let v (i : Fin l.length) := w.get (Fin.cast hbal.symm i)
  obtain ⟨σ, hσ, _⟩ := preparedParentFastOrder_existsUnique A black
  have hsort : List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn v := by
    have hleft : l = fast.filter black := rfl
    have hright : w = fast.filter (fun a => !black a) := rfl
    have hv : List.ofFn v = w := (List.ofFn_congr hbal w.get).symm.trans (List.ofFn_get w)
    rw [show List.ofFn b = l from List.ofFn_get l, hv, hleft, hright]
    exact hσ
  have hb (i : Fin l.length) : (charge (b i)).val % 2 = 0 := by
    have he : black (b i) = true := beq_iff_eq.mp (List.mem_filter.mp (List.get_mem l i)).2
    exact beq_iff_eq.mp he
  let ε := planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization l.length
  let c' (x : Fin (r + 2) → Position) := c x * ε
  let M (x : Fin (r + 2) → Position) := Matrix.of fun i k =>
    chartChargeFourierLine j z (charge (b i)) (charge (v k))
      (offset (b i) + x (b i).1) (offset (v k) + x (v k).1)
  have hrow (x : Fin (r + 2) → Position) : row x = c' x *
      gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ v) (M x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i)) := by
    have hpair (a e : PlaneSlot A.degree) :
        planeFieldCovariance (chartNativeFourierLine j z) (field x a) (field x e) =
          chartChargeFourierLine j z (charge a) (charge e) (offset a + x a.1) (offset e + x e.1) :=
      preparedParentPhysicalCharge_pairing j z hz _ _ _ _
    have hBB (i k : Fin l.length) :
        planeFieldCovariance (chartNativeFourierLine j z) (field x (b i)) (field x (b k)) = 0 := by
      rw [hpair]
      simp [chartChargeFourierLine, hb i, hb k]
    have hM : (Matrix.of fun i k =>
        planeFieldCovariance (chartNativeFourierLine j z) (field x (b i)) (field x (v k))) = M x :=
      Matrix.ext fun i k => hpair _ _
    dsimp only [row]
    rw [preparedParent_groupedPfaffian_eq_replica_of_reorder _ Sigma.fst fast
      (field x) b v σ hsort (fun i k => preparedParentFoldedFieldCovariance_skew j z hz _ _) hBB, hM]
    simp only [c', ε, mul_assoc]
  have hc' (i : Fin (r + 2)) (hi : i ∈ fresh) (x : Fin (r + 2) → Position) (t : Position) :
      c' (Function.update x i t) = c' x := by simp only [c', hc i hi x t]
  have hB' (x : Fin (r + 2) → Position) : ‖c' x‖ ≤ B * ‖ε‖ := by
    rw [show c' x = c x * ε from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  simp_rw [hrow]
  exact printedPreparedFreshStarts_tsum_of_printedSelection_of_packet_le D hj z hz A fresh hdegree
    charge offset hbal hjl q c' hB' hc'

/-- At a fixed charge resolution and fixed inherited offsets, the signed
printed Pfaffian row can be tested using even anchors at the fresh vertices.
The proof keeps the same fast-complement permutation, pair sign, external
shuffle, and input word factor throughout the two sums. -/
theorem printedPreparedFreshStarts_tsum_of_signedPfaffianRow {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (q : Probe (j + 1) (2 * (d + 1))) (c : (Fin (r + 2) → Position) → ℂ) {B : ℝ}
    (hB : ∀ x, ‖c x‖ ≤ B)
    (hc : ∀ i ∈ fresh, ∀ x t, c (Function.update x i t) = c x) :
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentPhysicalCharge (charge u) (offset u + x u.1)
    let row (x : Fin (r + 2) → Position) := c x * planeExternalSign A *
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i))
    Summable (fun x => ‖row x‖) ∧
      (∑' x, row x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) :=
  printedPreparedFreshStarts_tsum_of_signedPfaffianRow_of_packet_le D hj z hz A fresh hdegree
    charge offset hbal (Nat.le_succ _) q c hB hc

/-- Keep the translation phases of every original Majorana occurrence in
the mixed row. The four phases at each fresh local quartic multiply to one.
The inherited vertices retain their full phase factors and all their
relative displacements when the fresh anchors are restricted. -/
theorem printedPreparedFreshStarts_tsum_of_phasedPfaffianRow_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (majorana charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hlocal : ∀ i ∈ fresh, Function.Bijective (fun k => majorana ⟨i, k⟩))
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : ℂ) :
    let weight (x : Fin (r + 2) → Position) :=
      c * ∏ i, ∏ k, fermiPhase (majorana ⟨i, k⟩) (x i)
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentPhysicalCharge (charge u) (offset u + x u.1)
    let row (x : Fin (r + 2) → Position) := weight x * planeExternalSign A *
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i))
    Summable (fun x => ‖row x‖) ∧
      (∑' x, row x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  intro weight field row
  have hB (x : Fin (r + 2) → Position) : ‖weight x‖ ≤ ‖c‖ := by
    simp [weight, norm_prod, fermiPhase, norm_positionCharacter_eq_one]
  have hphase (i : Fin (r + 2)) (hi : i ∈ fresh) (t : Position) :
      ∏ k, fermiPhase (majorana ⟨i, k⟩) t = 1 := by
    let e := Equiv.ofBijective _ (hlocal i hi)
    exact (e.prod_comp (fun γ => fermiPhase γ t)).trans (fermiPhase_product t)
  have hweight (i : Fin (r + 2)) (hi : i ∈ fresh) (x : Fin (r + 2) → Position) (t : Position) :
      weight (Function.update x i t) = weight x := by
    simp only [weight]
    apply congrArg (c * ·)
    apply Finset.prod_congr rfl
    intro k _
    by_cases he : k = i
    · subst k
      rw [hphase i hi, hphase i hi]
    · rw [Function.update_of_ne he]
  exact printedPreparedFreshStarts_tsum_of_signedPfaffianRow_of_packet_le D hj z hz A fresh hdegree
    charge offset hbal hjl q weight hB hweight

/-- Keep the translation phases of every original Majorana occurrence in
the mixed row. The four phases at each fresh local quartic multiply to one.
The inherited vertices retain their full phase factors and all their
relative displacements when the fresh anchors are restricted. -/
theorem printedPreparedFreshStarts_tsum_of_phasedPfaffianRow {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (majorana charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hlocal : ∀ i ∈ fresh, Function.Bijective (fun k => majorana ⟨i, k⟩))
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) :
    let weight (x : Fin (r + 2) → Position) :=
      c * ∏ i, ∏ k, fermiPhase (majorana ⟨i, k⟩) (x i)
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentPhysicalCharge (charge u) (offset u + x u.1)
    let row (x : Fin (r + 2) → Position) := weight x * planeExternalSign A *
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i))
    Summable (fun x => ‖row x‖) ∧
      (∑' x, row x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) :=
  printedPreparedFreshStarts_tsum_of_phasedPfaffianRow_of_packet_le D hj z hz A fresh hdegree
    majorana charge offset hlocal hbal (Nat.le_succ _) q c

/-- Apply the fresh-start count directly to the original translated
Majorana point occurrences, after resolving their charges. The scalar
coefficient of each occurrence is the same in the fast and retained
blocks, so their factors combine over the original full child slots. -/
theorem printedPreparedFreshStarts_tsum_of_translatedPointRow_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (majorana charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hlocal : ∀ i ∈ fresh, Function.Bijective (fun k => majorana ⟨i, k⟩))
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : ℂ) :
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentChargeComponent (charge u)
        (printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u)))
    let row (x : Fin (r + 2) → Position) := c * planeExternalSign A *
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i))
    Summable (fun x => ‖row x‖) ∧
      (∑' x, row x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  classical
  intro field row
  let invEntry (u : PlaneSlot A.degree) := chartMajoranaInverseEntry (majorana u) (charge u)
  let phase (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
    fermiPhase (majorana u) (x u.1)
  let c' := c * ∏ u, invEntry u
  let pureField (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
    preparedParentPhysicalCharge (charge u) (offset u + x u.1)
  let weight (x : Fin (r + 2) → Position) := c' * ∏ i, ∏ k, fermiPhase (majorana ⟨i, k⟩) (x i)
  let pureRow (x : Fin (r + 2) → Position) := weight x * planeExternalSign A *
    planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
      (planeInternalSlots A) (pureField x) *
    ∏ i, preparedParentRestoredCellFieldTest D q 0 i (pureField x (A.external i))
  have hf (x : Fin (r + 2) → Position) :
      field x = fun u => (phase x u * invEntry u) • pureField x u := by
    funext u
    dsimp only [field]
    rw [printedFieldTranslate_at, map_smul]
    simp only [preparedParentChargeComponent, planeFieldAt, Finsupp.linearCombination_single,
      smul_smul, one_mul, phase, invEntry, pureField]
  have hrow : row = pureRow := by
    funext x
    let f (u : PlaneSlot A.degree) := phase x u * invEntry u
    have hslots := ((planeSlots_perm_selected A).map f).prod_eq
    have hset : (planeSlots A.degree).toFinset = Finset.univ := by
      ext u
      simp only [List.mem_toFinset, planeSlots_mem, Finset.mem_univ]
    rw [← List.prod_toFinset f (planeSlots_nodup A.degree), hset] at hslots
    simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn] at hslots
    have hweight : c * (∏ u, f u) = weight x := by
      simp only [f, weight, c', Finset.prod_mul_distrib]
      rw [Fintype.prod_sigma (phase x)]
      dsimp only [phase]
      ring
    dsimp only [row, pureRow]
    rw [hf, groupedPfaffian_smul_slots]
    simp only [map_smul, smul_eq_mul, Finset.prod_mul_distrib]
    rw [← hweight, hslots]
    simp only [Function.comp_apply, f, Finset.prod_mul_distrib]
    ring
  rw [hrow]
  exact printedPreparedFreshStarts_tsum_of_phasedPfaffianRow_of_packet_le D hj z hz A fresh hdegree
    majorana charge offset hlocal hbal hjl q c'

/-- Apply the fresh-start count directly to the original translated
Majorana point occurrences, after resolving their charges. The scalar
coefficient of each occurrence is the same in the fast and retained
blocks, so their factors combine over the original full child slots. -/
theorem printedPreparedFreshStarts_tsum_of_translatedPointRow {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (majorana charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hlocal : ∀ i ∈ fresh, Function.Bijective (fun k => majorana ⟨i, k⟩))
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) :
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentChargeComponent (charge u)
        (printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u)))
    let row (x : Fin (r + 2) → Position) := c * planeExternalSign A *
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i (field x (A.external i))
    Summable (fun x => ‖row x‖) ∧
      (∑' x, row x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) :=
  printedPreparedFreshStarts_tsum_of_translatedPointRow_of_packet_le D hj z hz A fresh hdegree
    majorana charge offset hlocal hbal (Nat.le_succ _) q c

end TiltedIsing.Impl.Reference.GMT17Printed
