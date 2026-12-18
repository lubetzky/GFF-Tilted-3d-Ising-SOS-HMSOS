-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBlockSwap
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopKineticPermutation
import Mathlib.Tactic

/-! # Signed shell-zero branch coefficients at physical placements -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The canonical mask, in the original slot coordinates of the bare children. -/
@[expose] def PrintedPreparedBareBranchSector.originalBlack {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d)
    (b : PlaneSlot (fun i => (children i).degree)) : Bool :=
  S.val.color b.1 (Fin.cast (by simp only [S.property.1, Nat.mul_add, Nat.mul_one]) b.2)

/-- Matching the parity of each original occurrence is the only complete
mask which can contribute at a physical placement. -/
theorem PrintedPreparedBareBranchSector.maskedSiteProduct {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d)
    (x : PlaneSlot (fun i => (children i).degree) → Position)
    (α : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4) :
    let A := S.val
    let E := printedPreparedBareBranchSlots S
    let P := ∏ j, chartConstantSiteVector (x (E.symm j)) (α j)
    (if ∀ i, A.mask i (fun j => (α ((A.family.words i).get j), JetMultiIndex.zero))
      then P else 0) =
      if ∀ b, S.originalBlack b = (chartSiteParity (x b) == 0) then P else 0 := by
  classical
  intro A E P
  by_cases hP : P = 0
  · simp [hP]
  have hp (b : PlaneSlot (fun i => (children i).degree)) :
      chartSiteParity (x b) = ((α (E b)).val % 2 : ℕ) := by
    by_contra h
    apply hP
    refine Finset.prod_eq_zero (Finset.mem_univ (E b)) ?_
    rw [Equiv.symm_apply_apply, chartConstantSiteVector, ite_eq_right h]
  have hlen (i : Fin r) : (A.family.words i).length = 2 * ((children i).degree + 1) := by
    simp only [A, S.val.length, S.property.1, Nat.mul_add, Nat.mul_one]
  have h (i : Fin r) (j : Fin ((A.family.words i).length)) :
      let b : PlaneSlot (fun i => (children i).degree) :=
        ⟨i, Fin.cast (hlen i) j⟩
      (((α ((A.family.words i).get j)).val % 2 = 0) ↔
        A.color i (Fin.cast (A.length i) j) = true) ↔
        S.originalBlack b = (chartSiteParity (x b) == 0) := by
    intro b
    have hE : E b = (A.family.words i).get j := by
      change (A.family.words i).get (Fin.cast (hlen i).symm (Fin.cast (hlen i) j)) = _
      rw [Fin.cast_cast, Fin.cast_eq_self]
    let hd := (hlen i).symm.trans (A.length i)
    have hB : S.originalBlack b = A.color i (Fin.cast (A.length i) j) := by
      change A.color i (Fin.cast hd (Fin.cast (hlen i) j)) = _
      rw [Fin.cast_cast]
    have hp' := hp b
    rw [hE] at hp'
    have hzero : chartSiteParity (x b) = 0 ↔ (α ((A.family.words i).get j)).val % 2 = 0 := by
      rw [hp', Int.natCast_eq_zero]
    rw [← hB, ← hzero]
    by_cases hz : chartSiteParity (x b) = 0
    · have hv : (chartSiteParity (x b) == 0) = true := beq_iff_eq.mpr hz
      rw [hv]
      simp only [hz, true_iff]
    · have hv : (chartSiteParity (x b) == 0) = false := by
        cases h' : (chartSiteParity (x b) == 0)
        · rfl
        · exact (hz (beq_iff_eq.mp h')).elim
      rw [hv]
      cases S.originalBlack b <;> simp only [hz, Bool.false_eq_true, Bool.true_eq_false,
        false_iff, not_true_eq_false]
  have hm : (∀ i, A.mask i (fun j => (α ((A.family.words i).get j), JetMultiIndex.zero))) ↔
      (∀ b, S.originalBlack b = (chartSiteParity (x b) == 0)) := by
    constructor
    · intro H b
      rcases b with ⟨i, j⟩
      let j' : Fin (A.family.words i).length :=
        Fin.cast (hlen i).symm j
      have hh := (h i j').mp (H i j')
      dsimp only [j'] at hh
      rw [Fin.cast_cast, Fin.cast_eq_self] at hh
      exact hh
    · intro H i j
      exact (h i j).mpr (H _)
  exact ite_congr (propext hm) (fun _ => rfl) (fun _ => rfl)

/-- The ordered retained packet can be evaluated at the physical slot after
multiplication by the site coefficient, which imposes the checkerboard parity. -/
theorem printedPreparedBareBranch_retainedPacket (D : InfraredShellData)
    {n : ℕ} (q : Probe 1 n) (i : Fin n) (x : Position) :
    chartConstantSiteVector x (q.color i) *
      (preparedParentCellProbe D q).jetValue i (q.color i, JetMultiIndex.zero) (chartSiteCell x) =
    chartConstantSiteVector x (q.color i) *
      packetAt (q.packet i) (x - chartCellSite (q.color i) 0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact retained_packet_mul_weight D q i x

/-- The unmasked complete charge row collapses to the physical connected
determinant and the retained packet product. The permutation acts on the
packet indices while the ordered fast blocks retain their original owners. -/
theorem printedPreparedBareBranch_chargeSum_at_placement (D : InfraredShellData)
    {V : Type*} [Fintype V] [LinearOrder V] {m n N : ℕ}
    (B W : Fin m → V) (q : Probe 1 n)
    (π : Fin N → Fin n) (x : Fin (m + m + N) → Position) :
    let xB (i : Fin m) := x (Fin.castAdd N (Fin.castAdd m i))
    let xW (i : Fin m) := x (Fin.castAdd N (Fin.natAdd m i))
    let xR (i : Fin N) := x (Fin.natAdd (m + m) i)
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    (∑ b : Fin (m + m) → Fin 4,
      let α := Fin.append b (q.color ∘ π)
      let v : Fin (m + m) → JetLeg × Position :=
        fun j => chartZeroJetSite (b j) (chartSiteCell (x (Fin.castAdd N j)))
      (∏ j, chartConstantSiteVector (x j) (α j)) *
        gaussianReplicaConnectedMoment B W (jetKernelOneStepCovariance g v) *
        ∏ j, (preparedParentCellProbe D q).jetValue (π j)
          (q.color (π j), JetMultiIndex.zero) (chartSiteCell (xR j))) =
      gaussianReplicaConnectedMoment B W (Matrix.of fun i j =>
        if chartSiteParity (xB i) = 0 ∧ chartSiteParity (xW j) = 1
        then planeTopPhysicalLine (xB i - xW j) else 0) *
      ∏ j, chartConstantSiteVector (xR j) (q.color (π j)) *
        packetAt (q.packet (π j)) (xR j - chartCellSite (q.color (π j)) 0) := by
  intro xB xW xR g
  let R := ∏ j, chartConstantSiteVector (xR j) (q.color (π j)) *
    packetAt (q.packet (π j)) (xR j - chartCellSite (q.color (π j)) 0)
  let F (α β : Fin m → Fin 4) :=
    Matrix.of fun i j => chartConstantSiteVector (xB i) (α i) * chartConstantSiteVector (xW j) (β j) *
      g (chartZeroJetSite (α i) (chartSiteCell (xB i))) (chartZeroJetSite (β j) (chartSiteCell (xW j)))
  let E := (Equiv.arrowCongr (finSumFinEquiv : Fin m ⊕ Fin m ≃ _) (Equiv.refl (Fin 4))).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin 4))
  have hB (b : Fin (m + m) → Fin 4) (i : Fin m) : (E b).1 i = b (Fin.castAdd m i) := rfl
  have hW (b : Fin (m + m) → Fin 4) (i : Fin m) : (E b).2 i = b (Fin.natAdd m i) := rfl
  have hR :
      (∏ j, chartConstantSiteVector (xR j) (q.color (π j))) *
        (∏ j, (preparedParentCellProbe D q).jetValue (π j)
          (q.color (π j), JetMultiIndex.zero) (chartSiteCell (xR j))) = R := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => printedPreparedBareBranch_retainedPacket D q (π j) (xR j)
  have hscale (α β : Fin m → Fin 4) :
      gaussianReplicaConnectedMoment B W (F α β) =
        ((∏ i, chartConstantSiteVector (xB i) (α i)) *
          ∏ i, chartConstantSiteVector (xW i) (β i)) *
        gaussianReplicaConnectedMoment B W (Matrix.of fun i j =>
          g (chartZeroJetSite (α i) (chartSiteCell (xB i)))
            (chartZeroJetSite (β j) (chartSiteCell (xW j)))) := by
    unfold gaussianReplicaConnectedMoment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    let M := Matrix.of fun i j =>
      g (chartZeroJetSite (α i) (chartSiteCell (xB i)))
        (chartZeroJetSite (β j) (chartSiteCell (xW j)))
    let bscale (i : Fin m) := chartConstantSiteVector (xB i) (α i)
    let wscale (j : Fin m) := chartConstantSiteVector (xW j) (β j)
    let A := Matrix.of fun i j => bscale i * gaussianReplicaMatrix P B W M i j
    have hM : gaussianReplicaMatrix P B W (F α β) =
        Matrix.of fun i j => wscale j * A i j := by
      ext i j
      by_cases h : P (B i) (W j) <;>
        simp [gaussianReplicaMatrix, F, M, A, bscale, wscale, h, mul_left_comm, mul_assoc]
    change _ = _ * (wickPartitionCoefficient P : ℝ) • (gaussianReplicaMatrix P B W M).det
    rw [hM, Matrix.det_mul_row, show A.det = (∏ i, bscale i) *
      (gaussianReplicaMatrix P B W M).det from Matrix.det_mul_column _ _]
    simp only [Complex.real_smul]
    ring
  calc
    _ = ∑ b : Fin (m + m) → Fin 4, gaussianReplicaConnectedMoment B W (F (E b).1 (E b).2) * R := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.prod_univ_add (a := m + m) (b := N), Fin.append_left, Fin.append_right,
        Function.comp_apply]
      rw [Fin.prod_univ_add (a := m) (b := m), hscale]
      simp only [hB, hW]
      let M := Matrix.of fun i j =>
        g (chartZeroJetSite (b (Fin.castAdd m i)) (chartSiteCell (xB i)))
          (chartZeroJetSite (b (Fin.natAdd m j)) (chartSiteCell (xW j)))
      change (((∏ i, chartConstantSiteVector (xB i) (b (Fin.castAdd m i))) *
          ∏ i, chartConstantSiteVector (xW i) (b (Fin.natAdd m i))) *
          ∏ i, chartConstantSiteVector (xR i) (q.color (π i))) *
        gaussianReplicaConnectedMoment B W M * _ = ((_ * _) * _) * R
      rw [← hR]
      ring
    _ = (∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
          gaussianReplicaConnectedMoment B W (F α β)) * R := by
      rw [← Finset.sum_mul]
      apply congrArg (· * R)
      exact (E.sum_comp (fun p => gaussianReplicaConnectedMoment B W (F p.1 p.2))).trans
        (Fintype.sum_prod_type (fun p => gaussianReplicaConnectedMoment B W (F p.1 p.2)))
    _ = _ := by
      rw [printedPreparedBareBranch_chargeReplica_at_placement D B W xB xW]

/-- External slots in the chart's alternating average, restored to the
ordered packets and the original bare contour coordinates. -/
@[expose] noncomputable def PrintedPreparedBareBranchSector.retainedEmbedding {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d)
    (π : Equiv.Perm (Fin S.val.external)) :
    Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree) :=
  ((finCongr (by rw [S.property.2, Nat.mul_add, Nat.mul_one])).trans π.symm).toEmbedding.trans
    ((Fin.natAddEmb (S.val.pairs + S.val.pairs)).trans (printedPreparedBareBranchSlots S).symm.toEmbedding)

/-- The exterior permutation orders the selected original occurrences
without changing their retained subset. -/
theorem PrintedPreparedBareBranchSector.mem_retainedEmbedding {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d)
    (π : Equiv.Perm (Fin S.val.external))
    (i : Fin r) (j : Fin (2 * ((children i).degree + 1))) :
    let h : 2 * ((children i).degree + 1) = S.val.degree i + 2 := by
      simp only [S.property.1, Nat.mul_add, Nat.mul_one]
    (⟨i, j⟩ : PlaneSlot (fun i => (children i).degree)) ∈ Set.range (S.retainedEmbedding π) ↔
      Fin.cast h j ∈ (S.val.selection i).val := by
  intro h
  have hS := S.retained_iff_slot i j
  change Fin.cast h j ∈ (S.val.selection i).val ↔
    S.val.pairs + S.val.pairs ≤ (printedPreparedBareBranchSlots S ⟨i, j⟩).val at hS
  rw [hS]
  let E := printedPreparedBareBranchSlots S
  let a := S.val.pairs + S.val.pairs
  let N := S.val.external
  let c : Fin (2 * (d + 1)) ≃ Fin N := finCongr (by
    change 2 * (d + 1) = S.val.external
    rw [S.property.2, Nat.mul_add, Nat.mul_one])
  let p := E ⟨i, j⟩
  have hR (l : Fin (2 * (d + 1))) :
      S.retainedEmbedding π l = E.symm (Fin.natAdd a (π.symm (c l))) := rfl
  constructor
  · rintro ⟨l, hl⟩
    rw [hR] at hl
    have hEq : Fin.natAdd a (π.symm (c l)) = p :=
      (E.apply_symm_apply _).symm.trans (congrArg E hl)
    change a ≤ p.val
    rw [← hEq, Fin.val_natAdd]
    omega
  · intro ha
    change a ≤ p.val at ha
    let l : Fin N := ⟨p.val - a, by have h' := p.isLt; omega⟩
    have hp : Fin.natAdd a l = p := Fin.ext (Nat.add_sub_of_le ha)
    refine ⟨c.symm (π l), ?_⟩
    rw [hR, Equiv.apply_symm_apply, Equiv.symm_apply_apply, hp, Equiv.symm_apply_apply]

/-- On a sector with fixed degrees, the complete physical mask and the
selected original occurrences determine the canonical datum. -/
theorem PrintedPreparedBareBranchSector.eq_of_originalBlack_and_retained {r d : ℕ}
    {children : Fin r → BareEndpoint} (S T : PrintedPreparedBareBranchSector children d)
    (hc : S.originalBlack = T.originalBlack)
    (hR : ∀ i (j : Fin (2 * ((children i).degree + 1))),
      let hS : 2 * ((children i).degree + 1) = S.val.degree i + 2 := by
        simp only [S.property.1, Nat.mul_add, Nat.mul_one]
      let hT : 2 * ((children i).degree + 1) = T.val.degree i + 2 := by
        simp only [T.property.1, Nat.mul_add, Nat.mul_one]
      Fin.cast hS j ∈ (S.val.selection i).val ↔ Fin.cast hT j ∈ (T.val.selection i).val) :
    S = T := by
  apply Subtype.ext
  have he : S.val.degree = T.val.degree := S.property.1.trans T.property.1.symm
  obtain ⟨⟨hS, s, sr, ss, sc, sb, sn, se⟩, hs, hNS⟩ := S
  obtain ⟨⟨hT, t, tr, ts, tc, tb, tn, te⟩, ht, hNT⟩ := T
  change s = t at he
  subst t
  let hlen (i : Fin r) : 2 * ((children i).degree + 1) = s i + 2 := by
    have h := congrFun (show s = (fun i => 2 * (children i).degree) from hs) i
    rw [h, Nat.mul_add, Nat.mul_one]
  have hsets (i : Fin r) : (ss i).val = (ts i).val := by
    ext j
    have hj := hR i (Fin.cast (hlen i).symm j)
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using hj
  have hr : sr = tr := funext fun i =>
    (ss i).property.symm.trans ((congrArg Finset.card (hsets i)).trans (ts i).property)
  subst tr
  have hsel : ss = ts := funext fun i => Subtype.ext (hsets i)
  subst ts
  have hcol : sc = tc := by
    funext i j
    have hj := congrFun hc ⟨i, Fin.cast (hlen i).symm j⟩
    change sc i (Fin.cast (hlen i) (Fin.cast (hlen i).symm j)) =
      tc i (Fin.cast (hlen i) (Fin.cast (hlen i).symm j)) at hj
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using hj
  subst tc
  rfl

/-- For a fixed physical complete mask, the retained embedding uniquely
identifies the sector and the permutation used by the tested chart. -/
theorem printedPreparedBareBranch_retainedEmbedding_injective {r d : ℕ}
    {children : Fin r → BareEndpoint} (black : PlaneSlot (fun i => (children i).degree) → Bool) :
    Function.Injective fun p : {p : (Σ S : PrintedPreparedBareBranchSector children d,
      Equiv.Perm (Fin S.val.external)) // p.1.originalBlack = black} =>
      p.val.1.retainedEmbedding p.val.2 := by
  rintro ⟨⟨S, π⟩, hS⟩ ⟨⟨T, τ⟩, hT⟩ h
  change S.retainedEmbedding π = T.retainedEmbedding τ at h
  have hST : S = T := by
    apply S.eq_of_originalBlack_and_retained T (hS.trans hT.symm)
    intro i j
    exact (S.mem_retainedEmbedding π i j).symm.trans (h ▸ T.mem_retainedEmbedding τ i j)
  subst T
  have hInv : π.symm = τ.symm := by
    apply Equiv.ext
    intro i
    let c : Fin (2 * (d + 1)) ≃ Fin S.val.external :=
      finCongr (by rw [S.property.2, Nat.mul_add, Nat.mul_one])
    have he := congrArg (fun f : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree) =>
      f (c.symm i)) h
    change (printedPreparedBareBranchSlots S).symm
        (Fin.natAdd _ (π.symm (c (c.symm i)))) =
      (printedPreparedBareBranchSlots S).symm (Fin.natAdd _ (τ.symm (c (c.symm i)))) at he
    rw [Equiv.apply_symm_apply] at he
    exact (Fin.natAddEmb _).injective ((printedPreparedBareBranchSlots S).symm.injective he)
  have hπ : π = τ := congrArg Equiv.symm hInv
  subst τ
  rfl

/-- A balanced retained embedding of the original occurrences gives a
sector and a packet permutation for the same complete physical mask. -/
theorem printedPreparedBareBranch_retainedEmbedding_exists {r d : ℕ}
    (hr : 0 < r) (children : Fin r → BareEndpoint)
    (black : PlaneSlot (fun i => (children i).degree) → Bool)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)) :
    let P : PlaneWickDatum r d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    ((planeInternalSlots P).filter (fun i => black i == false)).length =
      ((planeInternalSlots P).filter (fun i => black i == true)).length →
    ∃ (S : PrintedPreparedBareBranchSector children d) (π : Equiv.Perm (Fin S.val.external)),
      S.originalBlack = black ∧ S.retainedEmbedding π = R := by
  intro P hb
  let A := preparedParentCanonicalDatum P hr black hb
  let he := (preparedParentCanonicalDatum_counts P hr black hb).2
  let S : PrintedPreparedBareBranchSector children d :=
    ⟨A, rfl, he.trans (by rw [Nat.mul_add, Nat.mul_one])⟩
  let c : Fin (2 * (d + 1)) ≃ Fin A.external := finCongr he.symm
  obtain ⟨τ, hτ, _⟩ := printedPreparedBareBranch_canonicalRetainedOrder hr children R black hb
  let π := c.permCongr τ.symm
  refine ⟨S, π, ?_, ?_⟩
  · funext b
    rcases b with ⟨i, j⟩
    change black ⟨i, Fin.cast (preparedParentDegree_length P i)
      (Fin.cast (preparedParentDegree_length P i).symm j)⟩ = black ⟨i, j⟩
    rw [Fin.cast_cast, Fin.cast_eq_self]
  · apply Function.Embedding.ext
    intro i
    have hπ : π.symm (c i) = c (τ i) := by
      change c (τ (c.symm (c i))) = c (τ i)
      rw [Equiv.symm_apply_apply]
    change (printedPreparedBareBranchSlots S).symm (Fin.natAdd _ (π.symm (c i))) = R i
    rw [hπ]
    exact hτ i

/-- The two canonical fast blocks recover the original complete-word mask
at the same occurrences as the actual replica owners. -/
theorem PrintedPreparedBareBranchSector.originalBlack_fast {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d) :
    let A := S.val
    let E := printedPreparedBareBranchSlots S
    (∀ i : Fin A.pairs, S.originalBlack (E.symm (Fin.castAdd A.external (Fin.castAdd A.pairs i))) = true) ∧
    (∀ i : Fin A.pairs, S.originalBlack (E.symm (Fin.castAdd A.external (Fin.natAdd A.pairs i))) = false) := by
  classical
  intro A E
  let color := fun i j => jetKernelOneStepColorRepresentative (A.color i j)
  let role := jetKernelOneStepInputRole A.selection color
  let N := firstTreeBalancedRoleEnum role A.balanced
  let hlen (i : Fin r) : 2 * ((children i).degree + 1) = A.degree i + 2 := by
    have h := congrFun S.property.1 i
    dsimp only [A]
    rw [h, Nat.mul_add, Nat.mul_one]
  have hs (v : Fin r) (t : Fin (2 * ((children v).degree + 1))) :
      N (E ⟨v, t⟩) = jetKernelOneStepInputEnum _ ⟨v, Fin.cast (hlen v) t⟩ := by
    let hl := (hlen v).trans (A.length v).symm
    change N ((A.family.words v).get (Fin.cast hl t)) = _
    simp only [A, JetKernelOneStepColorDatum.family, jetKernelOneStepColorFamily,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
      List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    exact N.apply_symm_apply _
  have hw (v : Fin r) (t : Fin (2 * ((children v).degree + 1))) :
      role (N (E ⟨v,t⟩)) = if Fin.cast (hlen v) t ∈ (A.selection v).val then .external
        else if S.originalBlack ⟨v,t⟩ then .fastBlack else .fastWhite := by
    rw [hs]
    unfold role jetKernelOneStepInputRole
    rw [Equiv.symm_apply_apply]
    change (if Fin.cast (hlen v) t ∈ (A.selection v).val then FirstTreeFieldRole.external else
      if (jetKernelOneStepColorRepresentative (S.originalBlack ⟨v,t⟩)).1.val % 2 = 0
      then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
    cases S.originalBlack ⟨v,t⟩ <;> simp [jetKernelOneStepColorRepresentative]
  let roleAt (p : PlaneSlot (fun i => (children i).degree)) : FirstTreeFieldRole :=
    if Fin.cast (hlen p.1) p.2 ∈ (A.selection p.1).val then .external
      else if S.originalBlack p then .fastBlack else .fastWhite
  have hrole (j : Fin (A.pairs + A.pairs + A.external)) : role (N j) = roleAt (E.symm j) := by
    calc
      _ = role (N (E (E.symm j))) := congrArg (role ∘ N) (E.apply_symm_apply j).symm
      _ = _ := hw (E.symm j).1 (E.symm j).2
  constructor
  · intro i
    let j := Fin.castAdd A.external (Fin.castAdd A.pairs i)
    have hb : role (N j) = .fastBlack := firstTreeBalancedRoleEnum_black role A.balanced i
    have h := hb.symm.trans (hrole j)
    dsimp only [roleAt] at h
    split_ifs at h with hret hblack
    exact hblack
  · intro i
    let j := Fin.castAdd A.external (Fin.natAdd A.pairs i)
    have hw' : role (N j) = .fastWhite := firstTreeBalancedRoleEnum_white role A.balanced i
    have h := hw'.symm.trans (hrole j)
    dsimp only [roleAt] at h
    split_ifs at h with hret hblack
    simpa only [Bool.not_eq_true] using hblack

/-- Transporting both blocks by the complete vertex permutations gives an
enumeration of the original printed fast complement of the retained embedding. -/
theorem printedPreparedBareBranch_fastOrdering {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d)
    (σ : (i : Fin r) → Equiv.Perm (Fin (2 * ((children i).degree + 1))))
    (π : Equiv.Perm (Fin S.val.external)) :
    let T := Equiv.sigmaCongrRight σ
    let R := (S.retainedEmbedding π).trans T.toEmbedding
    let P : PlaneWickDatum r d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    let A := S.val
    let E := printedPreparedBareBranchSlots S
    let fast := planeInternalSlots P
    ∃ (hf : fast.length = A.pairs + A.pairs) (τ : Equiv.Perm (Fin fast.length)),
      ∀ j : Fin (A.pairs + A.pairs),
        T (E.symm (Fin.castAdd A.external j)) = fast.get (τ (Fin.cast hf.symm j)) := by
  classical
  intro T R P A E fast
  let f := A.pairs + A.pairs
  let c : Fin (2 * (d + 1)) ≃ Fin A.external :=
    finCongr (by change 2 * (d + 1) = S.val.external; rw [S.property.2, Nat.mul_add, Nat.mul_one])
  let B : Fin f ↪ PlaneSlot P.degree :=
    (Fin.castAddEmb A.external).trans (E.symm.toEmbedding.trans T.toEmbedding)
  have hB (j : Fin f) : B j = T (E.symm (Fin.castAdd A.external j)) := rfl
  have hR (i : Fin (2 * (d + 1))) : R i = T (E.symm (Fin.natAdd f (π.symm (c i)))) := rfl
  have hm (u : PlaneSlot P.degree) : u ∈ Set.range B ↔ u ∈ fast := by
    rw [show u ∈ fast ↔ u ∉ Set.range R from planeInternalSlots_mem P u]
    constructor
    · rintro ⟨j, rfl⟩ ⟨i, hi⟩
      rw [hR, hB] at hi
      have h := congrArg Fin.val (E.symm.injective (T.injective hi))
      change f + (π.symm (c i)).val = j.val at h
      exact (Nat.not_le_of_lt j.isLt) (by omega)
    · intro hu
      obtain ⟨j, rfl⟩ := (E.symm.trans T).surjective u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j hu
      · intro _
        exact ⟨j, rfl⟩
      · intro h
        exfalso
        refine h ⟨c.symm (π j), ?_⟩
        rw [hR, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        rfl
  let fastEnum := List.Nodup.getEquiv fast (planeInternalSlots_nodup P)
  let e := (B.toEquivRange.trans (Equiv.subtypeEquivRight hm)).trans fastEnum.symm
  have hGet (j : Fin f) : fast.get (e j) = B j :=
    congrArg Subtype.val (fastEnum.apply_symm_apply (Equiv.subtypeEquivRight hm (B.toEquivRange j)))
  have hf : fast.length = f := by simpa only [Fintype.card_fin] using Fintype.card_congr e.symm
  let τ : Equiv.Perm (Fin fast.length) := (finCongr hf).trans e
  refine ⟨hf, τ, fun j => ?_⟩
  change B j = fast.get (e (Fin.cast hf (Fin.cast hf.symm j)))
  rw [Fin.cast_cast, Fin.cast_eq_self, hGet]

/-- Permuting the slots independently in each complete input word
contributes the product of its complete-word signs. -/
theorem printedPreparedBareBranch_wordSigns {r : ℕ} (n : Fin r → ℕ)
    (σ : (i : Fin r) → Equiv.Perm (Fin (n i))) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight σ) = ∏ i, Equiv.Perm.sign (σ i) := by
  classical
  let X := (i : Fin r) × Fin (n i)
  let E (i : Fin r) : Fin (n i) ≃ {x : X // x.1 = i} :=
    ⟨fun j => ⟨⟨i, j⟩, rfl⟩, fun x => Fin.cast (congrArg n x.property) x.val.2,
      fun _ => rfl, by rintro ⟨⟨j, k⟩, h⟩; obtain rfl : j = i := h; rfl⟩
  let F (s : Finset (Fin r)) : Equiv.Perm X :=
    Equiv.sigmaCongrRight fun i => if i ∈ s then σ i else Equiv.refl _
  suffices H : ∀ s : Finset (Fin r), Equiv.Perm.sign (F s) = ∏ i ∈ s, Equiv.Perm.sign (σ i) by
    have h : F Finset.univ = Equiv.sigmaCongrRight σ := by
      apply Equiv.ext
      rintro ⟨i, j⟩
      change (⟨i, (if i ∈ Finset.univ then σ i else Equiv.refl _) j⟩ : X) = ⟨i, σ i j⟩
      rw [ite_eq_left (Finset.mem_univ i)]
    simpa only [h] using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      have h : F ∅ = 1 := by
        apply Equiv.ext
        rintro ⟨i, j⟩
        change (⟨i, (if i ∈ (∅ : Finset (Fin r)) then σ i else Equiv.refl _) j⟩ : X) = ⟨i, j⟩
        rw [ite_eq_right (Finset.notMem_empty i)]
        rfl
      rw [h, map_one, Finset.prod_empty]
  | insert i s hi ih =>
      let e := Equiv.Perm.ofSubtype ((E i).permCongr (σ i))
      have h : F (insert i s) = e * F s := by
        apply Equiv.ext
        rintro ⟨a, b⟩
        change F (insert i s) ⟨a,b⟩ = e (F s ⟨a,b⟩)
        by_cases ha : a = i
        · subst a
          have hF : F s ⟨i,b⟩ = ⟨i,b⟩ := by
            change (⟨i, (if i ∈ s then σ i else Equiv.refl _) b⟩ : X) = ⟨i,b⟩
            rw [ite_eq_right hi]
            rfl
          have hE : e ⟨i,b⟩ = ⟨i,σ i b⟩ :=
            Equiv.Perm.ofSubtype_apply_of_mem ((E i).permCongr (σ i)) rfl
          rw [hF, hE]
          change (⟨i, (if i ∈ insert i s then σ i else Equiv.refl _) b⟩ : X) = ⟨i,σ i b⟩
          rw [ite_eq_left (Finset.mem_insert_self i s)]
        · have hF : (F s ⟨a,b⟩).1 ≠ i := ha
          have he : e (F s ⟨a,b⟩) = F s ⟨a,b⟩ :=
            Equiv.Perm.ofSubtype_apply_of_not_mem ((E i).permCongr (σ i)) hF
          rw [he]
          change (⟨a, (if a ∈ insert i s then σ a else Equiv.refl _) b⟩ : X) =
            ⟨a, (if a ∈ s then σ a else Equiv.refl _) b⟩
          simp only [Finset.mem_insert, ha, false_or]
      rw [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr,
        ih, Finset.prod_insert hi]

/-- The concatenated canonical words enumerate the printed input slots
in their original lexicographic order. -/
theorem PrintedPreparedBareBranchSector.slots_map_words {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d) :
    (planeSlots (fun i => (children i).degree)).map (printedPreparedBareBranchSlots S) =
      (((Finset.univ.sort (· ≤ ·)).map S.val.family.words).flatten) := by
  let E := printedPreparedBareBranchSlots S
  rw [Fin.sort_univ]
  change ((List.finRange r).flatMap fun i =>
    (List.finRange (2 * ((children i).degree + 1))).map (Sigma.mk i)).map E = _
  rw [List.map_flatMap]
  change ((List.finRange r).map (fun i =>
    ((List.finRange (2 * ((children i).degree + 1))).map (Sigma.mk i)).map E)).flatten = _
  congr 1
  apply List.map_congr_left
  intro i _
  let h : 2 * ((children i).degree + 1) = (S.val.family.words i).length := by
    simp only [S.val.length, S.property.1, Nat.mul_add, Nat.mul_one]
  simp only [List.finRange, List.map_ofFn]
  change List.ofFn (fun j => (S.val.family.words i).get (Fin.cast h j)) = _
  exact (List.ofFn_congr h.symm (S.val.family.words i).get).symm.trans (List.ofFn_get _)

/-- The canonical complete-word permutation is exactly the lexicographic
printed input enumeration followed by the actual occurrence map. -/
theorem PrintedPreparedBareBranchSector.wordPermutation {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d) :
    let A := S.val
    let l := planeSlots (fun i => (children i).degree)
    let p := gaussianOccurrencePermutation _ A.family.partition
    let E := printedPreparedBareBranchSlots S
    let h : l.length = A.pairs + A.pairs + A.external := by
      have he := congrArg List.length S.slots_map_words
      rw [List.length_map] at he
      exact he.trans (A.family.partition.length_eq.trans List.length_finRange)
    ∀ i, p i = E (l.get (Fin.cast h.symm i)) := by
  intro A l p E h i
  let N := A.pairs + A.pairs + A.external
  let p' : Equiv.Perm (Fin N) := p
  let E' : PlaneSlot (fun i => (children i).degree) → Fin N := E
  have h₁ : List.ofFn p' = l.map E' :=
    (gaussianOccurrencePermutation_ofFn _ A.family.partition).trans S.slots_map_words.symm
  have h₂ : l.map E' = List.ofFn (E' ∘ l.get) := by
    rw [← List.map_ofFn, List.ofFn_get]
  have h₃ : List.ofFn (E' ∘ l.get) = List.ofFn (fun j : Fin N => E' (l.get (Fin.cast h.symm j))) :=
    List.ofFn_congr h (E' ∘ l.get)
  exact congrFun (List.ofFn_inj.mp (h₁.trans (h₂.trans h₃))) i

/-- The complete contour permutations and the chart's retained
permutation together give exactly the printed external shuffle and the
reordering of the actual fast complement. The pair normalization is
the same on both sides. -/
theorem printedPreparedBareBranch_wickSign_transport {r d : ℕ}
    {children : Fin r → BareEndpoint} (S : PrintedPreparedBareBranchSector children d)
    (σ : (i : Fin r) → Equiv.Perm (Fin (2 * ((children i).degree + 1))))
    (π : Equiv.Perm (Fin S.val.external))
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)) :
    let A := S.val
    let P : PlaneWickDatum r d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    let fast := planeInternalSlots P
    let E := printedPreparedBareBranchSlots S
    let T := Equiv.sigmaCongrRight σ
    ∀ (hf : fast.length = A.pairs + A.pairs) (τ : Equiv.Perm (Fin fast.length)),
      (∀ i, T (S.retainedEmbedding π i) = R i) →
      (∀ j : Fin (A.pairs + A.pairs),
        T (E.symm (Fin.castAdd A.external j)) = fast.get (τ (Fin.cast hf.symm j))) →
      (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) * A.family.wickSign * (Equiv.Perm.sign π : ℂ) =
        planeExternalSign P * (Equiv.Perm.sign τ : ℂ) * pairNormalization A.pairs := by
  classical
  intro A P fast E T hf τ hR hF
  let n := 2 * (d + 1)
  let f := A.pairs + A.pairs
  let l := planeSlots P.degree
  let hL := barePrinted_slotLength P
  let hE : A.external = n := S.property.2.trans (by
    change 2 * d + 2 = 2 * (d + 1)
    rw [Nat.mul_add, Nat.mul_one])
  let hN : l.length = f + A.external := hL.trans (congrArg₂ (· + ·) hf hE.symm)
  let G : Equiv.Perm (Fin (f + A.external)) := gaussianOccurrencePermutation _ A.family.partition
  let e₀ := (finCongr hN.symm).trans
    (List.Nodup.getEquivOfForallMemList l (planeSlots_nodup P.degree) (fun _ => planeSlots_mem _))
  have hG (j : Fin (f + A.external)) : G j = E (e₀ j) := S.wordPermutation j
  have hG' (j : Fin (f + A.external)) : e₀ (G.symm j) = E.symm j := by
    apply E.injective
    exact (hG (G.symm j)).symm.trans
      ((G.apply_symm_apply j).trans (E.apply_symm_apply j).symm)
  let β : Fin (f + A.external) ≃ Fin (fast.length + n) :=
    finCongr (congrArg₂ (· + ·) hf.symm hE)
  have hbF (j : Fin f) : β (Fin.castAdd A.external j) = Fin.castAdd n (Fin.cast hf.symm j) :=
    Fin.ext rfl
  have hbR (j : Fin A.external) : β (Fin.natAdd f j) = Fin.natAdd fast.length (Fin.cast hE j) :=
    Fin.ext (congrArg (· + j.val) hf.symm)
  have he₀ (j : Fin (fast.length + n)) :
      e₀ (β.symm j) = l.get (Fin.cast hL.symm j) := rfl
  obtain ⟨Q, hQR, hQF, hQ⟩ := printedPreparedBare_fastFirstShuffle P
  let F : Equiv.Perm (Fin (fast.length + n)) :=
    finSumFinEquiv.permCongr (Equiv.sumCongr τ (Equiv.refl (Fin n)))
  let I : Equiv.Perm (Fin (f + A.external)) :=
    finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl (Fin f)) π.symm)
  let T₀ := e₀.symm.permCongr T
  let K := T₀ * G⁻¹ * I
  let K' := β.symm.permCongr (Q * F)
  have hk (j : Fin (f + A.external)) : e₀ (K j) = T (E.symm (I j)) := by
    change e₀ (e₀.symm (T (e₀ (G.symm (I j))))) = _
    rw [Equiv.apply_symm_apply, hG']
  have hk' (j : Fin (f + A.external)) :
      e₀ (K' j) = l.get (Fin.cast hL.symm (Q (F (β j)))) := he₀ _
  have hK : K = K' := by
    apply Equiv.ext
    refine Fin.addCases (fun j => e₀.injective ?_) (fun j => e₀.injective ?_)
    · rw [hk, hk', hbF]
      have hI : I (Fin.castAdd A.external j) = Fin.castAdd A.external j := by
        simp [I, Equiv.permCongr_apply]
      have hF' (i : Fin fast.length) : F (Fin.castAdd n i) = Fin.castAdd n (τ i) := by
        simp [F, Equiv.permCongr_apply]
      rw [hI, hF', hQF]
      exact hF j
    · rw [hk, hk', hbR]
      have hI : I (Fin.natAdd f j) = Fin.natAdd f (π.symm j) := by
        simp [I, Equiv.permCongr_apply]
      have hR' (i : Fin n) : F (Fin.natAdd fast.length i) = Fin.natAdd fast.length i := by
        simp [F, Equiv.permCongr_apply]
      rw [hI, hR', hQR]
      have hret : S.retainedEmbedding π (Fin.cast hE j) = E.symm (Fin.natAdd f (π.symm j)) := by
        change E.symm (Fin.natAdd f (π.symm (Fin.cast hE.symm (Fin.cast hE j)))) = _
        rw [Fin.cast_cast, Fin.cast_eq_self]
      rw [← hret]
      exact hR _
  have ht : Equiv.Perm.sign T₀ = ∏ i, Equiv.Perm.sign (σ i) :=
    (Equiv.Perm.sign_permCongr _ _).trans (printedPreparedBareBranch_wordSigns _ σ)
  have hi : Equiv.Perm.sign I = Equiv.Perm.sign π := by
    dsimp only [I]
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    rw [Equiv.Perm.sign_refl, one_mul]
    exact Equiv.Perm.sign_inv π
  have hFsign : Equiv.Perm.sign F = Equiv.Perm.sign τ := by
    dsimp only [F]
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    simp
  have hsign := congrArg Equiv.Perm.sign hK
  change Equiv.Perm.sign (T₀ * G⁻¹ * I) = Equiv.Perm.sign (β.symm.permCongr (Q * F)) at hsign
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, ht, hi, hFsign] at hsign
  have hc := congrArg (fun u : ℤˣ => (u : ℂ)) hsign
  simp only [Units.val_mul, Int.cast_mul, Units.coe_prod, Int.cast_prod] at hc
  rw [GaussianOccurrenceFamily.wickSign]
  change (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      ((Equiv.Perm.sign G : ℂ) * pairNormalization A.pairs) * (Equiv.Perm.sign π : ℂ) =
    planeExternalSign P * (Equiv.Perm.sign τ : ℂ) * pairNormalization A.pairs
  rw [← hQ]
  rw [← hc]
  ring

/-- The physical fast coefficient can be read at the joint placement,
including when its common anchor is odd. The colour ordering refers to
the placed sites and the covariance still depends on the displacement. -/
theorem printedPreparedBareBranchFastWeight_eq_placedReplica
    {s d m : ℕ} (children : Fin (s + 1) → BareEndpoint)
    (t : Fin s → Position) (u : Position)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)) :
    let A : PlaneWickDatum (s + 1) d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    let x (i : PlaneSlot A.degree) := printedPreparedBarePlacedSite children t i + u
    ∀ (b w : Fin m → PlaneSlot A.degree)
      (σ : Equiv.Perm (Fin (planeInternalSlots A).length)),
      List.ofFn ((planeInternalSlots A).get ∘ σ) = List.ofFn b ++ List.ofFn w →
      (∀ i, chartSiteParity (x (b i)) = 0) →
      (∀ i, chartSiteParity (x (w i)) = 1) →
      0 < s →
    printedPreparedBareBranchFastWeight children t R =
      (planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization m) *
        gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w)
          (Matrix.of fun i j => planeTopPhysicalLine (x (b i) - x (w j))) := by
  classical
  intro A x b w σ hσ hb hw hs
  let F := bareFieldAt ∘ printedPreparedBarePlacedSite children t
  have hline (i j : PlaneSlot A.degree) : planeFieldCovariance (dressedLine 0 0) (F i) (F j) =
      planeTopPhysicalLine (x i - x j) := by
    simp only [F, Function.comp_apply, covariance_bareFieldAt, x, add_sub_add_right_eq_sub]
  have hskew (i j : PlaneSlot A.degree) : planeFieldCovariance (dressedLine 0 0) (F i) (F j) =
      -planeFieldCovariance (dressedLine 0 0) (F j) (F i) := by
    rw [hline, hline, ← neg_sub, planeTopPhysicalLine_neg]
  have hsame (i j : Fin m) : planeFieldCovariance (dressedLine 0 0) (F (b i)) (F (b j)) = 0 := by
    rw [hline]
    apply topPhysicalLine_zero_of_same_parity
    have h₁ := hb i
    have h₂ := hb j
    simp only [chartSiteParity, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ ⊢
    omega
  let fast := planeInternalSlots A
  change (if fast.isEmpty then 0 else
    planeExternalSign A * planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast F) = _
  by_cases hfast : fast.isEmpty = true
  · rw [ite_eq_left hfast]
    have hn := congrArg List.length hσ
    change (List.ofFn (fast.get ∘ σ)).length = _ at hn
    simp only [List.length_ofFn, List.length_append] at hn
    change fast.length = m + m at hn
    have hlen : fast.length = 0 := List.isEmpty_iff_length_eq_zero.mp hfast
    have hm : m = 0 := by omega
    let nontrivialVertices : Nontrivial (Fin (s + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [gaussianReplicaConnectedMoment_eq_zero_of_empty_vertex _ _ _ 0
      (fun i => (Nat.not_lt_zero i.val (hm ▸ i.isLt)).elim)
      (fun i => (Nat.not_lt_zero i.val (hm ▸ i.isLt)).elim), mul_zero]
  · rw [ite_eq_right hfast]
    rw [preparedParent_groupedPfaffian_eq_replica_of_reorder (dressedLine 0 0)
      Sigma.fst _ F b w σ hσ hskew hsame]
    have hMatrix :
        (Matrix.of fun i j => planeFieldCovariance (dressedLine 0 0) (F (b i)) (F (w j))) =
          (Matrix.of fun i j => planeTopPhysicalLine (x (b i) - x (w j))) := by
      ext i j
      exact hline _ _
    rw [hMatrix]
    ring

/-- The complete fast-charge sum for one canonical sector and one
retained permutation, on one actual physical placement of its children. -/
@[expose] noncomputable def printedPreparedBareBranchPlacementTerm
    {r d : ℕ} (D : InfraredShellData) {children : Fin r → BareEndpoint}
    (q : Probe 1 (2 * (d + 1))) (S : PrintedPreparedBareBranchSector children d)
    (π : Equiv.Perm (Fin S.val.external))
    (x : PlaneSlot (fun i => (children i).degree) → Position) : ℂ := by
  classical
  let A := S.val
  let E := printedPreparedBareBranchSlots S
  let m := A.pairs + A.pairs
  let y (j : Fin (m + A.external)) := x (E.symm j)
  let h : A.external = 2 * (d + 1) := S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one])
  let p (i : Fin A.external) := Fin.cast h (π i)
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  exact ∑ b : Fin m → Fin 4,
    let α := Fin.append b (fun i => q.color (p i))
    let v := fun j : Fin m => chartZeroJetSite (b j) (chartSiteCell (y (Fin.castAdd A.external j)))
    if ∀ i, A.mask i (fun j => (α ((A.family.words i).get j), JetMultiIndex.zero))
    then (∏ j, chartConstantSiteVector (y j) (α j)) *
      gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
        (jetKernelOneStepCovariance g v) *
      ∏ j, (preparedParentCellProbe D q).jetValue (p j)
        (q.color (p j), JetMultiIndex.zero) (chartSiteCell (y (Fin.natAdd m j)))
    else 0

/-- The actual mask stays on one physical placement of all complete
vertices. On the matching mask the two fast blocks become a physical
replica determinant and the retained packets stay on their selected sites. -/
theorem printedPreparedBareBranchPlacementTerm_eq_replica
    {r d : ℕ} (D : InfraredShellData) {children : Fin r → BareEndpoint}
    (q : Probe 1 (2 * (d + 1))) (S : PrintedPreparedBareBranchSector children d)
    (π : Equiv.Perm (Fin S.val.external))
    (x : PlaneSlot (fun i => (children i).degree) → Position) :
    let A := S.val
    let E := printedPreparedBareBranchSlots S
    let m := A.pairs + A.pairs
    let y (j : Fin (m + A.external)) := x (E.symm j)
    let xB (i : Fin A.pairs) := y (Fin.castAdd A.external (Fin.castAdd A.pairs i))
    let xW (i : Fin A.pairs) := y (Fin.castAdd A.external (Fin.natAdd A.pairs i))
    let xR (i : Fin A.external) := y (Fin.natAdd m i)
    let h : A.external = 2 * (d + 1) := S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one])
    let p (i : Fin A.external) := Fin.cast h (π i)
    printedPreparedBareBranchPlacementTerm D q S π x =
      if S.originalBlack = (fun b => chartSiteParity (x b) == 0) then
        gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
          (Matrix.of fun i j => if chartSiteParity (xB i) = 0 ∧ chartSiteParity (xW j) = 1
            then planeTopPhysicalLine (xB i - xW j) else 0) *
        ∏ j, chartConstantSiteVector (xR j) (q.color (p j)) *
          packetAt (q.packet (p j)) (xR j - chartCellSite (q.color (p j)) 0)
      else 0 := by
  classical
  intro A E m y xB xW xR h p
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  let M : Prop := S.originalBlack = fun b => chartSiteParity (x b) == 0
  let G (b : Fin m → Fin 4) := gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
    (jetKernelOneStepCovariance g (fun j => chartZeroJetSite (b j) (chartSiteCell (y (Fin.castAdd A.external j)))))
  let R := ∏ j, (preparedParentCellProbe D q).jetValue (p j)
    (q.color (p j), JetMultiIndex.zero) (chartSiteCell (xR j))
  let V (b : Fin m → Fin 4) := ∏ j, chartConstantSiteVector (y j)
    (Fin.append b (q.color ∘ p) j)
  have Hrow (b : Fin m → Fin 4) :
      (if ∀ i, A.mask i (fun j =>
        (Fin.append b (q.color ∘ p) ((A.family.words i).get j), JetMultiIndex.zero))
        then V b * G b * R else 0) = if M then V b * G b * R else 0 := by
    have hM : (∀ j, S.originalBlack j = (chartSiteParity (x j) == 0)) ↔ M := by
      exact ⟨funext, fun h j => congrFun h j⟩
    have he := S.maskedSiteProduct x (Fin.append b (q.color ∘ p))
    have he' := congrArg (fun z : ℂ => z * G b * R) he
    simpa only [apply_ite (fun z : ℂ => z * G b * R), zero_mul, hM] using he'
  change (∑ b : Fin m → Fin 4,
    if ∀ i, A.mask i (fun j =>
      (Fin.append b (q.color ∘ p) ((A.family.words i).get j), JetMultiIndex.zero))
    then V b * G b * R else 0) = _
  let L := gaussianReplicaConnectedMoment
    (A.family.blackVertex : Fin A.pairs → Fin r) A.family.whiteVertex
    (Matrix.of fun i j => if chartSiteParity (xB i) = 0 ∧ chartSiteParity (xW j) = 1
      then planeTopPhysicalLine (xB i - xW j) else 0) *
    ∏ j, chartConstantSiteVector (xR j) (q.color (p j)) *
      packetAt (q.packet (p j)) (xR j - chartCellSite (q.color (p j)) 0)
  change _ = if M then L else 0
  refine Eq.trans (Finset.sum_congr rfl (fun b _ => Hrow b)) ?_
  by_cases hm : M
  · simp only [ite_eq_left hm]
    exact printedPreparedBareBranch_chargeSum_at_placement D
      (A.family.blackVertex : Fin A.pairs → Fin r) A.family.whiteVertex q p y
  · simp only [ite_eq_right hm, Finset.sum_const_zero]

/-- At any common anchor, the signed canonical row is the corresponding
physical printed row, including the complete contour and external signs.
Its physical fast complement has equal numbers of both checkerboard colours. -/
theorem printedPreparedBareBranchPlacementTerm_signed_row
    {s d : ℕ} (hs : 0 < s) (D : InfraredShellData)
    {children : Fin (s + 1) → BareEndpoint}
    (q : Probe 1 (2 * (d + 1))) (S : PrintedPreparedBareBranchSector children d)
    (π : Equiv.Perm (Fin S.val.external))
    (u : Fin (s + 1) → Position)
    (σ : (i : Fin (s + 1)) → Equiv.Perm (Fin (2 * ((children i).degree + 1)))) :
    let A := S.val
    let T := Equiv.sigmaCongrRight σ
    let R := (S.retainedEmbedding π).trans T.toEmbedding
    let P : PlaneWickDatum (s + 1) d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    let Y (b : PlaneSlot P.degree) := u b.1 + (children b.1).sites b.2
    let t : Fin s → Position := fun i => u i.succ - u 0
    let M := S.originalBlack = (fun b => chartSiteParity (Y (T b)) == 0)
    (M → ((planeInternalSlots P).filter (fun b => (chartSiteParity (Y b) == 0) == false)).length =
      ((planeInternalSlots P).filter (fun b => (chartSiteParity (Y b) == 0) == true)).length) ∧
    (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) * A.family.wickSign * (Equiv.Perm.sign π : ℂ) *
      printedPreparedBareBranchPlacementTerm D q S π (Y ∘ T) =
      if M then printedPreparedBareBranchFastWeight children t R *
        ∏ i, chartConstantSiteVector (Y (R i)) (q.color i) *
          packetAt (q.packet i) (Y (R i) - chartCellSite (q.color i) 0)
      else 0 := by
  classical
  intro A T R P Y t M
  let f := A.pairs + A.pairs
  let E := printedPreparedBareBranchSlots S
  let fast := planeInternalSlots P
  let x (j : Fin (f + A.external)) := Y (T (E.symm j))
  let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
    finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
  let b (i : Fin A.pairs) := T (E.symm (Fin.castAdd A.external (Fin.castAdd A.pairs i)))
  let w (i : Fin A.pairs) := T (E.symm (Fin.castAdd A.external (Fin.natAdd A.pairs i)))
  have hrow := printedPreparedBareBranchPlacementTerm_eq_replica D q S π (Y ∘ T)
  rw [hrow]
  by_cases hm : M
  swap
  · refine ⟨fun h => (hm h).elim, ?_⟩
    have hnt : ¬ S.originalBlack = (fun b => chartSiteParity ((Y ∘ T) b) == 0) := hm
    rw [ite_eq_right hnt, mul_zero, ite_eq_right hm]
  have hcolors := S.originalBlack_fast
  have hb (i : Fin A.pairs) : chartSiteParity (Y (b i)) = 0 :=
    beq_iff_eq.mp ((congrFun hm _).symm.trans (hcolors.1 i))
  have hw (i : Fin A.pairs) : chartSiteParity (Y (w i)) = 1 := by
    have h : (chartSiteParity (Y (w i)) == 0) = false :=
      (congrFun hm _).symm.trans (hcolors.2 i)
    have hn : chartSiteParity (Y (w i)) ≠ 0 := by
      intro hn
      rw [beq_iff_eq.mpr hn] at h
      contradiction
    unfold chartSiteParity at hn ⊢
    omega
  obtain ⟨hf, τ, hτ⟩ := printedPreparedBareBranch_fastOrdering S σ π
  have hl :
      List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w := by
    let F : Fin f → PlaneSlot P.degree := fun j => T (E.symm (Fin.castAdd A.external j))
    have h₁ : List.ofFn (fast.get ∘ τ) =
        List.ofFn (fun j : Fin f => fast.get (τ (Fin.cast hf.symm j))) :=
      List.ofFn_congr hf (fast.get ∘ τ)
    have h₂ : (fun j : Fin f => fast.get (τ (Fin.cast hf.symm j))) = F :=
      funext fun j => (hτ j).symm
    rw [h₁, h₂, List.ofFn_add]
    rfl
  have hBal :
      ((planeInternalSlots P).filter (fun b => (chartSiteParity (Y b) == 0) == false)).length =
      ((planeInternalSlots P).filter (fun b => (chartSiteParity (Y b) == 0) == true)).length := by
    let black (i : PlaneSlot P.degree) := chartSiteParity (Y i) == 0
    have hperm : (List.ofFn b ++ List.ofFn w).Perm fast := by
      rw [← hl]
      simpa only [List.ofFn_get] using τ.ofFn_comp_perm fast.get
    have h₀ : (List.ofFn b).filter black = List.ofFn b := by
      apply List.filter_eq_self.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact beq_iff_eq.mpr (hb i)
    have h₁ : (List.ofFn w).filter black = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [black, hw i]
    have h₂ : (List.ofFn b).filter (fun i => !black i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [black, hb i]
    have h₃ : (List.ofFn w).filter (fun i => !black i) = List.ofFn w := by
      apply List.filter_eq_self.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [black, hw i]
    have hP := (hperm.filter black).length_eq
    have hQ := (hperm.filter (fun i => !black i)).length_eq
    simp only [List.filter_append, h₀, h₁, h₂, h₃, List.append_nil, List.nil_append, List.length_ofFn] at hP hQ
    have htrue (i : PlaneSlot P.degree) : (black i == true) = black i := by cases black i <;> rfl
    have hfalse (i : PlaneSlot P.degree) : (black i == false) = !black i := by cases black i <;> rfl
    change (fast.filter fun i => black i == false).length = (fast.filter fun i => black i == true).length
    simp only [htrue, hfalse]
    exact hQ.symm.trans hP
  refine ⟨fun _ => hBal, ?_⟩
  have hY (v : PlaneSlot P.degree) :
      Y v = printedPreparedBarePlacedSite children t v + u 0 := by
    rcases v with ⟨i, j⟩
    revert j
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      change u 0 + (children 0).sites j = 0 + (children 0).sites j + u 0
      simp only [zero_add, add_comm]
    · intro j
      change u i.succ + (children i.succ).sites j =
        u i.succ - u 0 + (children i.succ).sites j + u 0
      abel
  have hFast :=
    printedPreparedBareBranchFastWeight_eq_placedReplica children t (u 0) R b w τ hl
      (fun i => (congrArg chartSiteParity (hY (b i))).symm.trans (hb i))
      (fun i => (congrArg chartSiteParity (hY (w i))).symm.trans (hw i)) hs
  let C : Matrix (Fin A.pairs) (Fin A.pairs) ℂ := Matrix.of fun i j =>
    if chartSiteParity (Y (b i)) = 0 ∧ chartSiteParity (Y (w j)) = 1
    then planeTopPhysicalLine (Y (b i) - Y (w j)) else 0
  let C' : Matrix (Fin A.pairs) (Fin A.pairs) ℂ := Matrix.of fun i j =>
    planeTopPhysicalLine ((printedPreparedBarePlacedSite children t (b i) + u 0) -
      (printedPreparedBarePlacedSite children t (w j) + u 0))
  have hMat : C = C' := by
    apply Matrix.ext
    intro i j
    simp only [C, C', Matrix.of_apply, hb, hw, and_self, ite_true]
    rw [hY (b i), hY (w j)]
  have hOwner (j : Fin (f + A.external)) :
      A.family.owner j = (T (E.symm j)).1 := by
    have h := S.owner_slot (E.symm j).1 (E.symm j).2
    change A.family.owner (E (E.symm j)) = (E.symm j).1 at h
    rwa [Equiv.apply_symm_apply] at h
  have hB : A.family.blackVertex = Sigma.fst ∘ b := funext fun i => hOwner _
  have hW : A.family.whiteVertex = Sigma.fst ∘ w := funext fun i => hOwner _
  have hSign := printedPreparedBareBranch_wickSign_transport S σ π R hf τ (fun _ => rfl) hτ
  have hRet (j : Fin A.external) : Y (R (c (π j))) = x (Fin.natAdd f j) := by
    let i := c (π j)
    change Y (T (E.symm (Fin.natAdd f (π.symm (c.symm i))))) = _
    dsimp only [i]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let K (i : Fin (2 * (d + 1))) := chartConstantSiteVector (Y (R i)) (q.color i) *
    packetAt (q.packet i) (Y (R i) - chartCellSite (q.color i) 0)
  have hProd : (∏ j : Fin A.external,
      chartConstantSiteVector (x (Fin.natAdd f j)) (q.color (c (π j))) *
      packetAt (q.packet (c (π j))) (x (Fin.natAdd f j) - chartCellSite (q.color (c (π j))) 0)) =
      ∏ i, K i := by
    simp only [← hRet]
    exact (π.trans c).prod_comp K
  let B : Fin A.pairs → Fin (s + 1) := A.family.blackVertex
  let W : Fin A.pairs → Fin (s + 1) := A.family.whiteVertex
  change B = Sigma.fst ∘ b at hB
  change W = Sigma.fst ∘ w at hW
  change _ * (if M then
    gaussianReplicaConnectedMoment B W C *
    (∏ j : Fin A.external,
      chartConstantSiteVector (x (Fin.natAdd f j)) (q.color (c (π j))) *
      packetAt (q.packet (c (π j))) (x (Fin.natAdd f j) - chartCellSite (q.color (c (π j))) 0))
    else 0) = if M then printedPreparedBareBranchFastWeight children t R * ∏ i, K i else 0
  rw [ite_eq_left hm, ite_eq_left hm, hMat, hB, hW, hProd, hSign, hFast]
  ring

/-- A complete-word permutation transports the mask on the fast
complement of the same retained embedding. -/
theorem printedPreparedBareBranch_complement_perm {r d : ℕ}
    {children : Fin r → BareEndpoint}
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree))
    (T : Equiv.Perm (PlaneSlot (fun i => (children i).degree))) :
    let P (R' : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)) :
      PlaneWickDatum r d := ⟨fun i => (children i).degree, R', fun _ => (0, 0)⟩
    ((planeInternalSlots (P R)).map T).Perm (planeInternalSlots (P (R.trans T.toEmbedding))) := by
  classical
  intro P
  apply (List.perm_ext_iff_of_nodup ((planeInternalSlots_nodup (P R)).map T.injective)
    (planeInternalSlots_nodup (P (R.trans T.toEmbedding)))).mpr
  intro v
  obtain ⟨b, rfl⟩ := T.surjective v
  simp only [List.mem_map, planeInternalSlots_mem, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩ ⟨j, hj⟩
    exact hi ⟨j, T.injective hj⟩
  · intro h
    refine ⟨b, ?_, rfl⟩
    rintro ⟨i, hi⟩
    exact h ⟨i, congrArg T hi⟩

/-- The physical printed branch weight vanishes when its ordered
selection leaves a fast colour imbalance at the physical placement. -/
theorem printedPreparedBareBranchFastWeight_eq_zero_of_placedImbalance
    {s d : ℕ} (children : Fin (s + 1) → BareEndpoint)
    (t : Fin s → Position) (u : Position)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)) :
    let A : PlaneWickDatum (s + 1) d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    let x (i : PlaneSlot A.degree) := printedPreparedBarePlacedSite children t i + u
    let black := fun i => chartSiteParity (x i) == 0
    ((planeInternalSlots A).filter (fun i => black i == false)).length ≠
      ((planeInternalSlots A).filter (fun i => black i == true)).length →
      printedPreparedBareBranchFastWeight children t R = 0 := by
  intro A x black hbal
  let F := bareFieldAt ∘ printedPreparedBarePlacedSite children t
  have hline (i j : PlaneSlot A.degree) : planeFieldCovariance (dressedLine 0 0) (F i) (F j) =
      planeTopPhysicalLine (x i - x j) := by
    simp only [F, Function.comp_apply, covariance_bareFieldAt, x, add_sub_add_right_eq_sub]
  have hskew (i j : PlaneSlot A.degree) : planeFieldCovariance (dressedLine 0 0) (F i) (F j) =
      -planeFieldCovariance (dressedLine 0 0) (F j) (F i) := by
    rw [hline, hline, ← neg_sub, planeTopPhysicalLine_neg]
  have hsame (i j : PlaneSlot A.degree) (h : black i = black j) :
      planeFieldCovariance (dressedLine 0 0) (F i) (F j) = 0 := by
    rw [hline]
    apply topPhysicalLine_zero_of_same_parity
    have hi (k : PlaneSlot A.degree) : chartSiteParity (x k) = 0 ↔ black k = true := by
      exact beq_iff_eq.symm
    have hp : chartSiteParity (x i) = chartSiteParity (x j) := by
      have he := (hi i).trans ((congrArg (· = true) h).to_iff.trans (hi j).symm)
      unfold chartSiteParity at he ⊢
      by_cases H : (x i).1 + (x i).2 ≡ 0 [ZMOD 2]
      · exact H.trans (he.mp H).symm
      · have H' := mt he.mpr H
        omega
    simp only [chartSiteParity, Prod.fst_sub, Prod.snd_sub] at hp ⊢
    omega
  have ht (i : PlaneSlot A.degree) : (black i == true) = black i := by cases black i <;> rfl
  have hf (i : PlaneSlot A.degree) : (black i == false) = !black i := by cases black i <;> rfl
  simp only [ht, hf] at hbal
  have hzero := preparedParentConnectedPfaffian_eq_zero_of_fastImbalance A black
    (dressedLine 0 0) F hskew hsame hbal.symm
  change (if (planeInternalSlots A).isEmpty then 0 else
    planeExternalSign A * planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst
      (planeInternalSlots A) F) = 0
  rw [hzero, mul_zero, ite_self]

/-- The shell-zero chart branch and the printed branch have the same
finite signed coefficient at every physical placement. The vertex
permutations and both checkerboard starts are included. -/
theorem printedPreparedBareBranch_placement_sum
    (D : InfraredShellData) {s : ℕ} (hs : 0 < s)
    (children : Fin (s + 1) → BareEndpoint) (d : ℕ)
    (q : Probe 1 (2 * (d + 1))) (u : Fin (s + 1) → Position)
    (σ : (i : Fin (s + 1)) → Equiv.Perm (Fin (2 * ((children i).degree + 1)))) :
    let t : Fin s → Position := fun i => u i.succ - u 0
    let Y (b : PlaneSlot (fun i => (children i).degree)) := u b.1 + (children b.1).sites b.2
    let T := Equiv.sigmaCongrRight σ
    letI branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < s + 1) children d
    (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      (∑ S : PrintedPreparedBareBranchSector children d,
        S.val.family.wickSign * ∑ π : Equiv.Perm (Fin S.val.external),
          (Equiv.Perm.sign π : ℂ) * printedPreparedBareBranchPlacementTerm D q S π (Y ∘ T)) =
      ∑ R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree),
        printedPreparedBareBranchFastWeight children t R *
          ∏ i, chartConstantSiteVector (Y (R i)) (q.color i) *
            packetAt (q.packet i) (Y (R i) - chartCellSite (q.color i) 0) := by
  classical
  intro t Y T
  let branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < s + 1) children d
  let I := Σ S : PrintedPreparedBareBranchSector children d, Equiv.Perm (Fin S.val.external)
  let J := Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)
  let P (R : J) : PlaneWickDatum (s + 1) d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
  let black (b : PlaneSlot (fun i => (children i).degree)) := chartSiteParity (Y b) == 0
  let M (p : I) : Prop := p.1.originalBlack = black ∘ T
  let bal (R : J) : Prop :=
    ((planeInternalSlots (P R)).filter (fun b => black b == false)).length =
      ((planeInternalSlots (P R)).filter (fun b => black b == true)).length
  let R (p : I) : J := (p.1.retainedEmbedding p.2).trans T.toEmbedding
  let F (r : J) := printedPreparedBareBranchFastWeight children t r *
    ∏ i, chartConstantSiteVector (Y (r i)) (q.color i) *
      packetAt (q.packet i) (Y (r i) - chartCellSite (q.color i) 0)
  let e (p : {p : I // M p}) : {r : J // bal r} :=
    ⟨R p.val, (printedPreparedBareBranchPlacementTerm_signed_row hs D q p.val.1 p.val.2 u σ).1 p.property⟩
  have hI : Function.Injective e := by
    intro p v h
    have hh := congrArg Subtype.val h
    apply printedPreparedBareBranch_retainedEmbedding_injective (black ∘ T)
    apply Function.Embedding.ext
    intro i
    apply T.injective
    exact congrArg (fun r : J => r i) hh
  have hSurj : Function.Surjective e := by
    rintro ⟨r, hr⟩
    let v := r.trans T.symm.toEmbedding
    have hv : v.trans T.toEmbedding = r := Function.Embedding.ext fun i => T.apply_symm_apply (r i)
    have hcomp := printedPreparedBareBranch_complement_perm v T
    change ((planeInternalSlots (P v)).map T).Perm (planeInternalSlots (P (v.trans T.toEmbedding))) at hcomp
    rw [hv] at hcomp
    have h₀ := (hcomp.filter (fun i => black i == false)).length_eq
    have h₁ := (hcomp.filter (fun i => black i == true)).length_eq
    simp only [List.filter_map, List.length_map] at h₀ h₁
    have hB : ((planeInternalSlots (P v)).filter (fun i => (black ∘ T) i == false)).length =
        ((planeInternalSlots (P v)).filter (fun i => (black ∘ T) i == true)).length :=
      h₀.trans (hr.trans h₁.symm)
    obtain ⟨S, π, hm, he⟩ :=
      printedPreparedBareBranch_retainedEmbedding_exists (by omega : 0 < s + 1) children (black ∘ T) v hB
    refine ⟨⟨⟨S, π⟩, hm⟩, Subtype.ext ?_⟩
    change (S.retainedEmbedding π).trans T.toEmbedding = r
    rw [he, hv]
  have hzero (r : J) (hr : ¬ bal r) : F r = 0 := by
    have hY (v : PlaneSlot (fun i => (children i).degree)) :
        Y v = printedPreparedBarePlacedSite children t v + u 0 := by
      rcases v with ⟨i,j⟩
      revert j
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        change u 0 + (children 0).sites j = 0 + (children 0).sites j + u 0
        rw [zero_add, add_comm]
      · intro j
        change u i.succ + (children i.succ).sites j =
          u i.succ - u 0 + (children i.succ).sites j + u 0
        abel
    have hb : black = (fun b => chartSiteParity (printedPreparedBarePlacedSite children t b + u 0) == 0) :=
      funext fun b => congrArg (fun v => chartSiteParity v == 0) (hY b)
    have h := printedPreparedBareBranchFastWeight_eq_zero_of_placedImbalance children t (u 0) r
    change ¬ (((planeInternalSlots (P r)).filter (fun i => black i == false)).length =
      ((planeInternalSlots (P r)).filter (fun i => black i == true)).length) at hr
    rw [hb] at hr
    exact mul_eq_zero_of_left (h hr) _
  calc
    _ = ∑ p : I, if M p then F (R p) else 0 := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← mul_assoc, ← mul_assoc]
      exact (printedPreparedBareBranchPlacementTerm_signed_row hs D q S π u σ).2
    _ = ∑ p : {p : I // M p}, F (R p.val) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun _ => Finset.mem_filter_univ _) _
    _ = ∑ r : {r : J // bal r}, F r.val :=
      (Equiv.ofBijective e ⟨hI, hSurj⟩).sum_comp (fun r : {r : J // bal r} => F r.val)
    _ = ∑ r : J, F r := by
      rw [← Finset.sum_subtype (Finset.univ.filter bal) (fun _ => Finset.mem_filter_univ _) F]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr =>
        hzero r (fun hb => hr ((Finset.mem_filter_univ _).mpr hb))

end TiltedIsing.Impl.Reference.GMT17Printed
