-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentOccurrences
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchPlacement
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBlockSwap
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentOccurrences
import Mathlib.Tactic

/-! # Complete occurrence orders of prepared branch words -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The canonical data at the complete field counts of the prepared words
and the external field count of the tested packet. -/
abbrev PrintedPreparedBranchSector {r : ℕ} (degree : Fin r → ℕ) (d : ℕ) :=
  {A : JetKernelOneStepColorDatum r //
    A.degree = (fun i => 2 * degree i) ∧ A.external = 2 * d + 2}

/-- Fix the original complete degrees and use their increasing slot
indices to reassemble the actual canonical occurrence tuple. -/
@[expose] noncomputable def printedPreparedBranchSlots {r : ℕ}
    {degree : Fin r → ℕ} {d : ℕ} (A : PrintedPreparedBranchSector degree d) :
    (Σ i : Fin r, Fin (2 * (degree i + 1))) ≃
      Fin (A.val.pairs + A.val.pairs + A.val.external) :=
  (Equiv.sigmaCongrRight fun i => finCongr
    (by simp only [A.val.length, A.property.1, Nat.mul_add, Nat.mul_one])).trans
    A.val.family.wordSlotsEquiv

/-- Reassembling an original prepared slot into the complete canonical tuple
preserves its child owner. -/
theorem PrintedPreparedBranchSector.owner_slot {r d : ℕ}
    {degree : Fin r → ℕ} (A : PrintedPreparedBranchSector degree d)
    (i : Fin r) (j : Fin (2 * (degree i + 1))) :
    A.val.family.owner (printedPreparedBranchSlots A ⟨i, j⟩) = i := by
  let hl : 2 * (degree i + 1) = (A.val.family.words i).length := by
    simp only [A.val.length, A.property.1, Nat.mul_add, Nat.mul_one]
  change A.val.family.owner ((A.val.family.words i).get (Fin.cast hl j)) = i
  exact A.val.family.support i _ (List.get_mem _ _)

/-- The original retained subset at each prepared child is precisely the
preimage of the retained block of the complete canonical tuple. -/
theorem PrintedPreparedBranchSector.retained_iff_slot {r d : ℕ}
    {degree : Fin r → ℕ} (A : PrintedPreparedBranchSector degree d)
    (i : Fin r) (j : Fin (2 * (degree i + 1))) :
    let h : 2 * (degree i + 1) = A.val.degree i + 2 := by
      simp only [A.property.1, Nat.mul_add, Nat.mul_one]
    Fin.cast h j ∈ (A.val.selection i).val ↔
      A.val.pairs + A.val.pairs ≤ (printedPreparedBranchSlots A ⟨i, j⟩).val := by
  intro h
  let a := A.val
  let color := fun i j => jetKernelOneStepColorRepresentative (a.color i j)
  let role := jetKernelOneStepInputRole a.selection color
  let E := firstTreeBalancedRoleEnum role a.balanced
  let v := printedPreparedBranchSlots A ⟨i, j⟩
  let u : JetKernelOneStepInputSlots (fun k => a.degree k + 2) := ⟨i, Fin.cast h j⟩
  have he : E v = jetKernelOneStepInputEnum _ u := by
    let hl : 2 * (degree i + 1) = (a.family.words i).length :=
      h.trans (a.length i).symm
    change E ((a.family.words i).get (Fin.cast hl j)) = _
    simp only [a, JetKernelOneStepColorDatum.family, jetKernelOneStepColorFamily,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
      List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    change E (E.symm (jetKernelOneStepInputEnum _ ⟨i, Fin.cast h j⟩)) = _
    exact E.apply_symm_apply _
  have hv : ∀ k : Fin (a.pairs + a.pairs + a.external),
      role (E k) = .external ↔ a.pairs + a.pairs ≤ k.val := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_)
    · refine Fin.addCases (fun b => ?_) (fun w => ?_) k
      · change role (E (Fin.castAdd a.external (Fin.castAdd a.pairs b))) = .external ↔ _
        have hb := firstTreeBalancedRoleEnum_black role a.balanced b
        change role (E (Fin.castAdd a.external (Fin.castAdd a.pairs b))) = .fastBlack at hb
        rw [hb]
        simp only [Fin.val_castAdd, reduceCtorEq, false_iff]
        omega
      · change role (E (Fin.castAdd a.external (Fin.natAdd a.pairs w))) = .external ↔ _
        have hw := firstTreeBalancedRoleEnum_white role a.balanced w
        change role (E (Fin.castAdd a.external (Fin.natAdd a.pairs w))) = .fastWhite at hw
        rw [hw]
        simp only [Fin.val_castAdd, Fin.val_natAdd, reduceCtorEq, false_iff]
        omega
    · change role (E (Fin.natAdd (a.pairs + a.pairs) k)) = .external ↔ _
      have hk := firstTreeBalancedRoleEnum_external role a.balanced k
      change role (E (Fin.natAdd (a.pairs + a.pairs) k)) = .external at hk
      rw [hk]
      simp only [Fin.val_natAdd, true_iff]
      omega
  refine (a.original_external_iff u).symm.trans ?_
  rw [← he]
  exact hv v

/-- The canonical mask, in the original slot coordinates of the prepared degree. -/
@[expose] def PrintedPreparedBranchSector.originalBlack {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d)
    (b : PlaneSlot degree) : Bool :=
  S.val.color b.1 (Fin.cast (by simp only [S.property.1, Nat.mul_add, Nat.mul_one]) b.2)

/-- External slots in the chart's alternating average, restored to the
ordered packets and the original prepared word coordinates. -/
@[expose] noncomputable def PrintedPreparedBranchSector.retainedEmbedding {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) :
    Fin (2 * (d + 1)) ↪ PlaneSlot degree :=
  ((finCongr (by rw [S.property.2, Nat.mul_add, Nat.mul_one])).trans π.symm).toEmbedding.trans
    ((Fin.natAddEmb (S.val.pairs + S.val.pairs)).trans (printedPreparedBranchSlots S).symm.toEmbedding)

/-- The exterior permutation orders the selected original occurrences
without changing their retained subset. -/
theorem PrintedPreparedBranchSector.mem_retainedEmbedding {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external))
    (i : Fin r) (j : Fin (2 * (degree i + 1))) :
    let h : 2 * (degree i + 1) = S.val.degree i + 2 := by
      simp only [S.property.1, Nat.mul_add, Nat.mul_one]
    (⟨i, j⟩ : PlaneSlot degree) ∈ Set.range (S.retainedEmbedding π) ↔
      Fin.cast h j ∈ (S.val.selection i).val := by
  intro h
  have hS := S.retained_iff_slot i j
  change Fin.cast h j ∈ (S.val.selection i).val ↔
    S.val.pairs + S.val.pairs ≤ (printedPreparedBranchSlots S ⟨i, j⟩).val at hS
  rw [hS]
  let E := printedPreparedBranchSlots S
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
theorem PrintedPreparedBranchSector.eq_of_originalBlack_and_retained {r d : ℕ}
    {degree : Fin r → ℕ} (S T : PrintedPreparedBranchSector degree d)
    (hc : S.originalBlack = T.originalBlack)
    (hR : ∀ i (j : Fin (2 * (degree i + 1))),
      let hS : 2 * (degree i + 1) = S.val.degree i + 2 := by
        simp only [S.property.1, Nat.mul_add, Nat.mul_one]
      let hT : 2 * (degree i + 1) = T.val.degree i + 2 := by
        simp only [T.property.1, Nat.mul_add, Nat.mul_one]
      Fin.cast hS j ∈ (S.val.selection i).val ↔ Fin.cast hT j ∈ (T.val.selection i).val) :
    S = T := by
  apply Subtype.ext
  have he : S.val.degree = T.val.degree := S.property.1.trans T.property.1.symm
  obtain ⟨⟨hS, s, sr, ss, sc, sb, sn, se⟩, hs, hNS⟩ := S
  obtain ⟨⟨hT, t, tr, ts, tc, tb, tn, te⟩, ht, hNT⟩ := T
  change s = t at he
  subst t
  let hlen (i : Fin r) : 2 * (degree i + 1) = s i + 2 := by
    have h := congrFun (show s = (fun i => 2 * degree i) from hs) i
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
theorem printedPreparedBranch_retainedEmbedding_injective {r d : ℕ}
    {degree : Fin r → ℕ} (black : PlaneSlot degree → Bool) :
    Function.Injective fun p : {p : (Σ S : PrintedPreparedBranchSector degree d,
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
    have he := congrArg (fun f : Fin (2 * (d + 1)) ↪ PlaneSlot degree =>
      f (c.symm i)) h
    change (printedPreparedBranchSlots S).symm
        (Fin.natAdd _ (π.symm (c (c.symm i)))) =
      (printedPreparedBranchSlots S).symm (Fin.natAdd _ (τ.symm (c (c.symm i)))) at he
    rw [Equiv.apply_symm_apply] at he
    exact (Fin.natAddEmb _).injective ((printedPreparedBranchSlots S).symm.injective he)
  have hπ : π = τ := congrArg Equiv.symm hInv
  subst τ
  rfl

/-- Each balanced printed selection of the original prepared occurrences
has one retained ordering in its actual canonical branch datum. -/
theorem printedPreparedBranch_canonicalRetainedOrder
    {r d : ℕ} (hr : 0 < r) (degree : Fin r → ℕ)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (black : PlaneSlot degree → Bool) :
    let P : PlaneWickDatum r d := ⟨degree, R, fun _ => (0, 0)⟩
    ∀ hbalance : ((planeInternalSlots P).filter fun i => black i == false).length =
        ((planeInternalSlots P).filter fun i => black i == true).length,
    let A := preparedParentCanonicalDatum P hr black hbalance
    let he : A.external = 2 * (d + 1) := (preparedParentCanonicalDatum_counts P hr black hbalance).2
    let S : PrintedPreparedBranchSector degree d := ⟨A, rfl, he⟩
    let E := printedPreparedBranchSlots S
    let f : Fin (2 * (d + 1)) ↪ PlaneSlot degree :=
      (finCongr he.symm).toEmbedding.trans
        ((Fin.natAddEmb (A.pairs + A.pairs)).trans E.symm.toEmbedding)
    ∃! π : Equiv.Perm (Fin (2 * (d + 1))), ∀ i, f (π i) = R i := by
  intro P hbalance A he S E f
  apply preparedParentRetainedOrder_existsUnique
  ext u
  rcases u with ⟨i, j⟩
  have hsel := preparedParentSelections_mem P (⟨i, Fin.cast (preparedParentDegree_length P i).symm j⟩ :
    JetKernelOneStepInputSlots (fun i => 2 * P.degree i + 2))
  change Fin.cast (preparedParentDegree_length P i).symm j ∈ (A.selection i).val ↔
    (⟨i, j⟩ : PlaneSlot P.degree) ∈ Set.range R at hsel
  have hrole := S.retained_iff_slot i j
  change Fin.cast (preparedParentDegree_length P i).symm j ∈ (A.selection i).val ↔
    A.pairs + A.pairs ≤ (E ⟨i, j⟩).val at hrole
  rw [← hsel, hrole]
  constructor
  · intro h
    let u := E ⟨i, j⟩
    change A.pairs + A.pairs ≤ u.val at h
    have hu : u.val < A.pairs + A.pairs + A.external := u.isLt
    let l : Fin A.external := ⟨u.val - (A.pairs + A.pairs), by omega⟩
    have hl : Fin.natAdd (A.pairs + A.pairs) l = u := Fin.ext (Nat.add_sub_of_le h)
    refine ⟨Fin.cast he l, ?_⟩
    change E.symm (Fin.natAdd (A.pairs + A.pairs) (Fin.cast he.symm (Fin.cast he l))) = _
    rw [Fin.cast_cast, Fin.cast_eq_self, hl, E.symm_apply_apply]
  · rintro ⟨l, hl⟩
    have hl' : Fin.natAdd (A.pairs + A.pairs) (Fin.cast he.symm l) = E ⟨i, j⟩ := by
      change E.symm (Fin.natAdd (A.pairs + A.pairs) (Fin.cast he.symm l)) = ⟨i, j⟩ at hl
      exact (E.apply_symm_apply _).symm.trans (congrArg E hl)
    have h := congrArg Fin.val hl'
    simp only [Fin.val_natAdd] at h
    omega

/-- A balanced retained embedding of the original occurrences gives a
sector and a packet permutation for the same complete physical mask. -/
theorem printedPreparedBranch_retainedEmbedding_exists {r d : ℕ}
    (hr : 0 < r) (degree : Fin r → ℕ)
    (black : PlaneSlot degree → Bool)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
    let P : PlaneWickDatum r d := ⟨degree, R, fun _ => (0, 0)⟩
    ((planeInternalSlots P).filter (fun i => black i == false)).length =
      ((planeInternalSlots P).filter (fun i => black i == true)).length →
    ∃ (S : PrintedPreparedBranchSector degree d) (π : Equiv.Perm (Fin S.val.external)),
      S.originalBlack = black ∧ S.retainedEmbedding π = R := by
  intro P hb
  let A := preparedParentCanonicalDatum P hr black hb
  let he := (preparedParentCanonicalDatum_counts P hr black hb).2
  let S : PrintedPreparedBranchSector degree d :=
    ⟨A, rfl, he.trans (by rw [Nat.mul_add, Nat.mul_one])⟩
  let c : Fin (2 * (d + 1)) ≃ Fin A.external := finCongr he.symm
  obtain ⟨τ, hτ, _⟩ := printedPreparedBranch_canonicalRetainedOrder hr degree R black hb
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
    change (printedPreparedBranchSlots S).symm (Fin.natAdd _ (π.symm (c i))) = R i
    rw [hπ]
    exact hτ i

/-- The two canonical fast blocks recover the original complete-word mask
at the same occurrences as the actual replica owners. -/
theorem PrintedPreparedBranchSector.originalBlack_fast {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d) :
    let A := S.val
    let E := printedPreparedBranchSlots S
    (∀ i : Fin A.pairs, S.originalBlack (E.symm (Fin.castAdd A.external (Fin.castAdd A.pairs i))) = true) ∧
    (∀ i : Fin A.pairs, S.originalBlack (E.symm (Fin.castAdd A.external (Fin.natAdd A.pairs i))) = false) := by
  classical
  intro A E
  let color := fun i j => jetKernelOneStepColorRepresentative (A.color i j)
  let role := jetKernelOneStepInputRole A.selection color
  let N := firstTreeBalancedRoleEnum role A.balanced
  let hlen (i : Fin r) : 2 * (degree i + 1) = A.degree i + 2 := by
    have h := congrFun S.property.1 i
    dsimp only [A]
    rw [h, Nat.mul_add, Nat.mul_one]
  have hs (v : Fin r) (t : Fin (2 * (degree v + 1))) :
      N (E ⟨v, t⟩) = jetKernelOneStepInputEnum _ ⟨v, Fin.cast (hlen v) t⟩ := by
    let hl := (hlen v).trans (A.length v).symm
    change N ((A.family.words v).get (Fin.cast hl t)) = _
    simp only [A, JetKernelOneStepColorDatum.family, jetKernelOneStepColorFamily,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
      List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    exact N.apply_symm_apply _
  have hw (v : Fin r) (t : Fin (2 * (degree v + 1))) :
      role (N (E ⟨v,t⟩)) = if Fin.cast (hlen v) t ∈ (A.selection v).val then .external
        else if S.originalBlack ⟨v,t⟩ then .fastBlack else .fastWhite := by
    rw [hs]
    unfold role jetKernelOneStepInputRole
    rw [Equiv.symm_apply_apply]
    change (if Fin.cast (hlen v) t ∈ (A.selection v).val then FirstTreeFieldRole.external else
      if (jetKernelOneStepColorRepresentative (S.originalBlack ⟨v,t⟩)).1.val % 2 = 0
      then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
    cases S.originalBlack ⟨v,t⟩ <;> simp [jetKernelOneStepColorRepresentative]
  let roleAt (p : PlaneSlot degree) : FirstTreeFieldRole :=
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
theorem printedPreparedBranch_fastOrdering {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin r) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external)) :
    let T := Equiv.sigmaCongrRight σ
    let R := (S.retainedEmbedding π).trans T.toEmbedding
    let P : PlaneWickDatum r d := ⟨degree, R, fun _ => (0, 0)⟩
    let A := S.val
    let E := printedPreparedBranchSlots S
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

/-- The concatenated canonical words enumerate the printed input slots
in their original lexicographic order. -/
theorem PrintedPreparedBranchSector.slots_map_words {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d) :
    (planeSlots degree).map (printedPreparedBranchSlots S) =
      (((Finset.univ.sort (· ≤ ·)).map S.val.family.words).flatten) := by
  let E := printedPreparedBranchSlots S
  rw [Fin.sort_univ]
  change ((List.finRange r).flatMap fun i =>
    (List.finRange (2 * (degree i + 1))).map (Sigma.mk i)).map E = _
  rw [List.map_flatMap]
  change ((List.finRange r).map (fun i =>
    ((List.finRange (2 * (degree i + 1))).map (Sigma.mk i)).map E)).flatten = _
  congr 1
  apply List.map_congr_left
  intro i _
  let h : 2 * (degree i + 1) = (S.val.family.words i).length := by
    simp only [S.val.length, S.property.1, Nat.mul_add, Nat.mul_one]
  simp only [List.finRange, List.map_ofFn]
  change List.ofFn (fun j => (S.val.family.words i).get (Fin.cast h j)) = _
  exact (List.ofFn_congr h.symm (S.val.family.words i).get).symm.trans (List.ofFn_get _)

/-- The canonical complete-word permutation is exactly the lexicographic
printed input enumeration followed by the actual occurrence map. -/
theorem PrintedPreparedBranchSector.wordPermutation {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d) :
    let A := S.val
    let l := planeSlots degree
    let p := gaussianOccurrencePermutation _ A.family.partition
    let E := printedPreparedBranchSlots S
    let h : l.length = A.pairs + A.pairs + A.external := by
      have he := congrArg List.length S.slots_map_words
      rw [List.length_map] at he
      exact he.trans (A.family.partition.length_eq.trans List.length_finRange)
    ∀ i, p i = E (l.get (Fin.cast h.symm i)) := by
  intro A l p E h i
  let N := A.pairs + A.pairs + A.external
  let p' : Equiv.Perm (Fin N) := p
  let E' : PlaneSlot degree → Fin N := E
  have h₁ : List.ofFn p' = l.map E' :=
    (gaussianOccurrencePermutation_ofFn _ A.family.partition).trans S.slots_map_words.symm
  have h₂ : l.map E' = List.ofFn (E' ∘ l.get) := by
    rw [← List.map_ofFn, List.ofFn_get]
  have h₃ : List.ofFn (E' ∘ l.get) = List.ofFn (fun j : Fin N => E' (l.get (Fin.cast h.symm j))) :=
    List.ofFn_congr h (E' ∘ l.get)
  exact congrFun (List.ofFn_inj.mp (h₁.trans (h₂.trans h₃))) i

/-- The complete word permutations and the chart's retained
permutation together give exactly the printed external shuffle and the
reordering of the actual fast complement. The pair normalization is
the same on both sides. -/
theorem printedPreparedBranch_wickSign_transport {r d : ℕ}
    {degree : Fin r → ℕ} (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin r) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external))
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
    let A := S.val
    let P : PlaneWickDatum r d := ⟨degree, R, fun _ => (0, 0)⟩
    let fast := planeInternalSlots P
    let E := printedPreparedBranchSlots S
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

end TiltedIsing.Impl.Reference.GMT17Printed
