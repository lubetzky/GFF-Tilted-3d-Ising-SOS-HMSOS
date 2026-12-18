-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedSector
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointChartSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowForm
import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Tactic

/-! # Group complete shell-one branch rows by datum and charge -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The sector row only uses the zero jet and the datum's actual charge
mask. The independent charge and position sums are absolutely convergent. -/
theorem printedPreparedMixed_sectorPacket_tsum_eq_chargeRows {r d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ) (h : Hist (j + 1))
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) (q : Probe l (2 * (d + 1))) :
    let A := S.val
    let U := Fin (A.pairs + A.pairs + A.external)
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j s w z (trees i)
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let row := printedPreparedBranchPacketRow ((chartTwoStartUnitCandidate D).pair h) L A
      (fun k => preparedParentCellProbe D q (c k)) π
    let B := {β : U → Fin 4 // S.originalBlack =
      fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0}
    Summable row →
    (∑' v, row v) = ∑ β : B, ∑' x : U → Fin 2 → ℤ,
      row (fun k => ((β.val k, JetMultiIndex.zero), (x k 0, x k 1))) := by
  classical
  intro A U L c row B hs
  let E : ((U → JetLeg) × (U → Position)) ≃ (U → JetLeg × Position) :=
    ⟨fun p k => (p.1 k, p.2 k), fun v => (fun k => (v k).1, fun k => (v k).2),
      fun _ => rfl, fun _ => rfl⟩
  let e := printedPreparedBranchSlots S
  let label (β : B) (k : U) : JetLeg := (β.val k, JetMultiIndex.zero)
  have hinj : Function.Injective label := by
    intro β γ H
    exact Subtype.ext (funext fun k => congrArg Prod.fst (congrFun H k))
  let F (l : U → JetLeg) := ∑' x : U → Position, row (E (l, x))
  have hzero (l : U → JetLeg) (hl : l ∉ Set.range label) (x : U → Position) :
      row (E (l, x)) = 0 := by
    have H : ∃ i, jetKernelOneStepMaskedInput A.family A.mask L i
        (fun k => l ((A.family.words i).get k)) (fun k => x ((A.family.words i).get k)) = 0 := by
      by_cases hz : ∀ k, (l k).2 = JetMultiIndex.zero
      · let β : U → Fin 4 := fun k => (l k).1
        have hm : ¬ S.originalBlack = fun u => (β (e u)).val % 2 == 0 := by
          intro h
          exact hl ⟨⟨β, h⟩, funext fun k => Prod.ext rfl (hz k).symm⟩
        obtain ⟨⟨i, k⟩, hk⟩ := Function.ne_iff.mp hm
        have len : (A.family.words i).length = 2 * (degree i + 1) := by
          simp only [A, S.val.length, S.property.1, Nat.mul_add, Nat.mul_one]
        let k' := Fin.cast len.symm k
        have he : (A.family.words i).get k' = e ⟨i, k⟩ := rfl
        have hmask : ¬ A.mask i (fun b => l ((A.family.words i).get b)) := by
          intro h
          apply hk
          have hv := h k'
          change (β ((A.family.words i).get k')).val % 2 = 0 ↔
            A.color i (Fin.cast (A.length i) k') = true at hv
          rw [he] at hv
          unfold PrintedPreparedBranchSector.originalBlack
          simp only [k', Fin.cast_cast] at hv
          exact Bool.eq_iff_iff.mpr (hv.symm.trans beq_iff_eq.symm)
        exact ⟨i, ite_eq_right hmask⟩
      · obtain ⟨k, hk⟩ := not_forall.mp hz
        let i := A.family.owner k
        have hj : ¬ ∀ b : Fin (A.family.words i).length,
            (l ((A.family.words i).get b)).2 = JetMultiIndex.zero := by
          intro h
          exact hk (by simpa only [i, A.family.get_wordSlot k] using h (A.family.wordSlot k))
        have H : ∀ n (hn : 2 ≤ n) (α : Fin n → JetLeg) (x : Fin n → Position),
            (¬ ∀ i, (α i).2 = JetMultiIndex.zero) → (L i).value n α x = 0 := by
          intro n hn α x h
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          exact sampledChild_value_zero_of_jet D a j s w z (trees i) m α h x
        have hn : 2 ≤ (A.family.words i).length := by rw [A.length]; omega
        refine ⟨i, ?_⟩
        unfold jetKernelOneStepMaskedInput
        rw [H _ hn _ _ hj, ite_self]
    obtain ⟨i, hi⟩ := H
    have hp : jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask L)
        (E (l, x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    have H (m v : ℂ) : jetKernelOneStepInputProduct A.family
        (jetKernelOneStepMaskedInput A.family A.mask L) (E (l, x)) * m * v = 0 := by
      rw [hp, zero_mul, zero_mul]
    exact H _ _
  have hE : Summable (fun v => row (E v)) := hs.comp_injective E.injective
  have hF (l : U → JetLeg) (hl : l ∉ Set.range label) : F l = 0 :=
    (tsum_congr (hzero l hl)).trans tsum_zero
  calc
    _ = ∑ l, F l := by
      rw [← E.tsum_eq row, hE.tsum_prod' hE.prod_factor, tsum_fintype]
    _ = ∑ l ∈ Finset.univ.image label, F l := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => hF l ?_
      rintro ⟨β, rfl⟩
      exact hl (Finset.mem_image.mpr ⟨β, Finset.mem_univ _, rfl⟩)
    _ = ∑ β : B, F (label β) := Finset.sum_image (fun _ _ _ _ h => hinj h)
    _ = _ := Finset.sum_congr rfl fun β _ => by
      let ex := Equiv.arrowCongr' (Equiv.refl U) (finTwoArrowEquiv ℤ)
      exact (ex.tsum_eq (fun x => row (E (label β, x)))).symm

theorem printedPreparedShellOne_sectorPacket_tsum_eq_chargeRows {r d : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (h : Hist 1)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree 0)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) (q : Probe 2 (2 * (d + 1))) :
    let s : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let A := S.val
    let U := Fin (A.pairs + A.pairs + A.external)
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a 0 s w z (trees i)
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let row := printedPreparedBranchPacketRow ((chartTwoStartUnitCandidate D).pair h) L A
      (fun k => preparedParentCellProbe D q (c k)) π
    let B := {β : U → Fin 4 // S.originalBlack =
      fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0}
    Summable row →
    (∑' v, row v) = ∑ β : B, ∑' x : U → Fin 2 → ℤ,
      row (fun k => ((β.val k, JetMultiIndex.zero), (x k 0, x k 1))) := by
  intro s A U L c row B hs
  exact printedPreparedMixed_sectorPacket_tsum_eq_chargeRows D a s w z h trees S π q hs

/-- At fixed input and output field counts the canonical sector contains
only finitely many retained subsets and charge masks. -/
@[instance_reducible] noncomputable def printedPreparedBranchSectorFintype {r : ℕ} (hr : 0 < r)
    (degree : Fin r → ℕ) (d : ℕ) : Fintype (PrintedPreparedBranchSector degree d) := by
  let f := fun i : Fin r => 2 * degree i
  let I := Σ e : {e // e ∈ jetKernelOneStepRetainedBox f},
    Σ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
      JetKernelOneStepColorFiber f e.val S
  let E := jetKernelOneStepCanonicalEquiv hr
  let F (x : I) : JetKernelOneStepColorDatum r := E.symm ⟨f, x⟩
  let J := {x : I // (F x).external = 2 * d + 2}
  let G (x : J) : PrintedPreparedBranchSector degree d := ⟨F x.val, rfl, x.property⟩
  apply Fintype.ofSurjective G
  rintro ⟨A, hA, hN⟩
  generalize hx : E A = y
  rcases y with ⟨k, x⟩
  have hk : k = f := (congrArg Sigma.fst hx).symm.trans hA
  subst k
  have hF : F x = A := (congrArg E.symm hx).symm.trans (E.symm_apply_apply A)
  exact ⟨⟨x, (congrArg JetKernelOneStepColorDatum.external hF).trans hN⟩, Subtype.ext hF⟩

/-- Putting the canonical datum first reindexes the same complete charge
assignments. The inverse restores the original label at each permuted
child occurrence. -/
@[expose] noncomputable def printedPreparedBranch_chargeSectorEquiv {r d : ℕ}
    {degree : Fin r → ℕ} (T : Equiv.Perm (PlaneSlot degree)) :
    (Σ α : PlaneSlot degree → Fin 4,
      {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
        p.1.originalBlack = fun u => (α (T u)).val % 2 == 0}) ≃
    (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external) ×
      {β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4 //
        S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0}) where
  toFun p :=
    let S := p.2.val.1
    ⟨S, p.2.val.2, ⟨p.1 ∘ T ∘ (printedPreparedBranchSlots S).symm,
      by
        have h := p.2.property
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h⟩⟩
  invFun p :=
    let S := p.1
    ⟨p.2.2.val ∘ printedPreparedBranchSlots S ∘ T.symm, ⟨⟨S, p.2.1⟩,
      by
        have h := p.2.2.property
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h⟩⟩
  left_inv := by
    rintro ⟨α, ⟨⟨S, π⟩, hm⟩⟩
    have h : (α ∘ T ∘ (printedPreparedBranchSlots S).symm) ∘
        printedPreparedBranchSlots S ∘ T.symm = α := by
      funext u
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    refine Sigma.ext h (Subtype.heq_iff_coe_eq ?_ |>.mpr rfl)
    intro p
    change (p.1.originalBlack = fun u =>
      (((α ∘ T ∘ (printedPreparedBranchSlots S).symm) ∘
        printedPreparedBranchSlots S ∘ T.symm) (T u)).val % 2 == 0) ↔
      (p.1.originalBlack = fun u => (α (T u)).val % 2 == 0)
    rw [h]
  right_inv := by
    rintro ⟨S, π, β, hm⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext ?_)))
    funext k
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem sum_sigma_prod_complex {I : Type*} [Fintype I]
    {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
    (H : (Σ i, P i × Q i) → ℂ) :
    (∑ u, H u) = ∑ i, ∑ p, ∑ q, H ⟨i, p, q⟩ := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type (fun v => H ⟨i, v⟩)

/-- The fixed printed point placement can be summed in canonical datum
order for each choice of incoming permutations. The masks restrict the
complete charge assignments while the signed moment stays inside the
position sum. -/
theorem printedPreparedPointForestRow_eq_datumChargeSums_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (degree : Fin (r + 2) → ℕ) (majorana : PlaneSlot degree → Fin 4)
    (offset : PlaneSlot degree → Position)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) :
    let sectorFintype := printedPreparedBranchSectorFintype (by omega : 0 < r + 2) degree d
    let T := Equiv.sigmaCongrRight σ
    let F (u : PlaneSlot degree) :=
      printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))
    printedPreparedPointForestRowOn (j := j) D (KernelChart.z h) degree majorana offset q c x =
      c * ∑ S : PrintedPreparedBranchSector degree d,
        ∑ π : Equiv.Perm (Fin S.val.external),
        ∑ β : {β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4 //
          S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0},
        ∑' v, printedPreparedBranchOccurrenceRow D h S σ π
          (β.val ∘ printedPreparedBranchSlots S ∘ T.symm) F q v := by
  classical
  intro sectorFintype T F
  let A (α : PlaneSlot degree → Fin 4) :=
    {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
      p.1.originalBlack = fun u => (α (T u)).val % 2 == 0}
  let B (S : PrintedPreparedBranchSector degree d) :=
    {β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4 //
      S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0}
  let (α : PlaneSlot degree → Fin 4) : Fintype (A α) := inferInstanceAs (Fintype
    {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
      p.1.originalBlack = fun u => (α (T u)).val % 2 == 0})
  let (S : PrintedPreparedBranchSector degree d) : Fintype (B S) := inferInstanceAs (Fintype
    {β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4 //
      S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0})
  let e := printedPreparedBranch_chargeSectorEquiv (d := d) T
  let G (v : Σ α, A α) :=
    ∑' y, printedPreparedBranchOccurrenceRow D h v.2.val.1 σ v.2.val.2 v.1 F q y
  let H (v : Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external) × B S) :=
    ∑' y, printedPreparedBranchOccurrenceRow D h v.1 σ v.2.1
      (v.2.2.val ∘ printedPreparedBranchSlots v.1 ∘ T.symm) F q y
  rw [printedPreparedPointForestRow_eq_chartOccurrence_sum_of_packet_le D hj h hz degree majorana offset σ hjl q c x]
  apply congrArg (c * ·)
  change (∑ α, ∑' p : A α, G ⟨α, p⟩) = _
  calc
    _ = ∑ α, ∑ p : A α, G ⟨α, p⟩ :=
      Finset.sum_congr rfl fun α _ => tsum_fintype _
    _ = ∑ v : Σ α, A α, G v := (Fintype.sum_sigma G).symm
    _ = ∑ v : Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external) × B S,
          H v := (Fintype.sum_equiv e.symm H G (fun _ => rfl)).symm
    _ = _ := sum_sigma_prod_complex H

/-- The fixed printed point placement can be summed in canonical datum
order for each choice of incoming permutations. The masks restrict the
complete charge assignments while the signed moment stays inside the
position sum. -/
theorem printedPreparedPointForestRow_eq_datumChargeSums {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (degree : Fin (r + 2) → ℕ) (majorana : PlaneSlot degree → Fin 4)
    (offset : PlaneSlot degree → Position)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) :
    let sectorFintype := printedPreparedBranchSectorFintype (by omega : 0 < r + 2) degree d
    let T := Equiv.sigmaCongrRight σ
    let F (u : PlaneSlot degree) :=
      printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))
    printedPreparedPointForestRow D (KernelChart.z h) degree majorana offset q c x =
      c * ∑ S : PrintedPreparedBranchSector degree d,
        ∑ π : Equiv.Perm (Fin S.val.external),
        ∑ β : {β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4 //
          S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0},
        ∑' v, printedPreparedBranchOccurrenceRow D h S σ π
          (β.val ∘ printedPreparedBranchSlots S ∘ T.symm) F q v :=
  printedPreparedPointForestRow_eq_datumChargeSums_of_packet_le D hj h hz degree majorana offset σ
    (Nat.le_succ _) q c x

end TiltedIsing.Impl.Reference.GMT17Printed
