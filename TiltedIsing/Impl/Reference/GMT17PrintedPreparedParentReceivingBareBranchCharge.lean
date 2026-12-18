-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchAnchor
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchPacket
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePhysicalDet
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeRows
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopKineticPermutation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentOccurrences
import Mathlib.Tactic

/-! # Signed fast charge contraction at a fixed bare branch placement -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Changing the ordering within either fast block moves its owner and line
entry together. The compensating sign holds for the whole connected
coefficient by applying the determinant identity inside each replica. -/
theorem printedPreparedBareBranch_fastPerm_sign_replica
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (B W : Fin m → V) (M : Matrix (Fin m) (Fin m) ℂ)
    (σ τ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign (Equiv.sumCongr σ τ) : ℤ) : ℂ) *
      gaussianReplicaConnectedMoment (B ∘ σ) (W ∘ τ) (M.submatrix σ τ) =
      gaussianReplicaConnectedMoment B W M := by
  unfold gaussianReplicaConnectedMoment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  let F := gaussianReplicaMatrix P B W M
  have h := orderedFastPerm_sign_det m F σ τ
  change ((Equiv.Perm.sign (Equiv.sumCongr σ τ) : ℤ) : ℂ) * (F.submatrix σ τ).det = F.det at h
  change _ * ((wickPartitionCoefficient P : ℝ) • (F.submatrix σ τ).det) =
    (wickPartitionCoefficient P : ℝ) • F.det
  simp only [Complex.real_smul, mul_left_comm _ ((wickPartitionCoefficient P : ℝ) : ℂ), h]

/-- Summing the restored fast charges at a joint placement gives the
directed physical replica determinant. The replica mask is retained at
every entry. Thus the charge sum preserves connectedness and the signs. -/
theorem printedPreparedBareBranch_chargeReplica_at_placement (D : InfraredShellData)
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (B W : Fin m → V) (x y : Fin m → Position) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let G (α β : Fin m → Fin 4) := Matrix.of fun i j =>
      chartConstantSiteVector (x i) (α i) * chartConstantSiteVector (y j) (β j) *
        g (chartZeroJetSite (α i) (chartSiteCell (x i)))
          (chartZeroJetSite (β j) (chartSiteCell (y j)))
    (∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4, gaussianReplicaConnectedMoment B W (G α β)) =
      gaussianReplicaConnectedMoment B W (Matrix.of fun i j =>
        if chartSiteParity (x i) = 0 ∧ chartSiteParity (y j) = 1
        then planeTopPhysicalLine (x i - y j) else 0) := by
  intro g G
  let T (α β : Fin m → Fin 4) (P : Setoid V) :=
    (wickPartitionCoefficient P : ℝ) • (gaussianReplicaMatrix P B W (G α β)).det
  unfold gaussianReplicaConnectedMoment
  change (∑ α, ∑ β, ∑ P, T α β P) = _
  have hswap : (∑ α, ∑ β, ∑ P, T α β P) = ∑ P, ∑ α, ∑ β, T α β P := by
    calc
      _ = ∑ α, ∑ P, ∑ β, T α β P :=
        Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [T, Complex.real_smul, ← Finset.mul_sum]
  apply congrArg (((wickPartitionCoefficient P : ℝ) : ℂ) * ·)
  let F (i j : Fin m) (α β : Fin 4) :=
    if P (B i) (W j) then chartConstantSiteVector (x i) α * chartConstantSiteVector (y j) β *
      g (chartZeroJetSite α (chartSiteCell (x i))) (chartZeroJetSite β (chartSiteCell (y j))) else 0
  change (∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
    (Matrix.of fun i j => F i j (α i) (β j)).det) = _
  rw [det_sum_fastColors]
  apply congrArg Matrix.det
  ext i j
  change (∑ α : Fin 4, ∑ β : Fin 4, F i j α β) = _
  by_cases h : P (B i) (W j)
  · simp only [F, h, ite_true, gaussianReplicaMatrix, Matrix.of_apply]
    exact printedPreparedBare_topDirectedLine_eq D (x i) (y j)
  · simp [F, h, gaussianReplicaMatrix]

/-- For a physically balanced fast complement the original signed
printed branch weight equals the charge sum of the actual chart replica
determinants, with the sign of the fast permutation and the unchanged
external shuffle. The covariance is evaluated at the same positions
as the retained packet product. -/
theorem printedPreparedBareBranchFastWeight_eq_chargeReplica
    (D : InfraredShellData) {s d m : ℕ} (children : Fin (s + 1) → BareEndpoint)
    (t : Fin s → Position)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)) :
    let A : PlaneWickDatum (s + 1) d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    ∀ (b w : Fin m → PlaneSlot A.degree)
      (σ : Equiv.Perm (Fin (planeInternalSlots A).length)),
      List.ofFn ((planeInternalSlots A).get ∘ σ) = List.ofFn b ++ List.ofFn w →
      (planeInternalSlots A).isEmpty = false →
      (∀ i, chartSiteParity (printedPreparedBarePlacedSite children t (b i)) = 0) →
      (∀ i, chartSiteParity (printedPreparedBarePlacedSite children t (w i)) = 1) →
    let x := fun i => printedPreparedBarePlacedSite children t (b i)
    let y := fun i => printedPreparedBarePlacedSite children t (w i)
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let G (α β : Fin m → Fin 4) := Matrix.of fun i j =>
      chartConstantSiteVector (x i) (α i) * chartConstantSiteVector (y j) (β j) *
        g (chartZeroJetSite (α i) (chartSiteCell (x i)))
          (chartZeroJetSite (β j) (chartSiteCell (y j)))
    printedPreparedBareBranchFastWeight children t R =
      (planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization m) *
        ∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
          gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w) (G α β) := by
  intro A b w σ hσ hfast hb hw x y g G
  let F := bareFieldAt ∘ printedPreparedBarePlacedSite children t
  have hskew (i j) : planeFieldCovariance (dressedLine 0 0) (F i) (F j) =
      -planeFieldCovariance (dressedLine 0 0) (F j) (F i) := by
    simp only [F, Function.comp_apply, covariance_bareFieldAt]
    rw [← neg_sub, planeTopPhysicalLine_neg]
  have hsame (i j : Fin m) : planeFieldCovariance (dressedLine 0 0) (F (b i)) (F (b j)) = 0 := by
    simp only [F, Function.comp_apply, covariance_bareFieldAt]
    apply topPhysicalLine_zero_of_same_parity
    have h₁ := hb i
    have h₂ := hb j
    simp only [chartSiteParity, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ ⊢
    omega
  have he := preparedParent_groupedPfaffian_eq_replica_of_reorder (dressedLine 0 0)
    Sigma.fst _ F b w σ hσ hskew hsame
  change (if (planeInternalSlots A).isEmpty then 0 else
    planeExternalSign A * planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst
      (planeInternalSlots A) F) = _
  rw [hfast]
  simp only [Bool.false_eq_true, ite_false]
  rw [he, printedPreparedBareBranch_chargeReplica_at_placement]
  have hMatrix :
      (Matrix.of fun i j => planeFieldCovariance (dressedLine 0 0) (F (b i)) (F (w j))) =
        (Matrix.of fun i j => if chartSiteParity (x i) = 0 ∧ chartSiteParity (y j) = 1
          then planeTopPhysicalLine (x i - y j) else 0) := by
    ext i j
    simp only [F, x, y, Function.comp_apply, Matrix.of_apply, covariance_bareFieldAt,
      hb, hw, and_self, ite_true]
  rw [hMatrix]
  ring

/-- A physical fast complement with unequal numbers of black and white
occurrences contributes zero to the original signed branch, on the same
relative placement and before the retained packets are summed. -/
theorem printedPreparedBareBranchFastWeight_eq_zero_of_unbalanced
    {s d : ℕ} (children : Fin (s + 1) → BareEndpoint) (t : Fin s → Position)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree)) :
    let A : PlaneWickDatum (s + 1) d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    let black := fun i => chartSiteParity (printedPreparedBarePlacedSite children t i) == 0
    ((planeInternalSlots A).filter black).length ≠
      ((planeInternalSlots A).filter (fun i => !black i)).length →
      printedPreparedBareBranchFastWeight children t R = 0 := by
  intro A black hbal
  let x := printedPreparedBarePlacedSite children t
  let F := bareFieldAt ∘ x
  have hskew (i j) : planeFieldCovariance (dressedLine 0 0) (F i) (F j) =
      -planeFieldCovariance (dressedLine 0 0) (F j) (F i) := by
    simp only [F, Function.comp_apply, covariance_bareFieldAt]
    rw [← neg_sub, planeTopPhysicalLine_neg]
  have hsame (i j) (h : black i = black j) :
      planeFieldCovariance (dressedLine 0 0) (F i) (F j) = 0 := by
    simp only [F, Function.comp_apply, covariance_bareFieldAt]
    apply topPhysicalLine_zero_of_same_parity
    change (chartSiteParity (x i) == 0) = (chartSiteParity (x j) == 0) at h
    have hp : chartSiteParity (x i) = chartSiteParity (x j) := by
      by_cases hi : chartSiteParity (x i) = 0
      · exact hi.trans (beq_iff_eq.mp (h.symm.trans (beq_iff_eq.mpr hi))).symm
      · have hj : chartSiteParity (x j) ≠ 0 :=
          fun hj => hi (beq_iff_eq.mp (h.trans (beq_iff_eq.mpr hj)))
        unfold chartSiteParity at hi hj ⊢
        omega
    simp only [chartSiteParity, Prod.fst_sub, Prod.snd_sub] at hp ⊢
    omega
  have hz := preparedParentConnectedPfaffian_eq_zero_of_fastImbalance A black
    (dressedLine 0 0) F hskew hsame hbal
  change (if (planeInternalSlots A).isEmpty then 0 else
    planeExternalSign A * planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst
      (planeInternalSlots A) F) = 0
  rw [hz, mul_zero, ite_self]

/-- In a complete chart packet row, the actual bare coefficient restricts
all derivative labels to zero. After the retained permutation the probe
fixes the retained charges. The remaining finite charge sum is therefore
over the original fast block, with the connected replica unchanged. -/
theorem printedPreparedTopBranchPacketRow_tsum_eq_fastCharges_of_summable
    {r n : ℕ} (D : InfraredShellData) (a : ℝ) (children : Fin r → BareEndpoint)
    (A : JetKernelOneStepColorDatum r) (hA : A.external = n + 2) (q : Probe 1 (n + 2))
    (π : Equiv.Perm (Fin A.external))
    (h : Summable (printedPreparedTopBranchPacketRow D a children A
      (fun j => preparedParentCellProbe D q (Fin.cast hA j)) π)) :
    let F := printedPreparedTopBranchPacketRow D a children A
      (fun j => preparedParentCellProbe D q (Fin.cast hA j)) π
    let m := A.pairs + A.pairs
    let α (b : Fin m → Fin 4) := Fin.append b (fun j => q.color (Fin.cast hA (π j)))
    (∑' v, F v) = ∑ b : Fin m → Fin 4, ∑' x : Fin (m + A.external) → Position,
      F (fun j => ((α b j, JetMultiIndex.zero), x j)) := by
  intro F m α
  let N := m + A.external
  let E : ((Fin N → JetLeg) × (Fin N → Position)) ≃ (Fin N → JetLeg × Position) :=
    ⟨fun p i => (p.1 i, p.2 i), fun p => (fun i => (p i).1, fun i => (p i).2),
      fun _ => rfl, fun _ => rfl⟩
  have hE : Summable (F ∘ E) := h.comp_injective E.injective
  rw [← E.tsum_eq F]
  change (∑' p, (F ∘ E) p) = _
  rw [hE.tsum_prod' hE.prod_factor, tsum_fintype]
  let L (b : Fin m → Fin 4) (j : Fin N) : JetLeg := (α b j, JetMultiIndex.zero)
  have hL : Function.Injective L := by
    intro b c hbc
    funext j
    simpa only [L, α, Fin.append_left] using congrArg Prod.fst (congrFun hbc (Fin.castAdd A.external j))
  have hzero (l : Fin N → JetLeg) (hl : l ∉ Set.range L) (x : Fin N → Position) :
      F (E (l, x)) = 0 := by
    by_cases hj : ∀ j, (l j).2 = JetMultiIndex.zero
    · have hColor : ∃ j : Fin A.external,
          q.color (Fin.cast hA (π j)) ≠ (l (Fin.natAdd m j)).1 := by
        by_contra hn
        push Not at hn
        apply hl
        refine ⟨fun j => (l (Fin.castAdd A.external j)).1, funext (Fin.addCases ?_ ?_)⟩
        · intro j
          exact Prod.ext (by simp only [L, α, Fin.append_left]) (hj _).symm
        · intro j
          exact Prod.ext (by simpa only [L, α, Fin.append_right] using hn j) (hj _).symm
      obtain ⟨j, hjcolor⟩ := hColor
      let φ := preparedParentCellProbe D q
      let ψ : JetLowFamily (chartCellSamplingRadius D 1) A.external := fun j => φ (Fin.cast hA j)
      have hpacket :
          ψ.jetValue (π j) (l (Fin.natAdd m j)) (x (Fin.natAdd m j)) = 0 := by
        rw [show l (Fin.natAdd m j) = (_, JetMultiIndex.zero) from Prod.ext rfl (hj _)]
        exact bareOrdered_packet_wrongColor D q _ _ _ hjcolor
      have hp : (∏ i, ψ.jetValue (π i) (l (Fin.natAdd m i)) (x (Fin.natAdd m i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hpacket
      change _ * _ * (∏ i, ψ.jetValue (π i) (l (Fin.natAdd m i)) (x (Fin.natAdd m i))) = 0
      rw [hp, mul_zero]
    · obtain ⟨j, hj⟩ := not_forall.mp hj
      let i := A.family.owner j
      have hs : ¬ ∀ b : Fin (A.family.words i).length,
          (l ((A.family.words i).get b)).2 = JetMultiIndex.zero := by
        intro h'
        exact hj (by simpa only [i, A.family.get_wordSlot j] using h' (A.family.wordSlot j))
      have hK : (printedPreparedBareTerm a (children i)).value (A.family.words i).length
          (fun b => l ((A.family.words i).get b)) (fun b => x ((A.family.words i).get b)) = 0 := by
        have hBare : (chartCellBare a).value (A.family.words i).length
            (fun b => l ((A.family.words i).get b)) (fun b => x ((A.family.words i).get b)) = 0 := by
          unfold chartCellBare
          exact ite_eq_right hs
        simp only [printedPreparedBareTerm, hBare, ite_self]
      have hp : (∏ i, jetKernelOneStepMaskedInput A.family A.mask
          (fun i => printedPreparedBareTerm a (children i)) i
          (fun b => l ((A.family.words i).get b)) (fun b => x ((A.family.words i).get b))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [jetKernelOneStepMaskedInput, hK, ite_self]
      change (∏ i, jetKernelOneStepMaskedInput A.family A.mask
        (fun i => printedPreparedBareTerm a (children i)) i
        (fun b => l ((A.family.words i).get b)) (fun b => x ((A.family.words i).get b))) * _ * _ = 0
      rw [hp, zero_mul, zero_mul]
  let A' (l : Fin N → JetLeg) := ∑' x : Fin N → Position, (F ∘ E) (l, x)
  change (∑ l, A' l) = _
  have hz (l : Fin N → JetLeg) (hl : l ∉ Set.range L) : A' l = 0 := by
    simp only [A', Function.comp_apply, hzero l hl, tsum_zero]
  calc
    _ = ∑ l ∈ Finset.univ.image L, A' l := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => hz l ?_
      rintro ⟨b, rfl⟩
      exact hl (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    _ = _ := Finset.sum_image (fun _ _ _ _ h' => hL h')

/-- Reassembling an original bare slot into the complete canonical tuple
preserves its child owner. -/
theorem PrintedPreparedBareBranchSector.owner_slot {r d : ℕ}
    {children : Fin r → BareEndpoint} (A : PrintedPreparedBareBranchSector children d)
    (i : Fin r) (j : Fin (2 * ((children i).degree + 1))) :
    A.val.family.owner (printedPreparedBareBranchSlots A ⟨i, j⟩) = i := by
  let hl : 2 * ((children i).degree + 1) = (A.val.family.words i).length := by
    simp only [A.val.length, A.property.1, Nat.mul_add, Nat.mul_one]
  change A.val.family.owner ((A.val.family.words i).get (Fin.cast hl j)) = i
  exact A.val.family.support i _ (List.get_mem _ _)

/-- The original retained subset at each bare child is precisely the
preimage of the retained block of the complete canonical tuple. -/
theorem PrintedPreparedBareBranchSector.retained_iff_slot {r d : ℕ}
    {children : Fin r → BareEndpoint} (A : PrintedPreparedBareBranchSector children d)
    (i : Fin r) (j : Fin (2 * ((children i).degree + 1))) :
    let h : 2 * ((children i).degree + 1) = A.val.degree i + 2 := by
      simp only [A.property.1, Nat.mul_add, Nat.mul_one]
    Fin.cast h j ∈ (A.val.selection i).val ↔
      A.val.pairs + A.val.pairs ≤ (printedPreparedBareBranchSlots A ⟨i, j⟩).val := by
  intro h
  let a := A.val
  let color := fun i j => jetKernelOneStepColorRepresentative (a.color i j)
  let role := jetKernelOneStepInputRole a.selection color
  let E := firstTreeBalancedRoleEnum role a.balanced
  let v := printedPreparedBareBranchSlots A ⟨i, j⟩
  let u : JetKernelOneStepInputSlots (fun k => a.degree k + 2) := ⟨i, Fin.cast h j⟩
  have he : E v = jetKernelOneStepInputEnum _ u := by
    let hl : 2 * ((children i).degree + 1) = (a.family.words i).length :=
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

/-- The complete raw chart branch on the fixed contour address can be
read as its finite canonical sector sum with only the fast charges free.
The surviving factorials are the branch insertion, the external low
form, and the original complete input degrees. -/
theorem printedPreparedTopBranchFibre_hasSum_fastCharges (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
      ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (d : ℕ) (q : Probe 1 (2 * (d + 1))),
        let O := printedPreparedTopOutput D a
        let τ : ShellTree 0 := ⟨k + 1, children⟩
        let φ := preparedParentCellProbe D q
        let N := 2 * d + 2
        letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children d
        HasSum (fun i : {i : O.Ix // printedPreparedTopTree D a i = τ} =>
          (O.term i.val).lowForm (2 * d) φ)
          (∑ S : PrintedPreparedBareBranchSector children d,
            let A := S.val
            let ψ : JetLowFamily (chartCellSamplingRadius D 1) A.external :=
              fun j => φ (Fin.cast S.property.2 j)
            let m := A.pairs + A.pairs
            (((k + 2).factorial : ℂ)⁻¹ * printedPreparedFibreFactor N *
              ((∏ i, ((2 * ((children i).degree + 1)).factorial : ℂ))⁻¹ * A.family.wickSign)) *
              ∑ π : Equiv.Perm (Fin A.external), (Equiv.Perm.sign π : ℂ) *
                ∑ b : Fin m → Fin 4, ∑' x : Fin (m + A.external) → Position,
                  printedPreparedTopBranchPacketRow D a children A ψ π
                    (fun j => ((Fin.append b (fun l => q.color (Fin.cast S.property.2 (π l))) j,
                      JetMultiIndex.zero), x j))) := by
  obtain ⟨r, hr, H⟩ := printedPreparedTopBranch_lowForm_eq_packetRows D
  refine ⟨r, hr, ?_⟩
  intro a ha k children d q O τ φ N
  letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children d
  have h := printedPreparedTopBranchFibre_hasSum_sector D a k children d q
  refine Eq.subst (motive := fun v => HasSum
    (fun i : {i : O.Ix // printedPreparedTopTree D a i = τ} =>
      (O.term i.val).lowForm (2 * d) φ) v) ?_ h
  refine Finset.sum_congr rfl fun S _ => ?_
  let A := S.val
  have hn : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hD : ((N.factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization A.family) =
      (∏ i, ((2 * ((children i).degree + 1)).factorial : ℂ))⁻¹ := by
    change (N.factorial : ℂ)⁻¹ * ((A.external.factorial : ℂ) /
      ∏ i, ((A.family.words i).length.factorial : ℂ)) = _
    have hE : A.external = N := S.property.2
    have hLength (i : Fin (k + 2)) : (A.family.words i).length = 2 * ((children i).degree + 1) := by
      simp only [A, S.val.length, S.property.1, Nat.mul_add, Nat.mul_one]
    simp only [hE, hLength, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hTest := H a ha k (2 * d) children A S.property.2 q
  refine hTest.2.trans ?_
  rw [hD]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  exact congrArg ((Equiv.Perm.sign π : ℂ) * ·)
    (printedPreparedTopBranchPacketRow_tsum_eq_fastCharges_of_summable D a children A
      S.property.2 q π (hTest.1 π))

/-- Each balanced printed selection of the original bare occurrences
has one retained ordering in its actual canonical branch datum. -/
theorem printedPreparedBareBranch_canonicalRetainedOrder
    {r d : ℕ} (hr : 0 < r) (children : Fin r → BareEndpoint)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree))
    (black : PlaneSlot (fun i => (children i).degree) → Bool) :
    let P : PlaneWickDatum r d := ⟨fun i => (children i).degree, R, fun _ => (0, 0)⟩
    ∀ hbalance : ((planeInternalSlots P).filter fun i => black i == false).length =
        ((planeInternalSlots P).filter fun i => black i == true).length,
    let A := preparedParentCanonicalDatum P hr black hbalance
    let he : A.external = 2 * (d + 1) := (preparedParentCanonicalDatum_counts P hr black hbalance).2
    let S : PrintedPreparedBareBranchSector children d := ⟨A, rfl, he⟩
    let E := printedPreparedBareBranchSlots S
    let f : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (children i).degree) :=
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

end TiltedIsing.Impl.Reference.GMT17Printed
