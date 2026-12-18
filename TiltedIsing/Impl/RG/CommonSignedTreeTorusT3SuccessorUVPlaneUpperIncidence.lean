-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCoefficient
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneUpperOrder
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticSelfIncidence
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneUpperOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionDatumReadback

/-! # The original plane upper data selected by a labelled quartic order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

private def unaryInputSlotsEquiv (n : ℕ) :
    JetKernelOneStepInputSlots (fun _ : Fin 1 => n) ≃ Fin n where
  toFun := fun i => i.2
  invFun := fun j => ⟨0, j⟩
  left_inv := by
    rintro ⟨i, j⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  right_inv := fun _ => rfl

private theorem mem_upperSelection (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    j ∈ ({2, 3} : Finset (Fin 4)).map σ.symm.toEmbedding ↔ 2 ≤ (σ j).val := by
  have h : j ∈ ({2, 3} : Finset (Fin 4)).map σ.symm.toEmbedding ↔
      σ j ∈ ({2, 3} : Finset (Fin 4)) := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  rw [h]
  generalize σ j = k
  fin_cases k <;> decide

/-- The two original receiving occurrences in the unary upper datum. -/
@[expose] noncomputable def uvPlaneUpperSelection (σ : Equiv.Perm (Fin 4)) :
    JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2) :=
  fun _ => ⟨({2, 3} : Finset (Fin 4)).map σ.symm.toEmbedding,
    by rw [Finset.card_map]; change ({2, 3} : Finset (Fin 4)).card = 2; decide⟩

/-- The colour of each original upper input slot in the labelled order. -/
@[expose] def uvPlaneUpperColour (σ : Equiv.Perm (Fin 4)) (full : Fin 4 → JetLeg × Pt)
    (_ : Fin 1) (j : Fin 4) : Bool :=
  decide ((full (σ j)).1.1.val % 2 = 0)

/-- The unary complete input index in its four original word positions. -/
noncomputable def uvPlaneUpperInputEnum :
    Fin (Fintype.card (JetKernelOneStepInputSlots (fun _ : Fin 1 => 4))) ≃ Fin 4 :=
  (jetKernelOneStepInputEnum _).symm.trans (unaryInputSlotsEquiv 4)

/-- The black and white labels precede both receiving labels. -/
@[expose] def uvPlaneUpperLabelRole (k : Fin 4) : FirstTreeFieldRole :=
  if k = 0 then .fastBlack else if k = 1 then .fastWhite else .external

/-- The native role at an input position is the role of its ordered label. -/
theorem uvPlaneUpperCanonicalRole (σ : Equiv.Perm (Fin 4)) (full : Fin 4 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (i : Fin (Fintype.card (JetKernelOneStepInputSlots (fun _ : Fin 1 => 4)))) :
    jetKernelOneStepInputRole (uvPlaneUpperSelection σ)
      (fun v j => jetKernelOneStepColorRepresentative (uvPlaneUpperColour σ full v j)) i =
        uvPlaneUpperLabelRole (σ (uvPlaneUpperInputEnum i)) := by
  change (if uvPlaneUpperInputEnum i ∈ ({2, 3} : Finset (Fin 4)).map σ.symm.toEmbedding
    then FirstTreeFieldRole.external else
    if (jetKernelOneStepColorRepresentative (decide ((full (σ (uvPlaneUpperInputEnum i))).1.1.val % 2 = 0))).1.val % 2 = 0
      then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
  rw [if_congr (mem_upperSelection σ _) rfl rfl]
  generalize σ (uvPlaneUpperInputEnum i) = k
  fin_cases k <;> simp [uvPlaneUpperLabelRole, jetKernelOneStepColorRepresentative, hB, hW]

/-- The original canonical upper datum corresponding to a labelled order.
The retained subset consists of the preimages of labels two and three.
Every input colour, including those of the internal pair, comes from the
original ordered tuple. -/
@[expose] noncomputable def uvPlaneUpperDatum
    (σ : Equiv.Perm (Fin 4)) (full : Fin 4 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0) :
    {c : JetKernelOneStepCanonicalSelfIndex // c.datum.pairs = 1 ∧ c.datum.external = 2} := by
  let select := uvPlaneUpperSelection σ
  let colour := uvPlaneUpperColour σ full
  let role := jetKernelOneStepInputRole select
    (fun i j => jetKernelOneStepColorRepresentative (colour i j))
  have hroleB (i : Fin (Fintype.card (JetKernelOneStepInputSlots (fun _ : Fin 1 => 4)))) :
      role i = .fastBlack ↔ σ (uvPlaneUpperInputEnum i) = 0 := by
    rw [show role i = uvPlaneUpperLabelRole (σ (uvPlaneUpperInputEnum i)) from uvPlaneUpperCanonicalRole σ full hB hW i]
    unfold uvPlaneUpperLabelRole
    split_ifs <;> simp_all
  have hroleW (i : Fin (Fintype.card (JetKernelOneStepInputSlots (fun _ : Fin 1 => 4)))) :
      role i = .fastWhite ↔ σ (uvPlaneUpperInputEnum i) = 1 := by
    rw [show role i = uvPlaneUpperLabelRole (σ (uvPlaneUpperInputEnum i)) from uvPlaneUpperCanonicalRole σ full hB hW i]
    generalize σ (uvPlaneUpperInputEnum i) = k
    fin_cases k <;> decide
  have singletonRole {r : FirstTreeFieldRole} {k : Fin 4}
      (hr : ∀ i, role i = r ↔ σ (uvPlaneUpperInputEnum i) = k) : firstTreeRoleCount role r = 1 := by
    let e := (uvPlaneUpperInputEnum.trans σ).subtypeEquiv (p := fun i => role i = r)
      (q := fun j => j = k) hr
    have h := Fintype.card_congr e
    change firstTreeRoleCount role r = Fintype.card {j : Fin 4 // j = k} at h
    rw [h]
    letI uniqueSlot : Unique {j : Fin 4 // j = k} :=
      ⟨⟨k, rfl⟩, fun j => Subtype.ext j.property⟩
    exact Fintype.card_unique
  have hb := singletonRole hroleB
  have hw := singletonRole hroleW
  have he : firstTreeRoleCount role .external = 2 := by
    rw [jetKernelOneStepInputRole_external_count, Fin.sum_univ_one]
  let fiber : JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) select :=
    ⟨colour, hw.trans hb.symm, he.symm ▸ (by decide : 2 ≤ 2), fun _ => ⟨2, rfl⟩⟩
  let c : JetKernelOneStepCanonicalSelfIndex := ⟨2, ⟨0, by decide⟩, select, fiber⟩
  exact ⟨c, hb, he⟩

/-- The actual upper cut includes the datum for this order precisely
when the literal canonical index and the original internal tuple are
retained. Here the order is labelled before evaluating any sites. -/
theorem uvPlaneUpperDatum_mem_iff
    (F : PhysicalT3PlaneShellCutoff) (σ : Equiv.Perm (Fin 4)) (full : Fin 4 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0) :
    let c := (uvPlaneUpperDatum σ full hB hW).val
    let z (i : Fin (c.datum.pairs + c.datum.pairs)) :=
      full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·)
        (uvPlaneUpperDatum σ full hB hW).property.1
        (uvPlaneUpperDatum σ full hB hW).property.1) i))
    (c ∈ F.self ∧ z ∈ F.internal c.datum.pairs) ↔
      c ∈ F.self ∧ (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1 := by
  intro c z
  suffices ∀ (q : ℕ) (hq : q = 1),
      (fun i : Fin (q + q) => full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))) ∈
        F.internal q ↔ (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1 by
    exact and_congr_right fun _ => this _ (uvPlaneUpperDatum σ full hB hW).property.1
  intro q hq
  subst q
  rfl

/-- The actual native datum obtained from a four-slot order keeps the
original slot correspondence. The two internal slots map to labels
zero and one, respectively. The remaining slots map bijectively to
the prescribed receiving slots, regardless of coincidences of sites. -/
theorem uvPlaneUpperDatum_occurrenceEquiv
    (σ : Equiv.Perm (Fin 4)) (full : Fin 4 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0) :
    let d := (uvPlaneUpperDatum σ full hB hW).val.datum
    let hq := (uvPlaneUpperDatum σ full hB hW).property.1
    let hn := (uvPlaneUpperDatum σ full hB hW).property.2
    let hlen : (d.family.words 0).length = 4 := d.length 0
    ∃ e : Fin (d.pairs + d.pairs + d.external) ≃ Fin 4,
      (∀ j, e ((d.family.words 0).get j) = σ (Fin.cast hlen j)) ∧
      (∀ i : Fin (d.pairs + d.pairs), e (Fin.castAdd d.external i) =
        Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i)) ∧
      (∃ π : Fin d.external ≃ Fin 2, ∀ j,
        e (Fin.natAdd (d.pairs + d.pairs) j) = Fin.natAdd 2 (π j)) ∧
      d.mask 0 (fun j => (full (e ((d.family.words 0).get j))).1) := by
  intro d hq hn hlen
  let role := jetKernelOneStepInputRole (uvPlaneUpperSelection σ)
    (fun i j => jetKernelOneStepColorRepresentative (uvPlaneUpperColour σ full i j))
  let en : Fin (d.pairs + d.pairs + d.external) ≃ _ := firstTreeBalancedRoleEnum role d.balanced
  let e := en.trans (uvPlaneUpperInputEnum.trans σ)
  have hrole (j : Fin (d.pairs + d.pairs + d.external)) :
      role (en j) = uvPlaneUpperLabelRole (e j) :=
    uvPlaneUpperCanonicalRole σ full hB hW (en j)
  have hword (j : Fin (d.family.words 0).length) :
      e ((d.family.words 0).get j) = σ (Fin.cast hlen j) := by
    let E := jetKernelOneStepInputEnum (fun _ : Fin 1 => 4)
    let labels (i : Fin 4) := en.symm (E ⟨0, i⟩)
    have hwords : d.family.words 0 = List.ofFn labels :=
      List.map_ofFn (f := fun i : Fin 4 => E ⟨0, i⟩) (g := en.symm)
    have hget : (d.family.words 0).get j = labels (Fin.cast hlen j) := by
      have h : (fun k : Fin 4 => (d.family.words 0).get (Fin.cast hlen.symm k)) = labels :=
        List.ofFn_injective (((List.ofFn_congr hlen ((d.family.words 0).get)).symm.trans
          (List.ofFn_get _)).trans hwords)
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using congrFun h (Fin.cast hlen j)
    rw [hget]
    change σ (uvPlaneUpperInputEnum (en (en.symm (E ⟨0, Fin.cast hlen j⟩)))) = _
    rw [Equiv.apply_symm_apply]
    change σ ((unaryInputSlotsEquiv 4) (E.symm (E ⟨0, Fin.cast hlen j⟩))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hb (i : Fin d.pairs) : e (Fin.castAdd d.external (Fin.castAdd d.pairs i)) = 0 := by
    have h : uvPlaneUpperLabelRole (e (Fin.castAdd d.external (Fin.castAdd d.pairs i))) = .fastBlack :=
      (hrole _).symm.trans (firstTreeBalancedRoleEnum_black role d.balanced i)
    generalize e (Fin.castAdd d.external (Fin.castAdd d.pairs i)) = k at h ⊢
    fin_cases k <;> simp_all [uvPlaneUpperLabelRole]
  have hw (i : Fin d.pairs) : e (Fin.castAdd d.external (Fin.natAdd d.pairs i)) = 1 := by
    have h : uvPlaneUpperLabelRole (e (Fin.castAdd d.external (Fin.natAdd d.pairs i))) = .fastWhite :=
      (hrole _).symm.trans (firstTreeBalancedRoleEnum_white role d.balanced i)
    generalize e (Fin.castAdd d.external (Fin.natAdd d.pairs i)) = k at h ⊢
    fin_cases k <;> simp_all [uvPlaneUpperLabelRole]
  have hext (i : Fin d.external) : 2 ≤ (e (Fin.natAdd (d.pairs + d.pairs) i)).val := by
    have h : uvPlaneUpperLabelRole (e (Fin.natAdd (d.pairs + d.pairs) i)) = .external :=
      (hrole _).symm.trans (firstTreeBalancedRoleEnum_external role d.balanced i)
    generalize e (Fin.natAdd (d.pairs + d.pairs) i) = k at h ⊢
    fin_cases k <;> simp_all [uvPlaneUpperLabelRole]
  let p (i : Fin d.external) : Fin 2 := ⟨(e (Fin.natAdd (d.pairs + d.pairs) i)).val - 2,
    by have hi := (e (Fin.natAdd (d.pairs + d.pairs) i)).isLt; omega⟩
  have hp (i : Fin d.external) : e (Fin.natAdd (d.pairs + d.pairs) i) = Fin.natAdd 2 (p i) :=
    Fin.ext (by have := hext i; simp only [Fin.val_natAdd, p]; omega)
  have hpinj : Function.Injective p := by
    intro i j hij
    exact Fin.natAdd_injective _ _ (e.injective ((hp i).trans ((congrArg (Fin.natAdd 2) hij).trans (hp j).symm)))
  have hn' : d.external = 2 := hn
  have hq' : d.pairs = 1 := hq
  have hpbij : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr ⟨hpinj, by simp only [Fintype.card_fin, hn']⟩
  refine ⟨e, hword, ?_, ⟨Equiv.ofBijective p hpbij, hp⟩, ?_⟩
  · intro j
    refine Fin.addCases (m := d.pairs) (n := d.pairs) ?_ ?_ j
    · intro i
      have hi : i.val = 0 := by have := i.isLt; omega
      rw [hb]
      exact Fin.ext hi.symm
    · intro i
      have hi : i.val = 0 := by have := i.isLt; omega
      rw [hw]
      exact Fin.ext (by simp [hq', hi])
  · intro j
    change (full (e ((d.family.words 0).get j))).1.1.val % 2 = 0 ↔
      d.color 0 (Fin.cast (d.length 0) j) = true
    rw [hword]
    change (full (σ (Fin.cast hlen j))).1.1.val % 2 = 0 ↔
      decide ((full (σ (Fin.cast hlen j))).1.1.val % 2 = 0) = true
    simp

private theorem upperVertex_of_labels
    {q n : ℕ} (hq : q = 1) (hn : n = 2)
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (hlen : (a.words 0).length = 4)
    (mask : (Fin (a.words 0).length → JetLeg) → Prop)
    (full : Fin 4 → JetLeg × Pt) (σ : Equiv.Perm (Fin 4))
    (e : Fin (q + q + n) ≃ Fin 4)
    (hword : ∀ j, e ((a.words 0).get j) = σ (Fin.cast hlen j))
    (hpair : ∀ i : Fin (q + q), e (Fin.castAdd n i) =
      Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
    (π : Fin n ≃ Fin 2)
    (hout : ∀ j, e (Fin.natAdd (q + q) j) = Fin.natAdd 2 (π j))
    (hm : mask (fun j => (full (e ((a.words 0).get j))).1))
    (S : Finset (Fin (q + q) → JetLeg × Pt)) :
    let z (i : Fin (q + q)) := full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
    let u (i : Fin n) := full (Fin.natAdd 2 (Fin.cast hn i))
    ∀ (_ : z ∈ S),
      ∃ v : PhysicalT3ProductionVertex a [] S,
        v.2.2.1.val = z ∧
        mask (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0) ∧
        physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 = full ∘ σ ∘ Fin.cast hlen ∧
        (v.2.1.sign : ℂ) * a.wickSign = (σ.sign : ℂ) := by
  subst q n
  intro z u hz
  let v : PhysicalT3ProductionVertex a [] S :=
    ⟨Fin.elim0, π, ⟨z, hz⟩, unaryPlaneHistory a.blackVertex a.whiteVertex⟩
  have he : e = finSumFinEquiv.permCongr ((1 : Equiv.Perm (Fin 2)).sumCongr π) := by
    apply Equiv.ext
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_
    · intro i
      rw [hpair]
      simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.Perm.one_apply, finSumFinEquiv_apply_left,
        Fin.cast_eq_self]
    · intro j
      rw [hout]
      simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  have hσ : uvPlaneUnaryUpperOrder a π = σ := by
    apply Equiv.ext
    intro i
    unfold uvPlaneUnaryUpperOrder
    rw [Equiv.Perm.mul_apply, ← he, unaryWordOrder_apply a hlen, hword,
      Fin.cast_cast, Fin.cast_eq_self]
  have hY : physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 =
      full ∘ σ ∘ Fin.cast hlen := by
    rw [uvPlaneUnaryUpperOrder_childWord hlen v u]
    change Fin.append z u ∘ uvPlaneUnaryUpperOrder a π ∘ Fin.cast hlen = _
    rw [hσ]
    congr 2
    funext i
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
    · intro j
      exact Fin.append_left _ _ _
    · intro j
      exact Fin.append_right _ _ _
  refine ⟨v, rfl, ?_, hY, ?_⟩
  · have hm' : (fun j => (full (e ((a.words 0).get j))).1) =
        Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 := by
      funext j
      rw [hword, hY]
      rfl
    rwa [← hm']
  · change (Equiv.Perm.sign π : ℂ) * a.wickSign = _
    rw [← uvPlaneUnaryUpperOrder_sign, hσ]

/-- Every retained canonical upper order has a production address
with its actual unary history, sign and colour mask. The input tuple
is the same one on both sides of the original word readout. -/
theorem physicalT3_planeUpper_address_of_labels
    (F : PhysicalT3PlaneShellCutoff) (σ : Equiv.Perm (Fin 4)) (full : Fin 4 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (hc : (uvPlaneUpperDatum σ full hB hW).val ∈ F.self)
    (hz : (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1) :
    let c : ↥F.self := ⟨(uvPlaneUpperDatum σ full hB hW).val, hc⟩
    let d := c.val.datum
    let hq := (uvPlaneUpperDatum σ full hB hW).property.1
    let hn := (uvPlaneUpperDatum σ full hB hW).property.2
    let hlen : (d.family.words 0).length = 4 := d.length 0
    let z (i : Fin (d.pairs + d.pairs)) :=
      full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
    let u (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast hn i))
    ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
      v.2.2.1.val = z ∧
      d.mask 0 (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0) ∧
      physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 = full ∘ σ ∘ Fin.cast hlen ∧
      (v.2.1.sign : ℂ) * d.family.wickSign = (σ.sign : ℂ) := by
  intro c d hq hn hlen z u
  obtain ⟨e, hword, hpair, ⟨π, hout⟩, hm⟩ := uvPlaneUpperDatum_occurrenceEquiv σ full hB hW
  have hz' : z ∈ F.internal d.pairs :=
    ((uvPlaneUpperDatum_mem_iff F σ full hB hW).mpr ⟨hc, hz⟩).2
  exact upperVertex_of_labels hq hn d.family hlen (d.mask 0) full σ e hword hpair π hout hm
    (F.internal d.pairs) hz'

/-- Reading back the original slot blocks and the actual child mask
recovers the literal retained canonical datum. This uses slot labels
throughout, so coincidence of two field values does not create an
extra inverse address. -/
theorem uvPlaneUpperDatum_eq_of_slotReadback
    (c : JetKernelOneStepCanonicalSelfIndex) (hq : c.datum.pairs = 1) (hn : c.datum.external = 2)
    (σ : Equiv.Perm (Fin 4)) (full : Fin 4 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (e : Fin (c.datum.pairs + c.datum.pairs + c.datum.external) ≃ Fin 4)
    (he : ∀ i, c.datum.pairs + c.datum.pairs ≤ i.val ↔ 2 ≤ (e i).val)
    (hlen : (c.datum.family.words 0).length = 4)
    (hword : ∀ j, e ((c.datum.family.words 0).get j) = σ (Fin.cast hlen j))
    (hm : c.datum.mask 0 (fun j => (full (e ((c.datum.family.words 0).get j))).1)) :
    (uvPlaneUpperDatum σ full hB hW).val = c := by
  let d := c.datum
  let D := (uvPlaneUpperDatum σ full hB hW).val.datum
  have hdeg : d.degree = fun _ => 2 := by
    have h := d.total_degree
    have hq' : d.pairs = 1 := hq
    have hn' : d.external = 2 := hn
    simp only [Fin.sum_univ_one, hq', hn'] at h
    funext i
    rw [Subsingleton.elim i 0]
    omega
  have hdeg' : ∀ i, d.degree i + 2 = 4 := fun i => by rw [congrFun hdeg i]
  let f (i : Fin 1) := d.degree i + 2
  let E := jetKernelOneStepInputEnum f
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let A : Fin (d.pairs + d.pairs + d.external) ≃ _ :=
    firstTreeBalancedRoleEnum role d.balanced
  have hlabel (j : Fin (d.family.words 0).length) :
      A ((d.family.words 0).get j) = E ⟨0, Fin.cast (d.length 0) j⟩ := by
    let label (k : Fin (f 0)) := A.symm (E ⟨0, k⟩)
    have hw : d.family.words 0 = List.ofFn label :=
      List.map_ofFn (f := fun k : Fin (f 0) => E ⟨0, k⟩) (g := A.symm)
    have h : (fun k : Fin (f 0) => (d.family.words 0).get (Fin.cast (d.length 0).symm k)) = label :=
      List.ofFn_injective (((List.ofFn_congr (d.length 0) ((d.family.words 0).get)).symm.trans
        (List.ofFn_get _)).trans hw)
    have hj : (d.family.words 0).get j = label (Fin.cast (d.length 0) j) := by
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using congrFun h (Fin.cast (d.length 0) j)
    rw [hj]
    exact A.apply_symm_apply _
  have hExternal (i : Fin (d.pairs + d.pairs + d.external)) :
      role (A i) = .external ↔ d.pairs + d.pairs ≤ i.val := by
    refine Fin.addCases (m := d.pairs + d.pairs) (n := d.external) ?_ ?_ i
    · refine Fin.addCases (m := d.pairs) (n := d.pairs) ?_ ?_
      · intro j
        rw [show role (A (Fin.castAdd d.external (Fin.castAdd d.pairs j))) = .fastBlack from
          firstTreeBalancedRoleEnum_black role d.balanced j]
        have hj := j.isLt
        simp only [Fin.val_castAdd, reduceCtorEq, false_iff]
        omega
      · intro j
        rw [show role (A (Fin.castAdd d.external (Fin.natAdd d.pairs j))) = .fastWhite from
          firstTreeBalancedRoleEnum_white role d.balanced j]
        have hj := j.isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd, reduceCtorEq, false_iff]
        omega
    · intro j
      rw [show role (A (Fin.natAdd (d.pairs + d.pairs) j)) = .external from
        firstTreeBalancedRoleEnum_external role d.balanced j]
      simp only [Fin.val_natAdd, Nat.le_add_right]
  have hsel (k : Fin (f 0)) : k ∈ (d.selection 0).val ↔ 2 ≤ (σ (Fin.cast (hdeg' 0) k)).val := by
    let j := Fin.cast (d.length 0).symm k
    have hk : Fin.cast (d.length 0) j = k := Fin.ext rfl
    have hs : Fin.cast hlen j = Fin.cast (hdeg' 0) k := Fin.ext rfl
    calc
      _ ↔ role (E ⟨0, k⟩) = .external := (d.original_external_iff ⟨0, k⟩).symm
      _ ↔ role (A ((d.family.words 0).get j)) = .external := by rw [hlabel, hk]
      _ ↔ 2 ≤ (e ((d.family.words 0).get j)).val := (hExternal _).trans (he _)
      _ ↔ _ := by rw [hword, hs]
  have hcol (k : Fin (f 0)) : d.color 0 k = uvPlaneUpperColour σ full 0 (Fin.cast (hdeg' 0) k) := by
    let j := Fin.cast (d.length 0).symm k
    have hk : Fin.cast (d.length 0) j = k := Fin.ext rfl
    have hs : Fin.cast hlen j = Fin.cast (hdeg' 0) k := Fin.ext rfl
    have eq := hm j
    dsimp only at eq
    rw [hword, hs, hk] at eq
    exact Bool.eq_iff_iff.mpr (by simp only [uvPlaneUpperColour, decide_eq_true_eq]; exact eq.symm)
  apply canonicalSelf_datum_injective
  change D = d
  refine colorDatum_eq_of_fields D d hdeg.symm ?_ ?_
  · have hs {g : Fin 1 → ℕ} (h : g = fun _ => 2)
        (S : (i : Fin 1) → Finset (Fin (g i + 2)))
        (hS : ∀ j : Fin (g 0 + 2), j ∈ S 0 ↔
          2 ≤ (σ (Fin.cast (congrArg (· + 2) (congrFun h 0)) j)).val) :
        HEq (fun i => (uvPlaneUpperSelection σ i).val) S := by
      subst g
      apply heq_of_eq
      funext i
      rw [Subsingleton.elim i 0]
      ext j
      exact (mem_upperSelection σ j).trans (hS j).symm
    exact hs hdeg (fun i => (d.selection i).val) hsel
  · have hb {g : Fin 1 → ℕ} (h : g = fun _ => 2) (b : (i : Fin 1) → Fin (g i + 2) → Bool)
        (hcol' : ∀ j : Fin (g 0 + 2), b 0 j =
          uvPlaneUpperColour σ full 0 (Fin.cast (congrArg (· + 2) (congrFun h 0)) j)) :
        HEq (uvPlaneUpperColour σ full) b := by
      subst g
      apply heq_of_eq
      funext i
      rw [Subsingleton.elim i 0]
      funext j
      exact (hcol' j).symm
    exact hb hdeg d.color hcol

end TiltedIsing.Impl.RG.Packet3
