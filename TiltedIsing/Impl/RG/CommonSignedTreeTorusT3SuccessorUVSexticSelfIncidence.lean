-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticTestedWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticCorrectionCarrier
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionDatumReadback
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneWindowMass

/-! # Uniqueness of an ordered sextic placement in the native plane self cut -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- Lift an ordered sextic placement to the unique original child. -/
@[expose] def uvLiftSexticOrder (σ : Equiv.Perm (Fin 6)) {f : Fin 1 → ℕ}
    (h : ∀ i, f i = 6) : (Σ i : Fin 1, Fin (f i)) ≃ Fin 6 where
  toFun a := σ (Fin.cast (h a.1) a.2)
  invFun j := ⟨0, Fin.cast (h 0).symm (σ.symm j)⟩
  left_inv := by
    rintro ⟨i, j⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  right_inv := by intro j; simp

/-- One pair and four surviving slots determine the original unary input degree. -/
theorem uvSexticSelf_degree_eq (d : JetKernelOneStepColorDatum 1)
    (hq : d.pairs = 1) (ht : d.external = 4) : d.degree = fun _ => 4 := by
  have h := d.total_degree
  simp only [Fin.sum_univ_one, hq, ht] at h
  funext i
  rw [Subsingleton.elim i 0]
  omega

private theorem canonicalSelf_datum_injective :
    Function.Injective JetKernelOneStepCanonicalSelfIndex.datum := by
  rintro ⟨f, c, S, b⟩ ⟨f', c', S', b'⟩ h
  have hf : f = f' := congrArg (fun d : JetKernelOneStepColorDatum 1 => d.degree 0) h
  subst f'
  have he : f - c.val = f - c'.val :=
    congrArg (fun d : JetKernelOneStepColorDatum 1 => d.retained 0) h
  have hc : c = c' := by
    apply Subtype.ext
    have h₁ := Finset.mem_range.mp c.property
    have h₂ := Finset.mem_range.mp c'.property
    omega
  subst c'
  have hS : S = S' := by
    have hh := congrArg (fun d : JetKernelOneStepColorDatum 1 =>
      fun i => Finset.image Fin.val (d.selection i).val) h
    funext i
    apply Subtype.ext
    have hh' : (S i).val.image Fin.val = (S' i).val.image Fin.val := congrFun hh i
    exact (Finset.image_injective Fin.val_injective) hh'
  subst S'
  have hb : b = b' := by
    apply Subtype.ext
    -- Pull the colours back at a numerically specified position.
    funext i j
    have hh := congrArg (fun d : JetKernelOneStepColorDatum 1 =>
      fun (i : Fin 1) (k : ℕ) =>
        if hk : k < d.degree i + 2 then d.color i ⟨k, hk⟩ else false) h
    have hj := congrFun (congrFun hh i) j.val
    change (if hk : j.val < f + 2 then b.val i ⟨j.val, hk⟩ else false) =
      (if hk : j.val < f + 2 then b'.val i ⟨j.val, hk⟩ else false) at hj
    simpa only [dite_eq_left j.isLt, Fin.eta] using hj
  subst b'
  rfl

private theorem sexticOccurrenceLabel {q n : ℕ} (hq : q = 1) (hn : n = 4)
    {a : GaussianOccurrenceFamily (Fin 1) (q+q+n)} {R : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] R) (full : Fin 6 → JetLeg × Pt) :
    let z (i : Fin (q+q)) := full (Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
    let ext (i : Fin n) := full (Fin.natAdd 2 (Fin.cast hn i))
    v.2.2.1.val = z →
    ∃ e : Fin (q+q+n) ≃ Fin 6,
      (∀ j, q+q ≤ j.val ↔ 2 ≤ (e j).val) ∧
      (∀ i : Fin (q+q), e (Fin.castAdd n i) =
        Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) hq hq) i)) ∧
      (∀ i : Fin n, e (Fin.natAdd (q+q) i) = Fin.natAdd 2 (Fin.cast hn (v.2.1 i))) ∧
      physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v = full ∘ e := by
  subst q n
  intro z ext hz
  let e := finSumFinEquiv.permCongr ((Equiv.refl (Fin 2)).sumCongr v.2.1)
  have hfast (i : Fin 2) : e (Fin.castAdd 4 i) = Fin.castAdd 4 i := by
    simp only [e, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, finSumFinEquiv_apply_left]
  have hslow (i : Fin 4) : e (Fin.natAdd 2 i) = Fin.natAdd 2 (v.2.1 i) := by
    simp only [e, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  refine ⟨e, ?_, hfast, hslow, ?_⟩
  · intro j
    refine Fin.addCases (m := 2) (n := 4) (fun i => ?_) (fun i => ?_) j
    · rw [hfast]
    · rw [hslow]
      simp only [Fin.val_natAdd, Nat.le_add_right]
  · funext j
    refine Fin.addCases (m := 2) (n := 4) (fun i => ?_) (fun i => ?_) j
    · change Fin.append v.2.2.1.val (fun k => ext (v.2.1 k)) (Fin.castAdd 4 i) =
        full (e (Fin.castAdd 4 i))
      rw [Fin.append_left, hz, hfast]
      rfl
    · change Fin.append v.2.2.1.val (fun k => ext (v.2.1 k)) (Fin.natAdd 2 i) =
        full (e (Fin.natAdd 2 i))
      rw [Fin.append_right, hslow]
      rfl

private theorem sexticReadbackSign {q n : ℕ} (hq : q = 1) (hn : n = 4)
    (a : GaussianOccurrenceFamily (Fin 1) (q+q+n)) (h₆ : (a.words 0).length = 6)
    (p : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin 6))
    (e : Fin (q+q+n) ≃ Fin 6)
    (hfast : ∀ i : Fin (q+q), e (Fin.castAdd n i) =
      Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
    (hslow : ∀ i : Fin n, e (Fin.natAdd (q+q) i) = Fin.natAdd 2 (Fin.cast hn (p i)))
    (hword : ∀ j : Fin (a.words 0).length, e ((a.words 0).get j) = σ (Fin.cast h₆ j)) :
    (p.sign : ℂ) * a.wickSign = (σ.sign : ℂ) := by
  let ord := uvLiftSexticOrder σ (f := fun _ => 6) (fun _ => rfl)
  let π := p.trans (finCongr hn)
  have hperm : π.trans (finCongr hn.symm) = p := by
    apply Equiv.ext
    intro i
    exact Fin.ext rfl
  have horder : unarySexticOrder ord = σ := Equiv.ext fun _ => rfl
  have hsign := unarySexticAddress_sign hq hn a h₆ ord e π hfast hslow hword
  rw [hperm, horder] at hsign
  exact hsign

private theorem sexticReadback (d : JetKernelOneStepColorDatum 1)
    (hq : d.pairs = 1) (ht : d.external = 4)
    (F : PhysicalT3PlaneShellCutoff)
    (full : Fin 6 → JetLeg × Pt) (hinj : Function.Injective full)
    (hB : ∀ j, j.val < 1 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j, 1 ≤ j.val → j.val < 2 → (full j).1.1.val % 2 ≠ 0)
    (σ : Equiv.Perm (Fin 6))
    (v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs)) :
    let z (i : Fin (d.pairs+d.pairs)) :=
      full (Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
    let ext (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast ht i))
    v.2.2.1.val = z →
    d.mask 0 (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0) →
    (∀ j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0 j =
      full (σ (Fin.cast ((d.length 0).trans
        (congrArg (fun f : Fin 1 → ℕ => f 0 + 2) (uvSexticSelf_degree_eq d hq ht))) j))) →
    d = (physicalT3QuarticCorrectionDatum (r := 1) (q := 1) (by decide)
      (fun _ => 4) (fun _ => by decide) (uvLiftSexticOrder σ (f := fun _ => 6) (fun _ => rfl))
      (Prod.fst ∘ full) hB hW).val ∧
      (v.2.1.sign : ℂ) * d.family.wickSign = (σ.sign : ℂ) := by
  intro z ext hz hm hw
  obtain ⟨e, hblocks, hfast, hslow, hocc⟩ := sexticOccurrenceLabel hq ht v full hz
  have hdeg := uvSexticSelf_degree_eq d hq ht
  let order (f : Fin 1 → ℕ) (hf : ∀ i, f i + 2 = 6) :=
    uvLiftSexticOrder σ (f := fun i => f i + 2) hf
  have hcols (i : Fin 1) : d.mask i (fun j => (full (e ((d.family.words i).get j))).1) := by
    rw [Subsingleton.elim i 0]
    have hchild : (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext)
        (Prod.snd ∘ ext) v 0) = (fun j => (full (e ((d.family.words 0).get j))).1) :=
      funext fun j => congrArg Prod.fst (congrFun hocc ((d.family.words 0).get j))
    exact hchild ▸ hm
  have hword (i : Fin 1) (j : Fin (d.family.words i).length) :
      e ((d.family.words i).get j) = order d.degree (fun i =>
        congrArg (fun f : Fin 1 → ℕ => f i + 2) hdeg) ⟨i, Fin.cast (d.length i) j⟩ := by
    cases Subsingleton.elim i 0
    apply hinj
    have heval := congrFun hocc ((d.family.words 0).get j)
    exact heval.symm.trans (hw j)
  have hr := physicalT3_quarticCorrectionDatum_eq_of_slotReadback (q := 1) d
    (order d.degree (fun i => congrArg (fun f : Fin 1 → ℕ => f i + 2) hdeg))
    (fun j => (full j).1) hB hW e hblocks hword hcols
  have hnormalize (f : Fin 1 → ℕ) (hf : f = fun _ => 4) (hEven : ∀ i, Even (f i + 2)) :
      (physicalT3QuarticCorrectionDatum (r := 1) (q := 1) (by decide) f hEven
        (order f (fun i => congrArg (fun f : Fin 1 → ℕ => f i + 2) hf))
        (Prod.fst ∘ full) hB hW).val =
      (physicalT3QuarticCorrectionDatum (r := 1) (q := 1) (by decide)
        (fun _ => 4) (fun _ => by decide) (uvLiftSexticOrder σ (f := fun _ => 6) (fun _ => rfl))
        (Prod.fst ∘ full) hB hW).val := by
    subst f
    rfl
  refine ⟨hr.symm.trans (hnormalize d.degree hdeg d.even), ?_⟩
  let h₆ := (d.length 0).trans (congrArg (fun f : Fin 1 → ℕ => f 0 + 2) hdeg)
  have hword' (j : Fin (d.family.words 0).length) :
      e ((d.family.words 0).get j) = σ (Fin.cast h₆ j) :=
    (hword 0 j).trans (congrArg σ (Fin.ext rfl))
  exact sexticReadbackSign hq ht d.family h₆ v.2.1 σ e hfast hslow hword'

private theorem sexticVertex_unique {q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 1) (q+q+n)} {R : Finset (Fin (q+q) → JetLeg × Pt)}
    (ext : Fin n → JetLeg × Pt) (hinj : Function.Injective ext)
    (v v' : PhysicalT3ProductionVertex a [] R)
    (hw : physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0 =
      physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v' 0) : v = v' := by
  have hocc (j : Fin (q+q+n)) :
      physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v j =
      physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v' j := by
    obtain ⟨k, hk⟩ := a.exists_word_slot j
    have h : ∃ k : Fin (a.words 0).length, (a.words 0).get k = j := by
      rw [← Subsingleton.elim (a.owner j) (0 : Fin 1)]
      exact ⟨k, hk⟩
    obtain ⟨k, hk⟩ := h
    have hv := congrFun hw k
    change physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
        ((a.words 0).get k) =
      physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v'
        ((a.words 0).get k) at hv
    rw [hk] at hv
    exact hv
  have hp : v.2.1 = v'.2.1 := by
    apply Equiv.ext
    intro i
    have hi := hocc (Fin.natAdd (q+q) i)
    change Fin.append v.2.2.1.val (fun k => ext (v.2.1 k)) (Fin.natAdd (q+q) i) =
      Fin.append v'.2.2.1.val (fun k => ext (v'.2.1 k)) (Fin.natAdd (q+q) i) at hi
    rw [Fin.append_right, Fin.append_right] at hi
    exact hinj hi
  exact physicalT3_planeUnaryVertex_injective_orderedChild (Prod.fst ∘ ext) (Prod.snd ∘ ext)
    (Prod.ext hp hw)

private noncomputable def unaryPlaneHistory {q : ℕ} (b w : Fin q → Fin 1) :
    JetKernelOneStepWickHistories b w := by
  have htree : (∅ : Finset (ForestPair (Fin 1))) ∈ wickSpanningTrees := by
    apply Finset.mem_filter.mpr
    have hG : forestEdgeSetGraph (fun e : ForestPair (Fin 1) => e.1.1)
        (fun e => e.1.2) ∅ = ⊥ := by
      simp only [forestEdgeSetGraph, Finset.toList_empty, forestHistoryGraph]
    refine ⟨(mem_forestEdgeSets _ _ _).mpr (hG.symm ▸ SimpleGraph.isAcyclic_bot), ?_⟩
    rw [hG]
    ext i j
    rw [Subsingleton.elim j i]
    exact iff_of_true SimpleGraph.Reachable.rfl trivial
  let e : {S : Finset (ForestPair (Fin 1)) // S ∈ wickSpanningTrees} := ⟨∅, htree⟩
  have he : e.val.toList = [] := Finset.toList_empty
  refine ⟨e, ?_⟩
  change ↥(compatibleContractionHistories e.val.toList b w)
  rw [he]
  exact ⟨(), Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩

/-- The native plane self indices for one contraction with four receiving slots. -/
abbrev UVPlaneSexticSelfDatum (F : PhysicalT3PlaneShellCutoff) :=
  {c : ↥F.self // c.val.datum.pairs = 1 ∧ c.val.datum.external = 4}

/-- An original empty-word plane self datum and its actual lower production vertex. -/
abbrev UVPlaneSexticSelfAddress (F : PhysicalT3PlaneShellCutoff) :=
  Σ c : UVPlaneSexticSelfDatum F,
    PhysicalT3ProductionVertex c.val.val.datum.family [] (F.internal c.val.val.datum.pairs)

/-- Realization of a single sextic ordering on the native plane address.
The marked pair is the original internal tuple and the four receiving
slots stay in their prescribed order at the parent. -/
@[expose] def UVPlaneSexticSelfAddress.Realizes {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneSexticSelfAddress F) (full : Fin 6 → JetLeg × Pt)
    (σ : Equiv.Perm (Fin 6)) : Prop :=
  let d := a.1.val.val.datum
  let z (i : Fin (d.pairs+d.pairs)) :=
    full (Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) a.1.property.1 a.1.property.1) i))
  let ext (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast a.1.property.2 i))
  let h₆ := (d.length 0).trans (congrArg (fun f : Fin 1 → ℕ => f 0 + 2)
    (uvSexticSelf_degree_eq d a.1.property.1 a.1.property.2))
  a.2.2.2.1.val = z ∧
    d.mask 0 (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) a.2 0) ∧
    ∀ j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) a.2 0 j =
      full (σ (Fin.cast h₆ j))

private theorem sexticSelf_internal_mem {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneSexticSelfAddress F) (full : Fin 6 → JetLeg × Pt)
    (σ : Equiv.Perm (Fin 6)) (ha : a.Realizes full σ) :
    (full ∘ Fin.castAdd 4 : Fin 2 → JetLeg × Pt) ∈ F.internal 1 := by
  have hz := a.2.2.2.1.property
  rw [ha.1] at hz
  have castInternal (q : ℕ) (hq : q = 1)
      (h : (fun i : Fin (q+q) => full (Fin.castAdd 4
        (Fin.cast (congrArg₂ (· + ·) hq hq) i))) ∈ F.internal q) :
      (full ∘ Fin.castAdd 4 : Fin 2 → JetLeg × Pt) ∈ F.internal 1 := by
    subst q
    exact h
  exact castInternal _ a.1.property.1 hz

/-- One ordered permutation has exactly one native self address precisely
when the original canonical self datum and its marked internal tuple are
both retained. The criterion uses the independent plane cut itself. -/
theorem physicalT3_planeSexticSelf_existsUnique_address_iff
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 6 → JetLeg × Pt)
    (hinj : Function.Injective full)
    (hB : ∀ j, j.val < 1 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j, 1 ≤ j.val → j.val < 2 → (full j).1.1.val % 2 ≠ 0)
    (σ : Equiv.Perm (Fin 6)) :
    let order := uvLiftSexticOrder σ (f := fun _ => 6) (fun _ => rfl)
    let D := physicalT3QuarticCorrectionDatum (r := 1) (q := 1) (by decide)
      (fun _ => 4) (fun _ => by decide) order (Prod.fst ∘ full) hB hW
    (∃! a : UVPlaneSexticSelfAddress F, a.Realizes full σ) ↔
      (∃ c ∈ F.self, c.datum = D.val) ∧
        (full ∘ Fin.castAdd 4 : Fin 2 → JetLeg × Pt) ∈ F.internal 1 := by
  intro order D
  have read (a : UVPlaneSexticSelfAddress F) (ha : a.Realizes full σ) :
      a.1.val.val.datum = D.val :=
    (sexticReadback _ a.1.property.1 a.1.property.2 F full hinj hB hW σ a.2
      ha.1 ha.2.1 ha.2.2).1
  have unique (a b : UVPlaneSexticSelfAddress F)
      (ha : a.Realizes full σ) (hb : b.Realizes full σ) : a = b := by
    have hdatum := canonicalSelf_datum_injective ((read a ha).trans (read b hb).symm)
    rcases a with ⟨c, v⟩
    rcases b with ⟨c', v'⟩
    obtain rfl : c = c' := Subtype.ext (Subtype.ext hdatum)
    let ext (i : Fin c.val.val.datum.external) :=
      full (Fin.natAdd 2 (Fin.cast c.property.2 i))
    have hext : Function.Injective ext :=
      hinj.comp ((Fin.natAdd_injective 4 2).comp (finCongr c.property.2).injective)
    have hv : v = v' := sexticVertex_unique ext hext v v'
      (funext fun j => (ha.2.2 j).trans (hb.2.2 j).symm)
    exact congrArg (Sigma.mk c) hv
  constructor
  · rintro ⟨a, ha, _⟩
    exact ⟨⟨a.1.val.val, a.1.val.property, read a ha⟩, sexticSelf_internal_mem a full σ ha⟩
  · rintro ⟨⟨c, hc, hD⟩, hz⟩
    let d := D.val
    have hz' (q : ℕ) (hq : q = 1) :
        (fun i : Fin (q+q) => full (Fin.castAdd 4
          (Fin.cast (congrArg₂ (· + ·) hq hq) i))) ∈ F.internal q := by
      subst q
      exact hz
    have hex := (physicalT3_planeSexticSelf_address_of_labels order full hB hW F).2
      (hz' d.pairs D.property.1) (unaryPlaneHistory d.family.blackVertex d.family.whiteVertex)
    obtain ⟨v, hv, _, hm, _, hw⟩ := hex
    have hσ (j : Fin (d.family.words 0).length) :
        full (order ⟨0, Fin.cast (d.length 0) j⟩) =
          full (σ (Fin.cast ((d.length 0).trans (congrArg (fun f : Fin 1 → ℕ => f 0 + 2)
            (uvSexticSelf_degree_eq d D.property.1 D.property.2))) j)) := rfl
    let hvertex (d' : JetKernelOneStepColorDatum 1)
        (hq : d'.pairs = 1) (ht : d'.external = 4) : Prop :=
      let z (i : Fin (d'.pairs+d'.pairs)) :=
        full (Fin.castAdd 4 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
      let ext (i : Fin d'.external) := full (Fin.natAdd 2 (Fin.cast ht i))
      let h₆ := (d'.length 0).trans (congrArg (fun f : Fin 1 → ℕ => f 0 + 2)
        (uvSexticSelf_degree_eq d' hq ht))
      ∃ v' : PhysicalT3ProductionVertex d'.family [] (F.internal d'.pairs),
        v'.2.2.1.val = z ∧
          d'.mask 0 (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v' 0) ∧
          ∀ j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v' 0 j =
            full (σ (Fin.cast h₆ j))
    have hh : hvertex d D.property.1 D.property.2 :=
      ⟨v, hv, hm, fun j => (hw j).trans (hσ j)⟩
    have hq : c.datum.pairs = 1 := hD ▸ D.property.1
    have ht : c.datum.external = 4 := hD ▸ D.property.2
    have hc' : hvertex c.datum hq ht := by
      revert hq ht
      rw [hD]
      exact fun _ _ => hh
    dsimp only [hvertex] at hc'
    obtain ⟨v', hmatch⟩ := hc'
    refine ⟨⟨⟨⟨c, hc⟩, hq, ht⟩, v'⟩, hmatch, fun b hb => unique b _ hb hmatch⟩

/-- At an actual retained sextic address, the original lower vertex
and signed primitive readout give the bare pair divided by `6!`.
The receiving test can include the upper pairing and its summands. -/
theorem physicalT3_planeSexticSelf_testedWeight_of_realizes [LinearOrder FieldOccurrence]
    {F : PhysicalT3PlaneShellCutoff} (a : UVPlaneSexticSelfAddress F)
    (full : Fin 6 → JetLeg × Pt) (hinj : Function.Injective full)
    (hB : ∀ j, j.val < 1 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j, 1 ≤ j.val → j.val < 2 → (full j).1.1.val % 2 ≠ 0)
    (σ : Equiv.Perm (Fin 6)) (ha : a.Realizes full σ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) (test : ℂ) :
    let d := a.1.val.val.datum
    let ext (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast a.1.property.2 i))
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    test * physicalT3ProductionVertexWeight d.mask g (fun _ => P)
        (Prod.fst ∘ ext) (Prod.snd ∘ ext) a.2 =
      test * g (full 0) (full 1) * P 6 (Prod.fst ∘ full) (Prod.snd ∘ full) /
        (Nat.factorial 6 : ℂ) := by
  intro d ext P
  let hq := a.1.property.1
  let ht := a.1.property.2
  let h₆ := (d.length 0).trans (congrArg (fun f : Fin 1 → ℕ => f 0 + 2)
    (uvSexticSelf_degree_eq d hq ht))
  have hs := (sexticReadback d hq ht F full hinj hB hW σ a.2 ha.1 ha.2.1 ha.2.2).2
  have hw := physicalT3_planeSexticSelf_testedWeight_of_orderedChild hq ht a.2
    d.mask g (Prod.fst ∘ ext) (Prod.snd ∘ ext) h₆ full σ
    (funext ha.2.2) ha.2.1 hs K p test
  dsimp only at hw
  rw [ha.1] at hw
  exact hw

/-- One originally retained address determines its ordering once all six
geometry and colour labels have been fixed and are distinct. -/
theorem physicalT3_planeSexticSelf_order_unique
    {F : PhysicalT3PlaneShellCutoff} (a : UVPlaneSexticSelfAddress F)
    (full : Fin 6 → JetLeg × Pt) (hinj : Function.Injective full)
    {σ τ : Equiv.Perm (Fin 6)} (hσ : a.Realizes full σ) (hτ : a.Realizes full τ) :
    σ = τ := by
  let d := a.1.val.val.datum
  let h₆ := (d.length 0).trans (congrArg (fun f : Fin 1 → ℕ => f 0 + 2)
    (uvSexticSelf_degree_eq d a.1.property.1 a.1.property.2))
  apply Equiv.ext
  intro i
  obtain ⟨j, hj⟩ := (finCongr h₆).surjective i
  have h := hinj ((hσ.2.2 j).symm.trans (hτ.2.2 j))
  change σ (finCongr h₆ j) = τ (finCongr h₆ j) at h
  rw [hj] at h
  exact h

/-- On a fixed ordered sextic query, the retained lower self sum is the
complete ordered sum less the original omitted orderings. Each address
is counted once and may carry its own upper test. -/
theorem physicalT3_planeSexticSelf_cutOrderSum_eq_complete_sub_omitted
    [LinearOrder FieldOccurrence]
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 6 → JetLeg × Pt)
    (hinj : Function.Injective full)
    (hB : ∀ j, j.val < 1 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j, 1 ≤ j.val → j.val < 2 → (full j).1.1.val % 2 ≠ 0)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (test : Equiv.Perm (Fin 6) → ℂ) :
    let retained := (Finset.univ : Finset (Equiv.Perm (Fin 6))).filter
      (fun σ => ∃! a : UVPlaneSexticSelfAddress F, a.Realizes full σ)
    let addr (σ : ↥retained) : UVPlaneSexticSelfAddress F :=
      ((Finset.mem_filter.mp σ.property).2.exists).choose
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let weight (a : UVPlaneSexticSelfAddress F) :=
      let d := a.1.val.val.datum
      let ext (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast a.1.property.2 i))
      physicalT3ProductionVertexWeight d.mask g (fun _ => P) (Prod.fst ∘ ext) (Prod.snd ∘ ext) a.2
    let row (σ : Equiv.Perm (Fin 6)) :=
      test σ * g (full 0) (full 1) * P 6 (Prod.fst ∘ full) (Prod.snd ∘ full) / (Nat.factorial 6 : ℂ)
    Function.Injective addr ∧
      Set.range addr = {a | ∃ σ, a.Realizes full σ} ∧
      (∑ σ : ↥retained, test σ.val * weight (addr σ)) =
        (∑ σ, row σ) - ∑ σ ∈ Finset.univ \ retained, row σ := by
  intro retained addr P weight row
  have ha (σ : ↥retained) : (addr σ).Realizes full σ.val :=
    ((Finset.mem_filter.mp σ.property).2.exists).choose_spec
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ h
    apply Subtype.ext
    exact physicalT3_planeSexticSelf_order_unique (addr σ) full hinj (ha σ) (h.symm ▸ ha τ)
  · ext a
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.val, ha σ⟩
    · rintro ⟨σ, hσ⟩
      have hdatum := (sexticReadback _ a.1.property.1 a.1.property.2 F full hinj hB hW σ a.2
        hσ.1 hσ.2.1 hσ.2.2).1
      have hguard := (physicalT3_planeSexticSelf_existsUnique_address_iff F full hinj hB hW σ).mpr
        ⟨⟨_, a.1.val.property, hdatum⟩, sexticSelf_internal_mem a full σ hσ⟩
      let τ : ↥retained := ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hguard⟩⟩
      exact ⟨τ, hguard.unique (ha τ) hσ⟩
  · have hw (σ : ↥retained) : test σ.val * weight (addr σ) = row σ.val :=
      physicalT3_planeSexticSelf_testedWeight_of_realizes (addr σ) full hinj hB hW σ.val
        (ha σ) g K p (test σ.val)
    simp only [hw, Finset.sum_coe_sort]
    rw [← Finset.sum_sdiff (Finset.subset_univ retained) (f := row)]
    exact (add_sub_cancel_left
      (∑ σ ∈ Finset.univ \ retained, row σ) (∑ σ ∈ retained, row σ)).symm

end TiltedIsing.Impl.RG.Packet3
