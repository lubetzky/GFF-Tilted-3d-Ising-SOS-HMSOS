-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneUpperIncidence
import Mathlib.Tactic.Ring

/-! # Counting the independent shell-zero upper plane addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- The original shell cutoff restricted to its unary quartic-to-quadratic sector. -/
abbrev UVPlaneUpperDatum (F : PhysicalT3PlaneShellCutoff) :=
  {c : ↥F.self // c.val.datum.pairs = 1 ∧ c.val.datum.external = 2}

/-- An actual native upper production address in the first empty-word sector. -/
abbrev UVPlaneUpperAddress (F : PhysicalT3PlaneShellCutoff) :=
  Σ c : UVPlaneUpperDatum F,
    PhysicalT3ProductionVertex c.val.val.datum.family [] (F.internal c.val.val.datum.pairs)

/-- One internal pair and two receiving slots give the original quartic word length. -/
theorem uvPlaneUpperLength (c : JetKernelOneStepCanonicalSelfIndex)
    (hq : c.datum.pairs = 1) (hn : c.datum.external = 2) :
    (c.datum.family.words 0).length = 4 := by
  have h := c.datum.total_degree
  rw [Fin.sum_univ_one, hq, hn] at h
  rw [c.datum.length 0, h]

/-- The upper address reads this ordered four-slot query and passes the
original child mask at the specified internal black-white pair. -/
@[expose] def UVPlaneUpperAddress.Realizes {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneUpperAddress F) (full : Fin 4 → JetLeg × Pt) (σ : Equiv.Perm (Fin 4)) : Prop :=
  let d := a.1.val.val.datum
  let hq := a.1.property.1
  let hn := a.1.property.2
  let hlen := uvPlaneUpperLength a.1.val.val hq hn
  let z (i : Fin (d.pairs + d.pairs)) :=
    full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))
  let u (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast hn i))
  let Y := physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) a.2 0
  a.2.2.2.1.val = z ∧ d.mask 0 (Prod.fst ∘ Y) ∧ Y = full ∘ σ ∘ Fin.cast hlen

private theorem upperOrderLayout
    {q n : ℕ} (hq : q = 1) (hn : n = 2)
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)} (v : PhysicalT3ProductionVertex a [] S)
    (full : Fin 4 → JetLeg × Pt)
    (hz : v.2.2.1.val = fun i => full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))) :
    let u (i : Fin n) := full (Fin.natAdd 2 (Fin.cast hn i))
    ∃ e : Fin (q + q + n) ≃ Fin 4,
      (∀ j, q + q ≤ j.val ↔ 2 ≤ (e j).val) ∧
      (∀ j : Fin n, e (Fin.natAdd (q + q) j) = Fin.natAdd 2 (Fin.cast hn (v.2.1 j))) ∧
      physicalT3PlaneOccurrences (Prod.fst ∘ u) (Prod.snd ∘ u) v = full ∘ e := by
  subst q n
  intro u
  let e := finSumFinEquiv.permCongr ((Equiv.refl (Fin 2)).sumCongr v.2.1)
  have hp (i : Fin 2) : e (Fin.castAdd 2 i) = Fin.castAdd 2 i := by
    simp only [e, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, finSumFinEquiv_apply_left]
  have hu (i : Fin 2) : e (Fin.natAdd 2 i) = Fin.natAdd 2 (v.2.1 i) := by
    simp only [e, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  refine ⟨e, ?_, hu, ?_⟩
  · exact Fin.addCases (m := 2) (n := 2) (fun i => by rw [hp]) (fun i => by rw [hu]; simp)
  · funext j
    refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) j
    · change Fin.append v.2.2.1.val (u ∘ v.2.1) (Fin.castAdd 2 i) = full (e (Fin.castAdd 2 i))
      rw [Fin.append_left, hp, hz]
      rfl
    · change Fin.append v.2.2.1.val (u ∘ v.2.1) (Fin.natAdd 2 i) = full (e (Fin.natAdd 2 i))
      rw [Fin.append_right, hu]
      rfl

private theorem upperInternalMem {F : PhysicalT3PlaneShellCutoff} (a : UVPlaneUpperAddress F)
    (full : Fin 4 → JetLeg × Pt) (σ : Equiv.Perm (Fin 4)) (ha : a.Realizes full σ) :
    (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1 := by
  have h := a.2.2.2.1.property
  rw [ha.1] at h
  have castInternal (q : ℕ) (hq : q = 1)
      (H : (fun i : Fin (q + q) => full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))) ∈
        F.internal q) : (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1 := by
    subst q
    exact H
  exact castInternal _ a.1.property.1 h

private theorem upperAddress_readback {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneUpperAddress F) (full : Fin 4 → JetLeg × Pt) (hinj : Function.Injective full)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (ha : a.Realizes full σ) :
    (uvPlaneUpperDatum σ full hB hW).val = a.1.val.val := by
  let d := a.1.val.val.datum
  obtain ⟨e, hblock, _, hocc⟩ := upperOrderLayout a.1.property.1 a.1.property.2 a.2 full ha.1
  have hword j := congrFun ha.2.2 j
  have hchild j := congrFun hocc ((d.family.words 0).get j)
  have hlabels j := hinj ((hchild j).symm.trans (hword j))
  have hm := congrArg (fun o : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt =>
    d.mask 0 (Prod.fst ∘ o ∘ (d.family.words 0).get)) hocc
  exact uvPlaneUpperDatum_eq_of_slotReadback a.1.val.val a.1.property.1 a.1.property.2 σ
    full hB hW e hblock (uvPlaneUpperLength _ a.1.property.1 a.1.property.2) hlabels (hm.mp ha.2.1)

private theorem unaryWordGet_surjective {N : ℕ} (a : GaussianOccurrenceFamily (Fin 1) N) :
    Function.Surjective (a.words 0).get := by
  intro i
  have h := a.exists_word_slot i
  have ho : a.owner i = 0 := Subsingleton.elim _ _
  rwa [ho] at h

private theorem upperVertex_unique
    {q n : ℕ} (hq : q = 1) (hn : n = 2)
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)} (v w : PhysicalT3ProductionVertex a [] S)
    (full : Fin 4 → JetLeg × Pt) (hinj : Function.Injective full)
    (hv : v.2.2.1.val = fun i => full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i)))
    (hw : w.2.2.1.val = fun i => full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))) :
    let u (i : Fin n) := full (Fin.natAdd 2 (Fin.cast hn i))
    physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 =
      physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) w 0 → v = w := by
  intro u hword
  obtain ⟨e, _, eout, hE⟩ := upperOrderLayout hq hn v full hv
  obtain ⟨f, _, fout, hF⟩ := upperOrderLayout hq hn w full hw
  have heq : e = f := by
    apply Equiv.ext
    intro i
    obtain ⟨j, hj⟩ := unaryWordGet_surjective a i
    rw [← hj]
    apply hinj
    exact ((congrFun hE _).symm.trans (congrFun hword j)).trans (congrFun hF _)
  have hperm : v.2.1 = w.2.1 := by
    apply Equiv.ext
    intro i
    have h : e (Fin.natAdd (q + q) i) = f (Fin.natAdd (q + q) i) :=
      congrArg (fun E : Fin (q + q + n) ≃ Fin 4 => E (Fin.natAdd (q + q) i)) heq
    rw [eout, fout] at h
    exact (finCongr hn).injective (Fin.natAdd_injective _ _ h)
  exact physicalT3_planeUnaryVertex_injective_orderedChild (Prod.fst ∘ u) (Prod.snd ∘ u)
    (Prod.ext hperm hword)

/-- Each ordered quartet on the support has exactly one original upper
address if the cutoff retains its native datum and the internal pair.
An arbitrary cutoff retains precisely these orders, with their original
multiplicity and mask. -/
theorem physicalT3_planeUpper_existsUnique_address_iff
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 4 → JetLeg × Pt)
    (hinj : Function.Injective full)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (σ : Equiv.Perm (Fin 4)) :
    (∃! a : UVPlaneUpperAddress F, a.Realizes full σ) ↔
      (uvPlaneUpperDatum σ full hB hW).val ∈ F.self ∧
        (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1 := by
  let read (a : UVPlaneUpperAddress F) (ha : a.Realizes full σ) :=
    upperAddress_readback a full hinj hB hW σ ha
  have unique (a b : UVPlaneUpperAddress F)
      (ha : a.Realizes full σ) (hb : b.Realizes full σ) : a = b := by
    rcases a with ⟨c, v⟩
    rcases b with ⟨c', w⟩
    obtain rfl : c = c' := Subtype.ext (Subtype.ext ((read _ ha).symm.trans (read _ hb)))
    have hv : v = w := upperVertex_unique c.property.1 c.property.2 v w full hinj ha.1 hb.1
      (ha.2.2.trans hb.2.2.symm)
    exact congrArg (Sigma.mk c) hv
  constructor
  · rintro ⟨a, ha, _⟩
    exact ⟨(read a ha).symm ▸ a.1.val.property, upperInternalMem a full σ ha⟩
  · rintro ⟨hc, hz⟩
    obtain ⟨v, hv, hm, hY, _⟩ := physicalT3_planeUpper_address_of_labels F σ full hB hW hc hz
    let a : UVPlaneUpperAddress F := ⟨⟨⟨_, hc⟩, (uvPlaneUpperDatum σ full hB hW).property⟩, v⟩
    have ha : a.Realizes full σ := ⟨hv, hm, hY⟩
    exact ⟨a, ha, fun b hb => unique b a hb ha⟩

/-- The independent upper cut gives the complete weighted order sum
less the missing orders. The multiplier is the signed, tested upper
weight in its original units, with the (4!) divisor still present. -/
theorem physicalT3_planeUpper_cutOrderSum_eq_complete_sub_omitted
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 4 → JetLeg × Pt)
    (hinj : Function.Injective full)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (K : (Fin 4 → JetLeg × Pt) → ℂ)
    (hK : ∀ σ : Equiv.Perm (Fin 4), K (full ∘ σ) = (σ.sign : ℂ) * K full)
    (test : Equiv.Perm (Fin 4) → ℂ) :
    let retained := (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
      (fun σ => (uvPlaneUpperDatum σ full hB hW).val ∈ F.self ∧
        (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1)
    let addr (σ : ↥retained) : UVPlaneUpperAddress F :=
      ((physicalT3_planeUpper_existsUnique_address_iff F full hinj hB hW σ.val).mpr
        (Finset.mem_filter.mp σ.property).2).exists.choose
    let row (σ : Equiv.Perm (Fin 4)) :=
      g (full 0) (full 1) * K full * test σ / ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ))
    let weight (a : UVPlaneUpperAddress F) (v : ℂ) :=
      let d := a.1.val.val.datum
      let hlen := uvPlaneUpperLength a.1.val.val a.1.property.1 a.1.property.2
      let u (i : Fin d.external) := full (Fin.natAdd 2 (Fin.cast a.1.property.2 i))
      (Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g a.2 *
        K (physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) a.2 0 ∘ Fin.cast hlen.symm) * v
    Function.Injective addr ∧
      Set.range addr = {a | ∃ σ, a.Realizes full σ} ∧
      (∑ σ : ↥retained, weight (addr σ) (test σ.val)) =
        (∑ σ, row σ) - ∑ σ ∈ Finset.univ \ retained, row σ := by
  intro retained addr row weight
  have ha (σ : ↥retained) : (addr σ).Realizes full σ.val :=
    ((physicalT3_planeUpper_existsUnique_address_iff F full hinj hB hW σ.val).mpr
      (Finset.mem_filter.mp σ.property).2).exists.choose_spec
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ h
    have hτ : (addr σ).Realizes full τ.val := h.symm ▸ ha τ
    have hw := (ha σ).2.2.symm.trans hτ.2.2
    let hlen := uvPlaneUpperLength (addr σ).1.val.val (addr σ).1.property.1 (addr σ).1.property.2
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using
      hinj (congrFun hw (Fin.cast hlen.symm i))
  · ext a
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.val, ha σ⟩
    · rintro ⟨σ, hσ⟩
      have hm : (uvPlaneUpperDatum σ full hB hW).val ∈ F.self :=
        (upperAddress_readback a full hinj hB hW σ hσ).symm ▸ a.1.val.property
      have hi := upperInternalMem a full σ hσ
      let τ : ↥retained := ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hi⟩⟩
      have hu := (physicalT3_planeUpper_existsUnique_address_iff F full hinj hB hW σ).mpr ⟨hm, hi⟩
      exact ⟨τ, hu.unique (ha τ) hσ⟩
  · have weightAt {q n : ℕ} (hq : q = 1) (hn : n = 2)
        (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
        (hl : (a.words 0).length = 4)
        (S : Finset (Fin (q + q) → JetLeg × Pt)) (v : PhysicalT3ProductionVertex a [] S)
        (hz : v.2.2.1.val =
          fun i => full (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i))) (t : ℂ) :
        let u (i : Fin n) := full (Fin.natAdd 2 (Fin.cast hn i))
        (Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g v *
          K (physicalT3PlaneChildWord (Prod.fst ∘ u) (Prod.snd ∘ u) v 0 ∘ Fin.cast hl.symm) * t =
          g (full 0) (full 1) * K full * t / ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ)) := by
      subst q n
      intro u
      apply physicalT3_planeUpperQuartic_testedWeight_of_alternating hl v u g K full _ hK t
      funext j
      refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j
      · intro i
        rw [Fin.append_left, hz]
        rfl
      · intro i
        rw [Fin.append_right]
        rfl
    have hw (σ : ↥retained) : weight (addr σ) (test σ.val) = row σ.val :=
      weightAt (addr σ).1.property.1 (addr σ).1.property.2 _
        (uvPlaneUpperLength _ (addr σ).1.property.1 (addr σ).1.property.2) _ (addr σ).2
        (ha σ).1 (test σ.val)
    simp only [hw, Finset.sum_coe_sort]
    rw [← Finset.sum_sdiff (Finset.subset_univ retained) (f := row)]
    exact (add_sub_cancel_left
      (∑ σ ∈ Finset.univ \ retained, row σ) (∑ σ ∈ retained, row σ)).symm

/-- The (4!) in the upper vertex cancels on a complete section
at a common ordered test. The independent finite cutoff uses the
preceding retained-order identity until all those orders are present. -/
theorem physicalT3_planeUpper_completeOrderSum
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 4 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (hc : ∀ σ, (uvPlaneUpperDatum σ full hB hW).val ∈ F.self)
    (hz : (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (K test : ℂ) :
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
      (fun σ => (uvPlaneUpperDatum σ full hB hW).val ∈ F.self ∧
        (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1),
      g (full 0) (full 1) * K * test / ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ))) =
        g (full 0) (full 1) * K * test / (Nat.factorial 2 : ℂ) := by
  have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin] <;> decide
  have hands : (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
      (fun σ => (uvPlaneUpperDatum σ full hB hW).val ∈ F.self ∧
        (full ∘ Fin.castAdd 2 : Fin 2 → JetLeg × Pt) ∈ F.internal 1) = Finset.univ :=
    Finset.filter_eq_self.mpr fun σ _ => ⟨hc σ, hz⟩
  rw [hands, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  norm_num [Nat.factorial] <;> ring

/-- Coincident values can make two labelled placements read back as
the same ordered tuple. The signed complete quartic vanishes on that
tuple by exchanging the two labelled slots before taking norms. -/
theorem physicalT3_planeUpper_alternating_eq_zero_of_collision
    (full : Fin 4 → JetLeg × Pt) (K : (Fin 4 → JetLeg × Pt) → ℂ)
    (hK : ∀ σ : Equiv.Perm (Fin 4), K (full ∘ σ) = (σ.sign : ℂ) * K full)
    {i j : Fin 4} (hij : i ≠ j) (h : full i = full j) :
    K full = 0 := by
  have hs : full ∘ Equiv.swap i j = full := by
    funext k
    by_cases hi : k = i
    · subst k
      simpa only [Function.comp_apply, Equiv.swap_apply_left] using h.symm
    by_cases hj : k = j
    · subst k
      simpa only [Function.comp_apply, Equiv.swap_apply_right] using h
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hz := hK (Equiv.swap i j)
  rw [hs, Equiv.Perm.sign_swap hij] at hz
  have h₂ : (2 : ℂ) * K full = 0 := by
    calc
      _ = K full + K full := two_mul _
      _ = (↑↑(-1 : ℤˣ) : ℂ) * K full + K full := congrArg (· + K full) hz
      _ = 0 := by simp
  exact (mul_eq_zero.mp h₂).resolve_left two_ne_zero

end TiltedIsing.Impl.RG.Packet3
