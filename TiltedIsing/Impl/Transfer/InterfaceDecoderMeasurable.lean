-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderLocalInterface

/-! # Measurability of the decoder

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]) and Lemma 6.15 [`lem:physical-reconstruction`] (the
decoding is a measurable map).

The decoder `interfaceDecode` (`Transfer/InterfaceDecoderDef.lean`) reads, at a cube `c`, finitely many
sites of the configuration, except for the anchor search of the interface field, which is a countable
union over the index of the least witness.  Every coordinate is therefore a measurable function of the
configuration on the product (cylinder) sigma-algebra of the joint carrier:

* a function that depends on the configuration through a finite box of sites is measurable, because it
  factors through the restriction to the box, a countable discrete space
  (`measurable_of_box`);
* the lower fields (reference, `H`, `S`) are locally determined on the box `interfaceDecBoxOf {c}`
  (`interfaceDecode_local_lower`);
* the interface field at `c` is `interfaceDecInterfaceAt k` for the anchor parameter `k` of the column,
  and `{x | interfaceDecAnchorParam x.2 v = k}` is measurable (a finite-box event, possibly intersected
  with the countable event that no witness exists).

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  Lean: `measurable_interfaceDecode`,
`Measurable interfaceDecode` for the sigma-algebra of finite cylinders on the joint carrier
(`InterfaceJointLimitConfiguration`) and on the history carrier (`InterfacePhysicalHistory`).  No
premises, no constants, no quantifiers; deterministic.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-! ## Functions of finitely many sites are measurable -/

/-- **A function of the configuration that depends only on a finite box of sites is measurable**:
it factors through the restriction to the box, a countable discrete space. -/
theorem measurable_of_box {Y : Type*} [MeasurableSpace Y] (B : Finset (ℤ × ℤ))
    (f : InterfaceJointLimitConfiguration → Y)
    (h : ∀ x y : InterfaceJointLimitConfiguration,
      (∀ z ∈ B, x.1 z = y.1 z ∧ x.2 z = y.2 z) → f x = f y) : Measurable f := by
  let r : InterfaceJointLimitConfiguration →
      (B → InterfaceJointLimitSurface) × (B → InterfaceJointLimitBase) :=
    fun x => (fun z => x.1 z.1, fun z => x.2 z.1)
  let e : (B → InterfaceJointLimitSurface) × (B → InterfaceJointLimitBase) →
      InterfaceJointLimitConfiguration :=
    fun s => (fun z => if hz : z ∈ B then s.1 ⟨z, hz⟩ else none,
      fun z => if hz : z ∈ B then s.2 ⟨z, hz⟩ else 0)
  have hr : Measurable r :=
    (measurable_pi_iff.mpr fun z => (measurable_pi_apply z.1).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun z => (measurable_pi_apply z.1).comp measurable_snd)
  have hfe : Measurable (f ∘ e) := measurable_of_countable _
  have hf : f = (f ∘ e) ∘ r := by
    funext x
    refine h x _ fun z hz => ?_
    simp [e, r, hz]
  rw [hf]
  exact hfe.comp hr

/-- A set of configurations determined by a finite box of sites is measurable. -/
theorem measurableSet_of_box (B : Finset (ℤ × ℤ)) (P : InterfaceJointLimitConfiguration → Prop)
    (h : ∀ x y : InterfaceJointLimitConfiguration,
      (∀ z ∈ B, x.1 z = y.1 z ∧ x.2 z = y.2 z) → (P x ↔ P y)) :
    MeasurableSet {x | P x} := by
  have : Measurable (fun x => decide (P x)) :=
    measurable_of_box B _ fun x y hxy => by simp [h x y hxy]
  have h2 := this (measurableSet_singleton true)
  have e : {x | P x} = (fun x => decide (P x)) ⁻¹' {true} := by
    ext x
    simp
  rw [e]
  exact h2

/-! ## The lower fields -/

theorem measurable_interfaceDecRef_eval (c : Cube) :
    Measurable (fun x : InterfaceJointLimitConfiguration => (interfaceDecode x).reference c) :=
  measurable_of_box (interfaceDecBoxOf {c}) _ fun x y h =>
    (interfaceDecode_local_lower {c} x y h c (Finset.mem_singleton_self c)).1

theorem measurable_interfaceDecMiddle_eval (c : Cube) :
    Measurable (fun x : InterfaceJointLimitConfiguration => (interfaceDecode x).middle c) :=
  measurable_of_box (interfaceDecBoxOf {c}) _ fun x y h =>
    (interfaceDecode_local_lower {c} x y h c (Finset.mem_singleton_self c)).2.1

theorem measurable_interfaceDecSorting_eval (c : Cube) :
    Measurable (fun x : InterfaceJointLimitConfiguration => (interfaceDecode x).sorting c) :=
  measurable_of_box (interfaceDecBoxOf {c}) _ fun x y h =>
    (interfaceDecode_local_lower {c} x y h c (Finset.mem_singleton_self c)).2.2

/-! ## The interface field -/

/-- The third-stage read of the interface field at `c` through the anchor of index `k`: the entry listed
at the site `v - (k,k)` of the column `v = (c₁, c₂)`, or the sorting field if none is listed. -/
def interfaceDecInterfaceAt (k : ℤ) (x : InterfaceJointLimitConfiguration) (c : Cube) : Bool :=
  match interfaceDecEntryAux (interfaceDecGroups x.1 ((c.1, c.2.1) - (k, k)))
      (interfaceDecRefCube x.2 ((c.1, c.2.1) - (k, k))) (c.1, c.2.1) with
  | some d => d.value (c.2.2 - (interfaceDecRefCube x.2 ((c.1, c.2.1) - (k, k))).2.2)
  | none => interfaceDecSorting x c

/-- The decoded interface is the read through the anchor of index `interfaceDecAnchorParam`. -/
theorem interfaceDecInterface_eq_at (x : InterfaceJointLimitConfiguration) (c : Cube) :
    interfaceDecInterface x c =
      interfaceDecInterfaceAt (interfaceDecAnchorParam x.2 (c.1, c.2.1)) x c := by
  unfold interfaceDecInterface interfaceDecInterfaceAt
  rw [interfaceDecThirdEntry_eq_aux]
  rfl

/-- The read through the anchor of index `k` is a function of the configuration on a finite box. -/
theorem interfaceDecInterfaceAt_local (k : ℤ) (c : Cube) (x y : InterfaceJointLimitConfiguration)
    (h : ∀ z ∈ interfaceDecBoxOf {c} ∪ interfaceDecBox ((c.1, c.2.1) - (k, k)),
      x.1 z = y.1 z ∧ x.2 z = y.2 z) :
    interfaceDecInterfaceAt k x c = interfaceDecInterfaceAt k y c := by
  have hs : ∀ z ∈ interfaceDecBoxOf {c}, x.1 z = y.1 z ∧ x.2 z = y.2 z := fun z hz =>
    h z (Finset.mem_union_left _ hz)
  have ha : ∀ z ∈ interfaceDecBox ((c.1, c.2.1) - (k, k)), x.1 z = y.1 z ∧ x.2 z = y.2 z :=
    fun z hz => h z (Finset.mem_union_right _ hz)
  have hsort := (interfaceDecode_local_lower {c} x y hs c (Finset.mem_singleton_self c)).2.2
  have hrc : interfaceDecRefCube x.2 ((c.1, c.2.1) - (k, k)) =
      interfaceDecRefCube y.2 ((c.1, c.2.1) - (k, k)) :=
    interfaceDecRefCube_congr x.2 y.2 _ fun q hq => (ha q hq).2
  have hg : x.1 ((c.1, c.2.1) - (k, k)) = y.1 ((c.1, c.2.1) - (k, k)) :=
    (ha _ (self_mem_interfaceDecBox _)).1
  unfold interfaceDecInterfaceAt interfaceDecGroups
  rw [hg, hrc]
  change (match interfaceDecEntryAux _ _ _ with | some d => _ | none => _) = (match interfaceDecEntryAux _ _ _ with | some d => _ | none => _)
  rw [show interfaceDecSorting x c = interfaceDecSorting y c from hsort]

theorem measurable_interfaceDecInterfaceAt (k : ℤ) (c : Cube) :
    Measurable (fun x : InterfaceJointLimitConfiguration => interfaceDecInterfaceAt k x c) :=
  measurable_of_box _ _ fun x y h => interfaceDecInterfaceAt_local k c x y h

/-- The anchor parameter is `k` iff the least witness has index `intEquivNat k`, or there is no witness
and `k = 0`. -/
theorem interfaceDecAnchorParam_eq_iff (b : ℤ × ℤ → InterfaceJointLimitBase) (v : ℤ × ℤ) (k : ℤ) :
    interfaceDecAnchorParam b v = k ↔
      ((InterfaceDecAnchorWitness b v (Equiv.intEquivNat.symm (Equiv.intEquivNat k)) ∧
        ∀ m < Equiv.intEquivNat k, ¬ InterfaceDecAnchorWitness b v (Equiv.intEquivNat.symm m)) ∨
      (k = 0 ∧ ∀ n : ℕ, ¬ InterfaceDecAnchorWitness b v (Equiv.intEquivNat.symm n))) := by
  unfold interfaceDecAnchorParam
  by_cases hw : ∃ n : ℕ, InterfaceDecAnchorWitness b v (Equiv.intEquivNat.symm n)
  · rw [dif_pos hw]
    constructor
    · intro h
      left
      have h1 : Nat.find hw = Equiv.intEquivNat k := by
        rw [← h]; simp
      refine ⟨?_, fun m hm => ?_⟩
      · rw [← h1]; simpa using Nat.find_spec hw
      · exact Nat.find_min hw (h1 ▸ hm)
    · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
      · have : Nat.find hw = Equiv.intEquivNat k := by
          rw [Nat.find_eq_iff]
          exact ⟨by simpa using h1, fun m hm => h2 m hm⟩
        rw [this]; simp
      · obtain ⟨n, hn⟩ := hw
        exact absurd hn (h2 n)
  · rw [dif_neg hw]
    push_neg at hw
    constructor
    · intro h; right; exact ⟨h.symm, hw⟩
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact absurd h1 (hw _)
      · exact h1.symm

theorem measurableSet_interfaceDecAnchorParam_eq (v : ℤ × ℤ) (k : ℤ) :
    MeasurableSet {x : InterfaceJointLimitConfiguration | interfaceDecAnchorParam x.2 v = k} := by
  have hW : ∀ n : ℕ, MeasurableSet {x : InterfaceJointLimitConfiguration |
      InterfaceDecAnchorWitness x.2 v (Equiv.intEquivNat.symm n)} := fun n =>
    measurableSet_of_box (interfaceDecBox (v - (Equiv.intEquivNat.symm n, Equiv.intEquivNat.symm n)))
      _ fun x y h => interfaceDecAnchorWitness_congr x.2 y.2 v _ fun q hq => (h q hq).2
  have hset : {x : InterfaceJointLimitConfiguration | interfaceDecAnchorParam x.2 v = k} =
      ({x | InterfaceDecAnchorWitness x.2 v (Equiv.intEquivNat.symm (Equiv.intEquivNat k))} ∩
        ⋂ m ∈ Finset.range (Equiv.intEquivNat k),
          {x | InterfaceDecAnchorWitness x.2 v (Equiv.intEquivNat.symm m)}ᶜ) ∪
      ({x | k = 0} ∩ ⋂ n : ℕ, {x | InterfaceDecAnchorWitness x.2 v (Equiv.intEquivNat.symm n)}ᶜ) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Finset.mem_range, interfaceDecAnchorParam_eq_iff]
  rw [hset]
  refine MeasurableSet.union ((hW _).inter ?_) (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.biInter (Finset.range _).countable_toSet fun m _ => (hW m).compl
  · by_cases hk : k = 0 <;> simp [hk]
  · exact MeasurableSet.iInter fun n => (hW n).compl

/-- **The coordinate of the decoded interface at a cube is measurable**: it is the read through the anchor
of index `k` on the measurable event that the anchor parameter is `k`, a countable union over `k`. -/
theorem measurable_interfaceDecInterface_eval (c : Cube) :
    Measurable (fun x : InterfaceJointLimitConfiguration => interfaceDecInterface x c) := by
  have hset : (fun x : InterfaceJointLimitConfiguration => interfaceDecInterface x c) ⁻¹' {true} =
      ⋃ k : ℤ, ({x : InterfaceJointLimitConfiguration |
          interfaceDecAnchorParam x.2 (c.1, c.2.1) = k} ∩
        (fun x : InterfaceJointLimitConfiguration => interfaceDecInterfaceAt k x c) ⁻¹' {true}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨_, rfl, by rwa [← interfaceDecInterface_eq_at]⟩
    · rintro ⟨k, hk, h⟩
      rw [interfaceDecInterface_eq_at, hk]
      exact h
  have hms : MeasurableSet ((fun x : InterfaceJointLimitConfiguration =>
      interfaceDecInterface x c) ⁻¹' {true}) := by
    rw [hset]
    exact MeasurableSet.iUnion fun k =>
      (measurableSet_interfaceDecAnchorParam_eq _ k).inter
        (measurable_interfaceDecInterfaceAt k c (measurableSet_singleton true))
  exact measurable_to_bool hms

/-- **The decoder is measurable** for the cylinder sigma-algebras of the joint carrier and of the
history carrier. -/
theorem measurable_interfaceDecode : Measurable interfaceDecode := by
  refine measurable_interfacePhysicalHistory_mk (fI := fun x => interfaceDecInterface x)
    (fS := fun x => interfaceDecSorting x) (fM := fun x => interfaceDecMiddle x)
    (fR := fun x => interfaceDecRef x.2) ?_ ?_ ?_ ?_
  · exact measurable_pi_iff.mpr fun c => measurable_interfaceDecInterface_eval c
  · exact measurable_pi_iff.mpr fun c => measurable_interfaceDecSorting_eval c
  · exact measurable_pi_iff.mpr fun c => measurable_interfaceDecMiddle_eval c
  · exact measurable_pi_iff.mpr fun c => measurable_interfaceDecRef_eval c

end

end TiltedIsing.Impl.Transfer

end
