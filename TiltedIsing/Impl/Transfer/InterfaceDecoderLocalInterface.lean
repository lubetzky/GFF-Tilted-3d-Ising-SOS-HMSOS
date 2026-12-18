-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderLocal
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional

/-! # Local determination of the decoded interface and of the whole decoder

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]): the column of the spin interface over a
physical column is read from the third-stage defect recorded by the geometric group that contains the
reference face over the column, "Otherwise the column is the graph column of `𝒮`".  The anchor of a
column is the least witness of a horizontal face over it (`InterfaceDecAnchorWitness`); when a witness
exists the search is finite, so the third-stage read depends on finitely many sites
(`interfaceDecAnchorParam_congr`).  Hence, for a finite set `A` of cubes all of whose columns have a
witness, the whole decoder (reference, `H`, `S`, `I`) on `A` is determined by a finite set of sites
(`interfaceDecode_local_of_witness`).  This is the clause `InterfaceDecoderLocalDetermination` of the
decoding contract, conditionally on the existence of the witnesses (`interfaceDecoderLocalDetermination_of_witness`);
the witnesses exist when the matching surface is a graph (`interfaceDecAnchorWitness_exists_of_graph`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-! ## The anchor search is finite when a witness exists -/

/-- The sites read by the anchor search up to index `n`. -/
def interfaceDecSearchBox (v : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (n + 1)).biUnion fun m =>
    interfaceDecBox (v - (Equiv.intEquivNat.symm m, Equiv.intEquivNat.symm m))

theorem interfaceDecAnchorWitness_congr (b b' : ℤ × ℤ → InterfaceJointLimitBase) (v : ℤ × ℤ) (k : ℤ)
    (h : ∀ q ∈ interfaceDecBox (v - (k, k)), b q = b' q) :
    InterfaceDecAnchorWitness b v k ↔ InterfaceDecAnchorWitness b' v k := by
  unfold InterfaceDecAnchorWitness
  rw [h _ (self_mem_interfaceDecBox _), interfaceDecHeight_congr b b' _ h]

/-- **The anchor parameter is determined by the search box up to the index of the least witness.** -/
theorem interfaceDecAnchorParam_congr (b b' : ℤ × ℤ → InterfaceJointLimitBase) (v : ℤ × ℤ)
    (hw : ∃ n : ℕ, InterfaceDecAnchorWitness b v (Equiv.intEquivNat.symm n))
    (h : ∀ q ∈ interfaceDecSearchBox v (Nat.find hw), b q = b' q) :
    interfaceDecAnchorParam b' v = interfaceDecAnchorParam b v := by
  have hiff : ∀ m ≤ Nat.find hw, InterfaceDecAnchorWitness b v (Equiv.intEquivNat.symm m) ↔
      InterfaceDecAnchorWitness b' v (Equiv.intEquivNat.symm m) := by
    intro m hm
    apply interfaceDecAnchorWitness_congr
    intro q hq
    apply h
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), hq⟩
  have hw' : ∃ n : ℕ, InterfaceDecAnchorWitness b' v (Equiv.intEquivNat.symm n) :=
    ⟨Nat.find hw, (hiff _ le_rfl).1 (Nat.find_spec hw)⟩
  have hfind : Nat.find hw' = Nat.find hw := by
    rw [Nat.find_eq_iff]
    refine ⟨(hiff _ le_rfl).1 (Nat.find_spec hw), fun m hm hmw => ?_⟩
    exact Nat.find_min hw hm ((hiff m hm.le).2 hmw)
  unfold interfaceDecAnchorParam
  rw [dif_pos hw, dif_pos hw', hfind]

/-! ## The third-stage read as a function of the data at the anchor -/

/-- The third-stage column datum as a function of the records and the reference cube at the anchor. -/
def interfaceDecEntryAux (G : Finset InterfaceJointLimitGroup) (rc : Cube) (v : ℤ × ℤ) :
    Option InterfaceColumnTransitionData :=
  if h : ∃ g ∈ G, ∃ d : InterfaceColumnTransitionData,
      (v - (rc.1, rc.2.1), d) ∈ g.thirdStageColumns then
    some (Classical.choose (Classical.choose_spec h).2)
  else none

theorem interfaceDecThirdEntry_eq_aux (x : InterfaceJointLimitConfiguration) (v : ℤ × ℤ) :
    interfaceDecThirdEntry x v =
      interfaceDecEntryAux (interfaceDecGroups x.1 (interfaceDecAnchorSite x.2 v))
        (interfaceDecRefCube x.2 (interfaceDecAnchorSite x.2 v)) v := rfl

/-- **Local determination of the decoded interface at a cube whose column has a witness.** -/
theorem interfaceDecInterface_congr (x y : InterfaceJointLimitConfiguration) (c : Cube)
    (hw : ∃ n : ℕ, InterfaceDecAnchorWitness x.2 (c.1, c.2.1) (Equiv.intEquivNat.symm n))
    (hb : ∀ q ∈ interfaceDecSearchBox (c.1, c.2.1) (Nat.find hw), x.2 q = y.2 q)
    (hg : x.1 (interfaceDecAnchorSite x.2 (c.1, c.2.1)) = y.1 (interfaceDecAnchorSite x.2 (c.1, c.2.1)))
    (hsort : interfaceDecSorting x c = interfaceDecSorting y c) :
    interfaceDecInterface x c = interfaceDecInterface y c := by
  set v : ℤ × ℤ := (c.1, c.2.1) with hv
  have hparam := interfaceDecAnchorParam_congr x.2 y.2 v hw hb
  have hsite : interfaceDecAnchorSite y.2 v = interfaceDecAnchorSite x.2 v := by
    unfold interfaceDecAnchorSite
    rw [hparam]
  -- the anchor site is in the search box, together with its box
  have hbox : ∀ q ∈ interfaceDecBox (interfaceDecAnchorSite x.2 v), x.2 q = y.2 q := by
    intro q hq
    apply hb
    have hmem : q ∈ interfaceDecBox (v - (Equiv.intEquivNat.symm (Nat.find hw),
        Equiv.intEquivNat.symm (Nat.find hw))) := by
      have hp : interfaceDecAnchorParam x.2 v = Equiv.intEquivNat.symm (Nat.find hw) := by
        unfold interfaceDecAnchorParam
        rw [dif_pos hw]
      have : interfaceDecAnchorSite x.2 v = v - (Equiv.intEquivNat.symm (Nat.find hw),
          Equiv.intEquivNat.symm (Nat.find hw)) := by
        unfold interfaceDecAnchorSite
        rw [hp]
      rwa [this] at hq
    exact Finset.mem_biUnion.mpr ⟨Nat.find hw, Finset.mem_range.mpr (by omega), hmem⟩
  have hrc : interfaceDecRefCube y.2 (interfaceDecAnchorSite x.2 v) =
      interfaceDecRefCube x.2 (interfaceDecAnchorSite x.2 v) :=
    (interfaceDecRefCube_congr x.2 y.2 _ hbox).symm
  have hentry : interfaceDecThirdEntry y v = interfaceDecThirdEntry x v := by
    rw [interfaceDecThirdEntry_eq_aux, interfaceDecThirdEntry_eq_aux, hsite, hrc]
    unfold interfaceDecGroups
    rw [← hg]
  unfold interfaceDecInterface
  rw [← hv, hentry, hsite, hrc, hsort]

/-- **Local determination of the decoder at finitely many cubes whose columns have a witness.** -/
theorem interfaceDecode_local_of_witness (A : Finset Cube) (x : InterfaceJointLimitConfiguration)
    (hw : ∀ c ∈ A, ∃ n : ℕ, InterfaceDecAnchorWitness x.2 (c.1, c.2.1) (Equiv.intEquivNat.symm n)) :
    ∃ B : Finset (ℤ × ℤ), ∀ y : InterfaceJointLimitConfiguration,
      (∀ z ∈ B, x.1 z = y.1 z ∧ x.2 z = y.2 z) →
      ∀ c ∈ A, (interfaceDecode x).interface c = (interfaceDecode y).interface c ∧
        (interfaceDecode x).sorting c = (interfaceDecode y).sorting c ∧
        (interfaceDecode x).middle c = (interfaceDecode y).middle c ∧
        (interfaceDecode x).reference c = (interfaceDecode y).reference c := by
  refine ⟨interfaceDecBoxOf A ∪ A.attach.biUnion (fun c =>
      interfaceDecSearchBox (c.1.1, c.1.2.1) (Nat.find (hw c.1 c.2)) ∪
        {interfaceDecAnchorSite x.2 (c.1.1, c.1.2.1)}), fun y hy c hc => ?_⟩
  have hlow := interfaceDecode_local_lower A x y
    (fun z hz => hy z (Finset.mem_union_left _ hz)) c hc
  refine ⟨?_, hlow.2.2, hlow.2.1, hlow.1⟩
  have hmem : ∀ q, (q ∈ interfaceDecSearchBox (c.1, c.2.1) (Nat.find (hw c hc)) ∨
      q = interfaceDecAnchorSite x.2 (c.1, c.2.1)) → q ∈ interfaceDecBoxOf A ∪
        A.attach.biUnion (fun c =>
      interfaceDecSearchBox (c.1.1, c.1.2.1) (Nat.find (hw c.1 c.2)) ∪
        {interfaceDecAnchorSite x.2 (c.1.1, c.1.2.1)}) := by
    intro q hq
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, ?_⟩)
    rcases hq with hq | hq
    · exact Finset.mem_union_left _ hq
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hq)
  exact interfaceDecInterface_congr x y c (hw c hc)
    (fun q hq => (hy q (hmem q (Or.inl hq))).2)
    (hy _ (hmem _ (Or.inr rfl))).1 hlow.2.2

/-- **The clause `InterfaceDecoderLocalDetermination`** for the decoder `interfaceDecode`,
conditionally on the almost sure existence of a horizontal-face witness over every column. -/
theorem interfaceDecoderLocalDetermination_of_witness
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hw : ∀ᵐ x ∂((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]),
      ∀ v : ℤ × ℤ, ∃ k : ℤ, InterfaceDecAnchorWitness x.2 v k) :
    InterfaceDecoderLocalDetermination μJ interfaceDecode := by
  intro A
  filter_upwards [hw] with x hx
  obtain ⟨B, hB⟩ := interfaceDecode_local_of_witness A x (fun c _ => by
    obtain ⟨k, hk⟩ := hx (c.1, c.2.1)
    exact ⟨Equiv.intEquivNat k, by simpa using hk⟩)
  exact ⟨B, fun y hy c hc => hB y hy c hc⟩

/-- **The witnesses exist when the matching surface is a graph**: for a plane matching `M` with graph
matching surface, every column `v` has an integer `k` with orientation `2` at the site `v - (k,k)` and
reference height `k` there (the horizontal face over the column `v + (1,1)` of the matching surface). -/
theorem interfaceDecAnchorWitness_exists_of_graph (M : PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (v : ℤ × ℤ) :
    ∃ k : ℤ, InterfaceDecAnchorWitness (fun x => M.val (blackVertex x)) v k := by
  set z : ℤ × ℤ := v + (1, 1) with hz
  set h : ℤ := TiltedIsing.columnHeight (matchingSurface M) z with hh
  refine ⟨h - 1, ?_⟩
  have hor := physicalHorizontalAnchor_orientation M hgraph z
  have hmh := physicalHorizontalAnchor_matchingHeight M hgraph z
  have hanch : physicalHorizontalAnchor M z = v - (h - 1, h - 1) := by
    unfold physicalHorizontalAnchor
    ext <;> simp [hz, hh, Prod.sub_def, Prod.add_def] <;> ring
  rw [hanch] at hor hmh
  refine ⟨hor, ?_⟩
  rw [interfaceDecHeight_blackOrientationField, hmh]

/-! ## Statement

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; Lemma 6.15 [`lem:physical-reconstruction`].
Lean: `interfaceDecode_local_of_witness` and `interfaceDecoderLocalDetermination_of_witness`
(PROVEN UNDER FURTHER ASSUMPTIONS: the almost sure existence of a horizontal-face witness over every
column, `hw`, which is NOT proved here; it holds when the matching surface is a graph,
`interfaceDecAnchorWitness_exists_of_graph`).  Quantifiers: finite `A`, configuration `x` with a witness
over each column of `A`, then a finite set `B` of sites such that every `y` agreeing with `x` on `B` has
the same decoded fields on `A`.  The conclusion of the second theorem is exactly the Prop
`InterfaceDecoderLocalDetermination` of `Transfer/InterfaceDecoderClauses.lean`. -/

end

end TiltedIsing.Impl.Transfer

end
