-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocationReadout
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set

/-! # Canonical scalar shape from the complete Wick words and ordered allocation -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Sort the black and white fibres of a balanced tuple in original
field order, and sort the sources at each endpoint in source order.
The allocation sends every ordered source slot to its vertex. -/
@[expose] noncomputable def packet9RouteBScalarShapeOfWords
    {r m : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (hpos : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg) (allocate : Fin m → Fin (r+1))
    (hBalance :
      let enum := jetKernelOneStepInputEnum f
      let black (k : Fin (Fintype.card (Σ i, Fin (f i)))) : Prop :=
        (legs (enum.symm k).1 (enum.symm k).2).1.2 = true
      Fintype.card {k // ¬ black k} = Fintype.card {k // black k}) :
    (SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) := by
  classical
  let enum := jetKernelOneStepInputEnum f
  let black (k : Fin (Fintype.card (Σ i, Fin (f i)))) : Prop :=
    (legs (enum.symm k).1 (enum.symm k).2).1.2 = true
  let q := Fintype.card {k // black k}
  let b := Fintype.orderIsoFinOfCardEq {k // black k} (rfl : Fintype.card {k // black k} = q)
  let w := Fintype.orderIsoFinOfCardEq {k // ¬ black k} (show Fintype.card {k // ¬ black k} = q from hBalance)
  let drop : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Fin q ⊕ Fin q :=
    (Equiv.refl _).sumCongr (Equiv.sumEmpty _ _)
  let pick := (drop.trans (b.toEquiv.sumCongr w.toEquiv)).trans ((Equiv.sumCompl black).trans enum.symm)
  let src (i : Fin (r+1)) := Fintype.card {l : Fin m // allocate l = i}
  let n (i : Fin (r+1)) := Fintype.orderIsoFinOfCardEq {l : Fin m // allocate l = i}
    (rfl : Fintype.card {l : Fin m // allocate l = i} = src i)
  let srcEnum : (Σ i, Fin (src i)) ≃ Fin m :=
    (Equiv.sigmaCongrRight fun i => (n i).toEquiv).trans (Equiv.sigmaFiberEquiv allocate)
  exact
    { r := r
      fields := f
      fields_even := hf
      fields_positive := hpos
      sources := src
      legs := legs
      q := q
      pick := pick
      sourceSlots := srcEnum.symm
      sourceSlots_ordered := fun i => (Subtype.strictMono_coe _).comp (n i).strictMono
      black := fun k => (b k).property
      white := fun k => Bool.eq_false_of_not_eq_true (w k).property
      black_ordered := by
        intro i j hij
        have he (k : Fin q) : enum (pick (.inl k)) = (b k).val := enum.apply_symm_apply _
        change enum (pick (.inl i)) < enum (pick (.inl j))
        rw [he,he]
        exact (b.strictMono hij : (b i).val < (b j).val)
      white_ordered := by
        intro i j hij
        have he (k : Fin q) : enum (pick (.inr (.inl k))) = (w k).val := enum.apply_symm_apply _
        change enum (pick (.inr (.inl i))) < enum (pick (.inr (.inl j)))
        rw [he,he]
        exact (w.strictMono hij : (w i).val < (w j).val)
      output := fun k => k.elim0 }

/-- The canonical source slots retain the vertex assigned to each
original source. Sorting the source fibre preserves this allocation. -/
theorem packet9RouteBScalarShapeOfWords_sourceVertex
    {r m : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (hpos : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg) (allocate : Fin m → Fin (r+1))
    (hBalance : _) (l : Fin m) :
    ((packet9RouteBScalarShapeOfWords hf hpos legs allocate hBalance).sourceSlots l).1.val =
      (allocate l).val := rfl

/-- A scalar shape exhausts the original field occurrences of each
Wick orientation, with the orientation's inherited field order. -/
private noncomputable def packet9RouteBScalarFieldFibre
    {m : ℕ} (d : (SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))) (b : Bool) :
    let enum := jetKernelOneStepInputEnum d.fields
    Fin d.q ≃o {k : Fin (Fintype.card (Σ i, Fin (d.fields i))) //
      (d.legs (enum.symm k).1 (enum.symm k).2).1.2 = b} := by
  classical
  intro enum
  let P (k : Fin (Fintype.card (Σ i, Fin (d.fields i)))) :=
    (d.legs (enum.symm k).1 (enum.symm k).2).1.2 = b
  let side (k : Fin d.q) : Fin d.q ⊕ (Fin d.q ⊕ Fin 0) :=
    if b then .inl k else .inr (.inl k)
  have hP (k : Fin d.q) : P (enum (d.pick (side k))) := by
    dsimp only [P]
    rw [enum.symm_apply_apply]
    cases b
    · exact d.white k
    · exact d.black k
  let F (k : Fin d.q) : {k // P k} := ⟨enum (d.pick (side k)),hP k⟩
  have hMono : StrictMono F := by
    intro i j hij
    change enum (d.pick (side i)) < enum (d.pick (side j))
    cases b
    · exact d.white_ordered hij
    · exact d.black_ordered hij
  have hSurj : Function.Surjective F := by
    intro k
    let p := d.pick.symm (enum.symm k.val)
    have hPick : d.pick p = enum.symm k.val := d.pick.apply_symm_apply _
    have hEnum : enum (d.pick p) = k.val := by rw [hPick, enum.apply_symm_apply]
    have hk : (d.legs (d.pick p).1 (d.pick p).2).1.2 = b := by
      rw [hPick]
      exact k.property
    rcases p with i | i | i
    · have hb : b = true := hk.symm.trans (d.black i)
      refine ⟨i, Subtype.ext ?_⟩
      simpa only [F, side, hb, ite_true] using hEnum
    · have hb : b = false := hk.symm.trans (d.white i)
      refine ⟨i, Subtype.ext ?_⟩
      simpa [F, side, hb] using hEnum
    · exact i.elim0
  exact { Equiv.ofBijective F ⟨hMono.injective,hSurj⟩ with map_rel_iff' := hMono.le_iff_le }

/-- A scalar shape orders the source indices assigned to each vertex
by their original order, including multiple marks assigned to one vertex. -/
private noncomputable def packet9RouteBScalarSourceFibre
    {m : ℕ} (d : (SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))) (i : Fin (d.r+1)) :
    Fin (d.sources i) ≃o {l : Fin m // (d.sourceSlots l).1 = i} := by
  let F (k : Fin (d.sources i)) : {l : Fin m // (d.sourceSlots l).1 = i} :=
    ⟨d.sourceSlots.symm ⟨i,k⟩, by simp⟩
  have hMono : StrictMono F := d.sourceSlots_ordered i
  have hSurj : Function.Surjective F := by
    rintro ⟨l,hl⟩
    rcases hj : d.sourceSlots l with ⟨j,k⟩
    have hij : j = i := (congrArg Sigma.fst hj).symm.trans hl
    subst j
    exact ⟨k, Subtype.ext ((congrArg d.sourceSlots.symm hj).symm.trans
      (d.sourceSlots.symm_apply_apply l))⟩
  exact { Equiv.ofBijective F ⟨hMono.injective,hSurj⟩ with map_rel_iff' := hMono.le_iff_le }

private theorem scalarSource_range {r m : ℕ} {src : Fin (r+1) → ℕ}
    (s : Fin m ≃ Σ i, Fin (src i)) (i : Fin (r+1)) :
    Set.range (fun k : Fin (src i) => s.symm ⟨i,k⟩) = {l | (s l).1 = i} := by
  ext l
  constructor
  · rintro ⟨k,rfl⟩
    exact congrArg Sigma.fst (s.apply_symm_apply ⟨i,k⟩)
  · intro hl
    rcases he : s l with ⟨v,k⟩
    have hv : v = i := (congrArg Sigma.fst he).symm.trans hl
    subst v
    exact ⟨k, (congrArg s.symm he).symm.trans (s.symm_apply_apply l)⟩

private theorem scalarSource_eq_of_vertices {r m : ℕ} {src : Fin (r+1) → ℕ}
    (s t : Fin m ≃ Σ i, Fin (src i))
    (hs : ∀ i, StrictMono (fun k => s.symm ⟨i,k⟩))
    (ht : ∀ i, StrictMono (fun k => t.symm ⟨i,k⟩))
    (hv : ∀ l, (s l).1 = (t l).1) : s = t := by
  have h : s.symm = t.symm := by
    apply Equiv.ext
    rintro ⟨i,k⟩
    have he := (hs i).eq_of_range_eq (ht i) (by
      rw [scalarSource_range, scalarSource_range]
      ext l
      simp only [Set.mem_ofPred_eq, hv l])
    exact congrFun he k
  exact (congrArg Equiv.symm h).trans rfl

/-- The ordered field words and the ordered source allocation determine
the selected scalar shape. No additional permutations of the Wick
indices or of the within-vertex source slots are counted. -/
theorem packet9RouteBScalarShape_eq_of_words
    {m : ℕ} (d e : (SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))) (hr : d.r = e.r)
    (hf : HEq d.fields e.fields) (hlegs : HEq d.legs e.legs)
    (hsrc : ∀ l, (d.sourceSlots l).1.val = (e.sourceSlots l).1.val) : d = e := by
  classical
  rcases d with ⟨r,f,hf₀,hp,src,legs,q,pick,s,hs,hb,hw,hbo,hwo,ho⟩
  rcases e with ⟨r',f',hf₀',hp',src',legs',q',pick',s',hs',hb',hw',hbo',hwo',ho'⟩
  dsimp only at hr hf hlegs hsrc
  subst r'
  have hfields := eq_of_heq hf
  subst f'
  have hwords := eq_of_heq hlegs
  subst legs'
  have halloc (l : Fin m) : (s l).1 = (s' l).1 := Fin.ext (hsrc l)
  let d : (SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) := ⟨r,f,hf₀,hp,src,legs,q,pick,s,hs,hb,hw,hbo,hwo,ho⟩
  let e : (SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) := ⟨r,f,hf₀',hp',src',legs,q',pick',s',hs',hb',hw',hbo',hwo',ho'⟩
  have hq : q = q' := by
    have h := Fintype.card_congr ((packet9RouteBScalarFieldFibre d true).toEquiv.trans
      (packet9RouteBScalarFieldFibre e true).toEquiv.symm)
    simpa [d,e] using h
  have hsrc' : src = src' := by
    funext i
    let a := packet9RouteBScalarSourceFibre d i
    let b := packet9RouteBScalarSourceFibre e i
    let t : {l : Fin m // (s l).1 = i} ≃ {l : Fin m // (s' l).1 = i} :=
      Equiv.subtypeEquivRight (fun l => by rw [halloc l])
    have h := Fintype.card_congr (a.toEquiv.trans (t.trans b.toEquiv.symm))
    simpa [d,e] using h
  subst q'
  subst src'
  have hSource : s = s' := scalarSource_eq_of_vertices s s' hs hs' halloc
  subst s'
  let enum := jetKernelOneStepInputEnum f
  have hField (b : Bool) :
      (packet9RouteBScalarFieldFibre d b).toEquiv = (packet9RouteBScalarFieldFibre e b).toEquiv := by
    let a := packet9RouteBScalarFieldFibre d b
    let a' := packet9RouteBScalarFieldFibre e b
    have h := a.strictMono.eq_of_range_eq a'.strictMono (by
      rw [Set.range_eq_univ.mpr a.surjective, Set.range_eq_univ.mpr a'.surjective])
    exact Equiv.ext (congrFun h)
  have hPick : pick = pick' := by
    apply Equiv.ext
    rintro (i | i | i)
    · apply enum.injective
      exact congrArg (fun a => (a i).val) (hField true)
    · apply enum.injective
      exact congrArg (fun a => (a i).val) (hField false)
    · exact i.elim0
  subst pick'
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
