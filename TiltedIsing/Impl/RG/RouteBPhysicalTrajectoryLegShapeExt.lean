-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryRegroupHasSum
public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalShape
import Mathlib.Order.Hom.Set

/-! # Shapes with retained legs are determined by their words, sources and output slots

The analogue of `packet9RouteBScalarShape_eq_of_words` for a shape with `t` retained legs. The
black and white slots are the sorted fibres of the non-output slots of each chirality, so the
shape is determined by the words, the source owners and the slots occupied by the retained legs.
Consequently the shapes of a fixed degree and owner datum with fixed output slots form a finite
set. -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The slots (numbered by `jetKernelOneStepInputEnum`) of chirality `b` not occupied by the
retained legs, as a set of numbers. -/
@[expose] def routeBShapeFastSlots {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) (b : Bool) :
    Set (Fin (Fintype.card (Σ i, Fin (d.fields i)))) :=
  {k | (d.legs ((jetKernelOneStepInputEnum d.fields).symm k).1
      ((jetKernelOneStepInputEnum d.fields).symm k).2).1.2 = b ∧
    ∀ a, d.pick (.inr (.inr a)) ≠ (jetKernelOneStepInputEnum d.fields).symm k}

/-- The enumerated slot of the `k`-th black or white fast leg. -/
@[expose] noncomputable def routeBShapeFastEnum {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) (b : Bool) (k : Fin d.q) :
    Fin (Fintype.card (Σ i, Fin (d.fields i))) :=
  jetKernelOneStepInputEnum d.fields (d.pick (if b then .inl k else .inr (.inl k)))

theorem routeBShapeFastEnum_strictMono {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) (b : Bool) : StrictMono (routeBShapeFastEnum d b) := by
  cases b
  · exact d.white_ordered
  · exact d.black_ordered

theorem routeBShapeFastEnum_range {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) (b : Bool) :
    Set.range (routeBShapeFastEnum d b) = routeBShapeFastSlots d b := by
  classical
  ext k
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨?_, fun a h => ?_⟩
    · unfold routeBShapeFastEnum
      rw [Equiv.symm_apply_apply]
      cases b
      · exact d.white i
      · exact d.black i
    · unfold routeBShapeFastEnum at h
      rw [Equiv.symm_apply_apply] at h
      cases b <;> simp at h
  · rintro ⟨hb, hout⟩
    let p := d.pick.symm ((jetKernelOneStepInputEnum d.fields).symm k)
    have hp : d.pick p = (jetKernelOneStepInputEnum d.fields).symm k := d.pick.apply_symm_apply _
    have hk : (d.legs (d.pick p).1 (d.pick p).2).1.2 = b := by rw [hp]; exact hb
    rcases hq : p with i | i | i
    · have hb' : b = true := hk.symm.trans (by rw [hq]; exact d.black i)
      subst hb'
      refine ⟨i, ?_⟩
      unfold routeBShapeFastEnum
      simp only [ite_true]
      rw [hq] at hp
      rw [hp, Equiv.apply_symm_apply]
    · have hb' : b = false := hk.symm.trans (by rw [hq]; exact d.white i)
      subst hb'
      refine ⟨i, ?_⟩
      unfold routeBShapeFastEnum
      simp only [Bool.false_eq_true, ite_false]
      rw [hq] at hp
      rw [hp, Equiv.apply_symm_apply]
    · rw [hq] at hp
      exact absurd hp (hout i)

private theorem routeBShapeSourceFibre_range {r m : ℕ} {src : Fin (r+1) → ℕ}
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

private theorem routeBShapeSource_eq_of_vertices {r m : ℕ} {src : Fin (r+1) → ℕ}
    (s t : Fin m ≃ Σ i, Fin (src i))
    (hs : ∀ i, StrictMono (fun k => s.symm ⟨i,k⟩))
    (ht : ∀ i, StrictMono (fun k => t.symm ⟨i,k⟩))
    (hv : ∀ l, (s l).1 = (t l).1) : s = t := by
  have h : s.symm = t.symm := by
    apply Equiv.ext
    rintro ⟨i,k⟩
    have he := (hs i).eq_of_range_eq (ht i) (by
      rw [routeBShapeSourceFibre_range, routeBShapeSourceFibre_range]
      ext l
      simp only [Set.mem_ofPred_eq, hv l])
    exact congrFun he k
  exact (congrArg Equiv.symm h).trans rfl

/-- The source slots of a shape with a fixed owner of each ordered source are determined. -/
theorem routeBShape_sources_eq {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (d e : SelectedPlaneShape (m := m) out) (hr : d.r = e.r)
    (hsrc : ∀ l, (d.sourceSlots l).1.val = (e.sourceSlots l).1.val) :
    HEq d.sources e.sources := by
  classical
  rcases d with ⟨r,f,hf₀,hp,src,legs,q,pick,s,hs,hb,hw,hbo,hwo,ho⟩
  rcases e with ⟨r',f',hf₀',hp',src',legs',q',pick',s',hs',hb',hw',hbo',hwo',ho'⟩
  dsimp only at hr hsrc ⊢
  subst r'
  have halloc (l : Fin m) : (s l).1 = (s' l).1 := Fin.ext (hsrc l)
  refine heq_of_eq (funext fun i => ?_)
  let A : Fin (src i) ≃ {l : Fin m // (s l).1 = i} :=
    Equiv.ofBijective (fun k => ⟨s.symm ⟨i,k⟩, by simp⟩)
      ⟨fun a b h => by
        have := congrArg (fun x : {l : Fin m // (s l).1 = i} => s x.1) h
        simpa using this, by
        rintro ⟨l, hl⟩
        rcases he : s l with ⟨v, k⟩
        have hv : v = i := (congrArg Sigma.fst he).symm.trans hl
        subst v
        exact ⟨k, Subtype.ext ((congrArg s.symm he).symm.trans (s.symm_apply_apply l))⟩⟩
  let A' : Fin (src' i) ≃ {l : Fin m // (s' l).1 = i} :=
    Equiv.ofBijective (fun k => ⟨s'.symm ⟨i,k⟩, by simp⟩)
      ⟨fun a b h => by
        have := congrArg (fun x : {l : Fin m // (s' l).1 = i} => s' x.1) h
        simpa using this, by
        rintro ⟨l, hl⟩
        rcases he : s' l with ⟨v, k⟩
        have hv : v = i := (congrArg Sigma.fst he).symm.trans hl
        subst v
        exact ⟨k, Subtype.ext ((congrArg s'.symm he).symm.trans (s'.symm_apply_apply l))⟩⟩
  let T : {l : Fin m // (s l).1 = i} ≃ {l : Fin m // (s' l).1 = i} :=
    Equiv.subtypeEquivRight (fun l => by rw [halloc l])
  have h := Fintype.card_congr (A.trans (T.trans A'.symm))
  simpa using h

/-- A shape with retained legs is determined by its degrees, words, source owners and the slots
occupied by its retained legs. -/
theorem routeBShape_eq_of_data {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (d e : SelectedPlaneShape (m := m) out) (hr : d.r = e.r)
    (hf : HEq d.fields e.fields) (hlegs : HEq d.legs e.legs)
    (hsrc : ∀ l, (d.sourceSlots l).1.val = (e.sourceSlots l).1.val)
    (hout : ∀ a, (jetKernelOneStepInputEnum d.fields (d.pick (.inr (.inr a)))).val =
      (jetKernelOneStepInputEnum e.fields (e.pick (.inr (.inr a)))).val) : d = e := by
  classical
  have hsources := routeBShape_sources_eq d e hr hsrc
  rcases d with ⟨r,f,hf₀,hp,src,legs,q,pick,s,hs,hb,hw,hbo,hwo,ho⟩
  rcases e with ⟨r',f',hf₀',hp',src',legs',q',pick',s',hs',hb',hw',hbo',hwo',ho'⟩
  dsimp only at hr hf hlegs hsrc hsources hout
  subst r'
  have hfields := eq_of_heq hf
  subst f'
  have hwords := eq_of_heq hlegs
  subst legs'
  have hsrc' : src = src' := eq_of_heq hsources
  subst src'
  have halloc (l : Fin m) : (s l).1 = (s' l).1 := Fin.ext (hsrc l)
  have hSource : s = s' := routeBShapeSource_eq_of_vertices s s' hs hs' halloc
  subst s'
  let d : SelectedPlaneShape (m := m) out := ⟨r,f,hf₀,hp,src,legs,q,pick,s,hs,hb,hw,hbo,hwo,ho⟩
  let e : SelectedPlaneShape (m := m) out := ⟨r,f,hf₀',hp',src,legs,q',pick',s,hs',hb',hw',hbo',hwo',ho'⟩
  let enum := jetKernelOneStepInputEnum f
  have hOutEq (a : Fin t) : pick (.inr (.inr a)) = pick' (.inr (.inr a)) :=
    enum.injective (Fin.ext (hout a))
  have hSlots (b : Bool) : routeBShapeFastSlots d b = routeBShapeFastSlots e b := by
    ext k
    simp only [routeBShapeFastSlots, Set.mem_ofPred_eq]
    refine and_congr Iff.rfl (forall_congr' fun a => ?_)
    change pick (.inr (.inr a)) ≠ _ ↔ pick' (.inr (.inr a)) ≠ _
    rw [hOutEq a]
  have hq : q = q' := by
    have h (b : Bool) : Nat.card (Set.range (routeBShapeFastEnum d b)) = q := by
      rw [← Nat.card_congr (Equiv.ofInjective _ (routeBShapeFastEnum_strictMono d b).injective)]
      exact Nat.card_fin _
    have h' (b : Bool) : Nat.card (Set.range (routeBShapeFastEnum e b)) = q' := by
      rw [← Nat.card_congr (Equiv.ofInjective _ (routeBShapeFastEnum_strictMono e b).injective)]
      exact Nat.card_fin _
    rw [← h true, ← h' true, routeBShapeFastEnum_range, routeBShapeFastEnum_range, hSlots]
  subst q'
  have hField (b : Bool) : routeBShapeFastEnum d b = routeBShapeFastEnum e b :=
    (routeBShapeFastEnum_strictMono d b).eq_of_range_eq (routeBShapeFastEnum_strictMono e b)
      (by rw [routeBShapeFastEnum_range, routeBShapeFastEnum_range, hSlots])
  have hPick : pick = pick' := by
    apply Equiv.ext
    rintro (i | i | i)
    · exact enum.injective (congrFun (hField true) i)
    · exact enum.injective (congrFun (hField false) i)
    · exact hOutEq i
  subst pick'
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
