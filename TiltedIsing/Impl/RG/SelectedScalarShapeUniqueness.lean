-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedScalarShapeFromTuple
public import TiltedIsing.Impl.RG.SelectedScalarShapeFibres

/-! # Uniqueness of the scalar shape attached to an ordered tuple -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG

private theorem scalarSource_range {r : ℕ} {src : Fin (r+1) → ℕ}
    (s : Fin 2 ≃ Σ i, Fin (src i)) (i : Fin (r+1)) :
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

private theorem scalarSource_eq_of_vertices {r : ℕ} {src : Fin (r+1) → ℕ}
    (s t : Fin 2 ≃ Σ i, Fin (src i))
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
theorem selectedP180ScalarShape_eq_of_words
    (d e : SelectedP180ScalarShape) (hr : d.r = e.r)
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
  have halloc (l : Fin 2) : (s l).1 = (s' l).1 := Fin.ext (hsrc l)
  let d : SelectedP180ScalarShape := ⟨r,f,hf₀,hp,src,legs,q,pick,s,hs,hb,hw,hbo,hwo,ho⟩
  let e : SelectedP180ScalarShape := ⟨r,f,hf₀',hp',src',legs,q',pick',s',hs',hb',hw',hbo',hwo',ho'⟩
  have hq : q = q' := by
    have h := Fintype.card_congr ((selectedP180ScalarFieldFibre d true).toEquiv.trans
      (selectedP180ScalarFieldFibre e true).toEquiv.symm)
    simpa [d,e] using h
  have hsrc' : src = src' := by
    funext i
    let a := selectedP180ScalarSourceFibre d i
    let b := selectedP180ScalarSourceFibre e i
    let t : {l : Fin 2 // (s l).1 = i} ≃ {l : Fin 2 // (s' l).1 = i} :=
      Equiv.subtypeEquivRight (fun l => by rw [halloc l])
    have h := Fintype.card_congr (a.toEquiv.trans (t.trans b.toEquiv.symm))
    simpa [d,e] using h
  subst q'
  subst src'
  have hSource : s = s' := scalarSource_eq_of_vertices s s' hs hs' halloc
  subst s'
  let enum := jetKernelOneStepInputEnum f
  have hField (b : Bool) :
      (selectedP180ScalarFieldFibre d b).toEquiv = (selectedP180ScalarFieldFibre e b).toEquiv := by
    let a := selectedP180ScalarFieldFibre d b
    let a' := selectedP180ScalarFieldFibre e b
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

/-- Exhausting both oriented field fibres of a scalar shape makes the
underlying tuple balanced. -/
theorem selectedP180ScalarShape_balanced (d : SelectedP180ScalarShape) :
    let enum := jetKernelOneStepInputEnum d.fields
    let black (k : Fin (Fintype.card (Σ i, Fin (d.fields i)))) : Prop :=
      (d.legs (enum.symm k).1 (enum.symm k).2).1.2 = true
    Fintype.card {k // ¬ black k} = Fintype.card {k // black k} := by
  classical
  intro enum black
  let t : {k // ¬ black k} ≃
      {k // (d.legs (enum.symm k).1 (enum.symm k).2).1.2 = false} :=
    Equiv.subtypeEquivRight (fun _ => ⟨Bool.eq_false_of_not_eq_true, fun h => by simp [black,h]⟩)
  exact Fintype.card_congr (t.trans ((selectedP180ScalarFieldFibre d false).toEquiv.symm.trans
    (selectedP180ScalarFieldFibre d true).toEquiv))

/-- Constructing the ordered shape from its field words and source
allocation recovers that shape exactly. -/
theorem selectedP180ScalarShapeOfWords_self (d : SelectedP180ScalarShape) :
    selectedP180ScalarShapeOfWords d.fields_even d.fields_positive d.legs
      (fun l => (d.sourceSlots l).1) (selectedP180ScalarShape_balanced d) = d := by
  refine selectedP180ScalarShape_eq_of_words _ _ rfl HEq.rfl HEq.rfl ?_
  exact selectedP180ScalarShapeOfWords_sourceVertex d.fields_even d.fields_positive d.legs
    (fun l => (d.sourceSlots l).1) (selectedP180ScalarShape_balanced d)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
