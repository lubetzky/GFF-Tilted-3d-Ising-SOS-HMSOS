-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # Haar measure in pinned tree-line coordinates -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem measurePreserving_translate_fiber
    {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    [AddCommGroup G] [MeasurableAdd₂ G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (ν : Measure X) [SigmaFinite ν] (d : X → G) (hd : Measurable d) :
    MeasurePreserving (fun p : G × X => (p.1 + d p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  let S : G × X → G × X := fun p => (p.1 + d p.2, p.2)
  have hS : Measurable S := (measurable_fst.add (hd.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hS, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hS]
  change (∫⁻ q, (f ∘ S) q ∂μ.prod ν) = _
  rw [lintegral_prod_symm' _ (hf.comp hS), lintegral_prod_symm' _ hf]
  apply lintegral_congr
  intro x
  have h := (measurePreserving_add_right μ (d x)).lintegral_comp
    (hf.comp (measurable_id.prodMk (measurable_const (a := x))))
  exact h

/-- With the root translation fixed, replacing the remaining vertex
translations by the oriented child-minus-parent tree displacements
preserves their product Haar measure. Each parent precedes its child.
The affine offsets can be arbitrary, since each removed leaf uses
translation invariance in its own coordinate. -/
theorem referencePlanar_measurePreserving_orderedTreeCoordinates
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (n : ℕ) (root : G) (p : Fin n → Fin (n+1)) (hp : ∀ i, (p i).val ≤ i.val)
    (d : Fin n → G) :
    let Q := Measure.pi (fun _ : Fin n => μ)
    MeasurePreserving (fun (y : Fin n → G) i => y i + (d i - Fin.cons (α := fun _ => G) root y (p i))) Q Q := by
  dsimp only
  induction n with
  | zero =>
    have h : (fun (y : Fin 0 → G) i => y i + (d i - Fin.cons (α := fun _ => G) root y (p i))) = id := by
      funext y i
      exact Fin.elim0 i
    rw [h]
    exact MeasurePreserving.id _
  | succ n ih =>
    let l := Fin.last n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) l
    let ν := Measure.pi (fun _ : Fin n => μ)
    let p' (i : Fin n) : Fin (n+1) :=
      (p i.castSucc).castLT (by have hi := hp i.castSucc; omega)
    let r : Fin (n+1) := (p l).castLT (by have hl := hp l; omega)
    let F (y : Fin n → G) (i : Fin n) := y i + (d i.castSucc - Fin.cons (α := fun _ => G) root y (p' i))
    let c (y : Fin n → G) := d l - Fin.cons (α := fun _ => G) root y r
    have hF : MeasurePreserving F ν ν :=
      ih p' (fun i => hp i.castSucc) (d ∘ Fin.castSucc)
    have hc : Measurable c := by
      unfold c
      refine measurable_const.sub ?_
      refine Fin.cases ?_ (fun i => ?_) r
      · simp only [Fin.cons_zero]
        exact measurable_const
      · simp only [Fin.cons_succ]
        exact measurable_pi_apply i
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) => μ)) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) l
    have hs := measurePreserving_translate_fiber μ ν c hc
    have h := (he.symm e).comp (((MeasurePreserving.id μ).prod hF).comp (hs.comp he))
    convert h using 1
    funext y i
    have hes (z : G) (t : Fin n → G) : e.symm (z,t) = Fin.snoc t z := by
      simp [e, l, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
    have hcons (j : Fin (n+1)) :
        Fin.cons (α := fun _ => G) root y j.castSucc = Fin.cons (α := fun _ => G) root (Fin.init y) j := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · rfl
    have hey : e y = (y l, Fin.init y) := by
      apply e.symm.injective
      rw [e.symm_apply_apply, hes, Fin.snoc_init_self]
    change y i + (d i - Fin.cons (α := fun _ => G) root y (p i)) =
      e.symm ((e y).1 + c (e y).2, F (e y).2) i
    rw [hey, hes]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      change y l + (d l - Fin.cons (α := fun _ => G) root y (p l)) = y l + c (Fin.init y)
      unfold c
      rw [show p l = r.castSucc from Fin.ext rfl, hcons]
    · rw [Fin.snoc_castSucc]
      change y i.castSucc + (d i.castSucc - Fin.cons (α := fun _ => G) root y (p i.castSucc)) =
        y i.castSucc + (d i.castSucc - Fin.cons (α := fun _ => G) root (Fin.init y) (p' i))
      rw [show p i.castSucc = (p' i).castSucc from Fin.ext rfl, hcons]

/-- The pinned displacement chart preserves Haar measure with any
vertex labeling, when the parent relation decreases the rank. -/
theorem referencePlanar_measurePreserving_treeCoordinates
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddRightInvariant]
    {n : ℕ} (root : Fin (n+1)) (a : G) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → G) :
    let I := {i : Fin (n+1) // i ≠ root}
    let Q := Measure.pi (fun _ : I => μ)
    let extend (y : I → G) (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j, hj⟩ else a
    MeasurePreserving (fun (y : I → G) (i : I) => y i + (d i - extend y (p i))) Q Q := by
  classical
  intro I Q extend
  let σ := Tuple.sort rank
  have hσ : Monotone (rank ∘ σ) := Tuple.monotone_sort rank
  have hidx (i j : Fin (n+1)) (h : rank i < rank j) : σ.symm i < σ.symm j := by
    by_contra! hh
    have h' := hσ hh
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
    exact (not_le_of_gt h) h'
  have hroot : σ.symm root = 0 := by
    by_contra hh
    have hi : σ 0 ≠ root := fun h => hh (by rw [← h, σ.symm_apply_apply])
    have h := hidx root (σ 0) (hr _ hi)
    rw [σ.symm_apply_apply] at h
    exact (Fin.not_lt_zero _) h
  let f (i : Fin n) : I := ⟨σ i.succ, by
    intro h
    have he := congrArg σ.symm h
    rw [σ.symm_apply_apply, hroot] at he
    exact Fin.succ_ne_zero i he⟩
  have hfi : Function.Injective f := by
    intro i j h
    exact Fin.succ_injective _ (σ.injective (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    intro x
    have h0 : σ.symm x.val ≠ 0 := by
      rw [← hroot]
      exact fun h => x.property (σ.symm.injective h)
    refine ⟨(σ.symm x.val).pred h0, Subtype.ext ?_⟩
    change σ ((σ.symm x.val).pred h0).succ = x.val
    rw [Fin.succ_pred, σ.apply_symm_apply]
  let e : Fin n ≃ I := Equiv.ofBijective f ⟨hfi,hfs⟩
  let p' (i : Fin n) : Fin (n+1) := σ.symm (p (e i))
  have hpa (i : Fin n) : (p' i).val ≤ i.val := by
    have h := hidx (p (e i)) (e i).val (hp (e i))
    change p' i < σ.symm (σ i.succ) at h
    rw [σ.symm_apply_apply] at h
    exact Nat.le_of_lt_succ h
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => G) e
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin n => μ)) Q :=
    measurePreserving_piCongrLeft (fun _ : I => μ) e
  have h := hE.comp ((referencePlanar_measurePreserving_orderedTreeCoordinates
    μ n a p' hpa (d ∘ e)).comp (hE.symm E))
  convert h using 1
  funext y i
  let k := e.symm i
  have hi : e k = i := e.apply_symm_apply i
  have hY (j : Fin n) : E.symm y j = y (e j) := rfl
  have hExt (j : Fin (n+1)) : extend y (σ j) = Fin.cons (α := fun _ => G) a (E.symm y) j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · have h0 : σ 0 = root := by rw [← hroot, σ.apply_symm_apply]
      simp [extend, h0]
    · have hj : σ j.succ ≠ root := (f j).property
      simp only [extend, dite_eq_left hj, Fin.cons_succ, hY]
      rfl
  have hParent := hExt (p' k)
  rw [show σ (p' k) = p i by simp [p', hi]] at hParent
  have hEk (z : Fin n → G) : E z i = z k := by
    rw [← hi]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G) e z k
  simp only [Function.comp_apply, hEk]
  change y i + (d i - extend y (p i)) =
    E.symm y k + (d (e k) - Fin.cons (α := fun _ => G) a (E.symm y) (p' k))
  rw [hY, hi, hParent]

end TiltedIsing.Impl.RG
