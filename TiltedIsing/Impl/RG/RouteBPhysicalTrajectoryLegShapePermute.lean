-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLegShapeExt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShape

/-! # Local field permutations of a shape with retained legs

The analogue, for a shape with `t` retained legs `out`, of the scalar local field permutation
`SelectedPlaneShape.permuteScalarFields` and of the reindexings of the shape fibre and of the
matchings (`routeBScalarAllocationFieldPermEquiv`, `routeBScalarAllocationMatchingPermEquiv`).
The retained legs stay attached to their own slots; only the field order at each vertex and the
sorting of the black and white lists change. -/

public section

open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The allocation datum of a shape: the number of further vertices, the field degrees and the
owner of every ordered source. -/
abbrev RouteBShapeKey (m : ℕ) := Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))

/-- The allocation datum of a shape. -/
@[expose] def routeBShapeKeyOf {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out) : RouteBShapeKey m :=
  ⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩

/-- Shapes with retained legs and a fixed allocation datum form a finite set. -/
theorem routeBShape_keyed_finite {t m : ℕ} (out : Fin t → SelectedPlaneLeg)
    (key : RouteBShapeKey m) :
    Finite {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key} := by
  let Words (k : RouteBShapeKey m) := ∀ v, Fin (k.2.1 v) → SelectedPlaneLeg
  let castWords {a b : RouteBShapeKey m} (h : a = b) (w : Words a) : Words b := h ▸ w
  have castWords_heq {a b : RouteBShapeKey m} (h : a = b) (w : Words a) :
      HEq (castWords h w) w := by
    cases h
    rfl
  let N : ℕ := ∑ i : Fin (key.1+1), key.2.1 i
  let Slots := {f : Fin t → ℕ // ∀ a, f a < N}
  letI : Finite Slots := Finite.of_injective
    (fun f a => (⟨f.1 a, f.2 a⟩ : Fin N)) (fun f g h => Subtype.ext (funext fun a =>
      congrArg Fin.val (congrFun h a)))
  let S := {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key}
  have hN (s : S) : Fintype.card (Σ i, Fin (s.val.fields i)) = N := by
    have h1 := congrArg (fun k : RouteBShapeKey m => ∑ i : Fin (k.1+1), k.2.1 i) s.property
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact h1
  let encode (s : S) : Words key × Slots :=
    (castWords s.property s.val.legs,
      ⟨fun a => (jetKernelOneStepInputEnum s.val.fields (s.val.pick (.inr (.inr a)))).val,
        fun a => (hN s) ▸ (jetKernelOneStepInputEnum s.val.fields
          (s.val.pick (.inr (.inr a)))).isLt⟩)
  letI : Finite (Words key) := by
    dsimp only [Words]
    infer_instance
  refine Finite.of_injective encode ?_
  intro s s' h
  have hKey := s.property.trans s'.property.symm
  have hArity := congrArg Sigma.fst hKey
  have hFields : HEq s.val.fields s'.val.fields :=
    (Sigma.mk.inj_iff.mp (congrArg (fun k : RouteBShapeKey m =>
      (⟨k.1,k.2.1⟩ : Σ r : ℕ, Fin (r+1) → ℕ)) hKey)).2
  have hOwner (l : Fin m) : (s.val.sourceSlots l).1.val = (s'.val.sourceSlots l).1.val :=
    congrArg (fun k : RouteBShapeKey m => (k.2.2 l).val) hKey
  have hLegs : HEq s.val.legs s'.val.legs :=
    (castWords_heq s.property s.val.legs).symm.trans
      ((heq_of_eq (congrArg Prod.fst h)).trans (castWords_heq s'.property s'.val.legs))
  have hOut (a : Fin t) :
      (jetKernelOneStepInputEnum s.val.fields (s.val.pick (.inr (.inr a)))).val =
        (jetKernelOneStepInputEnum s'.val.fields (s'.val.pick (.inr (.inr a)))).val :=
    congrFun (congrArg Subtype.val (congrArg Prod.snd h)) a
  exact Subtype.ext (routeBShape_eq_of_data s.val s'.val hArity hFields hLegs hOwner hOut)

/-- The two sorting permutations after transporting the local field slots. -/
@[expose] noncomputable def SelectedPlaneShape.legFieldCutSorts
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    Equiv.Perm (Fin s.q) × Equiv.Perm (Fin s.q) :=
  let pick := s.pick.trans (Equiv.sigmaCongrRight π)
  let slot := jetKernelOneStepInputEnum s.fields ∘ pick
  (finiteWindowOrderCut (fun i => slot (.inl i))
    ((jetKernelOneStepInputEnum s.fields).injective.comp
      (pick.injective.comp Sum.inl_injective)),
   finiteWindowOrderCut (fun i => slot (.inr (.inl i)))
    ((jetKernelOneStepInputEnum s.fields).injective.comp
      (pick.injective.comp (Sum.inr_injective.comp Sum.inl_injective))))

/-- Transport the field slots of a shape and sort its black and white lists in the new order.
The source allocation and the retained legs stay in their slots. -/
@[expose] noncomputable def SelectedPlaneShape.permuteLegFields
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) : SelectedPlaneShape (m := m) out := by
  let transport := Equiv.sigmaCongrRight π
  let pick := s.pick.trans transport
  let b := (s.legFieldCutSorts π).1
  let w := (s.legFieldCutSorts π).2
  refine { s with
    legs := fun v i => s.legs v ((π v).symm i)
    pick := relabelPick pick b w 1
    black := ?_
    white := ?_
    black_ordered := ?_
    white_ordered := ?_
    output := ?_ }
  · intro i
    let k := s.pick (.inl (b i))
    change (s.legs (transport.symm (transport k)).1 (transport.symm (transport k)).2).1.2 = true
    rw [Equiv.symm_apply_apply]
    exact s.black (b i)
  · intro i
    let k := s.pick (.inr (.inl (w i)))
    change (s.legs (transport.symm (transport k)).1 (transport.symm (transport k)).2).1.2 = false
    rw [Equiv.symm_apply_apply]
    exact s.white (w i)
  · change StrictMono ((fun i => jetKernelOneStepInputEnum s.fields (pick (.inl i))) ∘ b)
    exact finiteWindowOrderCut_strictMono _ _
  · change StrictMono ((fun i => jetKernelOneStepInputEnum s.fields (pick (.inr (.inl i)))) ∘ w)
    exact finiteWindowOrderCut_strictMono _ _
  · intro k
    let x := s.pick (.inr (.inr k))
    change s.legs (transport.symm (transport x)).1 (transport.symm (transport x)).2 = out k
    rw [Equiv.symm_apply_apply]
    exact s.output k

theorem SelectedPlaneShape.permuteLegFields_legs
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (v : Fin (s.r+1)) (l : Fin (s.fields v)) :
    (s.permuteLegFields π).legs v l = s.legs v ((π v).symm l) := rfl

/-- The permutation at each vertex and the two sorting permutations account for every
transported fast slot. The ordered source slots are independent of the sorting permutations. -/
theorem SelectedPlaneShape.permuteLegFields_fastSlots
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    let u := s.permuteLegFields π
    ∃ b w : Equiv.Perm (Fin s.q),
      (∀ i, u.pick (.inl i) = Equiv.sigmaCongrRight π (s.pick (.inl (b i)))) ∧
      (∀ i, u.pick (.inr (.inl i)) = Equiv.sigmaCongrRight π (s.pick (.inr (.inl (w i))))) ∧
      (∀ a, u.pick (.inr (.inr a)) = Equiv.sigmaCongrRight π (s.pick (.inr (.inr a)))) ∧
      u.sourceSlots = s.sourceSlots :=
  ⟨(s.legFieldCutSorts π).1, (s.legFieldCutSorts π).2,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Permuting by `π` and then by the inverses is the identity. -/
theorem SelectedPlaneShape.permuteLegFields_inv
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    (s.permuteLegFields π).permuteLegFields (fun v => (π v).symm) = s := by
  refine routeBShape_eq_of_data _ _ rfl HEq.rfl ?_ (fun _ => rfl) ?_
  · apply heq_of_eq
    funext v l
    exact congrArg (s.legs v) ((π v).symm_apply_apply l)
  · intro a
    change (jetKernelOneStepInputEnum s.fields
      ((Equiv.sigmaCongrRight (fun v => (π v).symm))
        ((Equiv.sigmaCongrRight π) (s.pick (.inr (.inr a)))))).val = _
    have h : (Equiv.sigmaCongrRight (fun v => (π v).symm))
        ((Equiv.sigmaCongrRight π) (s.pick (.inr (.inr a)))) = s.pick (.inr (.inr a)) := by
      rcases s.pick (.inr (.inr a)) with ⟨v, l⟩
      simp
    rw [h]

variable {t m : ℕ} {out : Fin t → SelectedPlaneLeg}

/-- Local field permutations reorder the keyed shape fibre at fixed source allocation, preserving
a predicate `P` that is invariant under permuting the legs of each vertex. -/
@[expose] noncomputable def routeBLegFieldPermEquiv
    (P : SelectedPlaneShape (m := m) out → Prop)
    (hP : ∀ (s : SelectedPlaneShape (m := m) out) π, P s ↔ P (s.permuteLegFields π))
    (key : RouteBShapeKey m)
    (π : ∀ v, Equiv.Perm (Fin (key.2.1 v))) :
    {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key ∧ P s} ≃
    {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key ∧ P s} := by
  let S := {s : SelectedPlaneShape (m := m) out // routeBShapeKeyOf s = key ∧ P s}
  let Pm (k : RouteBShapeKey m) := ∀ v, Equiv.Perm (Fin (k.2.1 v))
  let order (s : S) (p : Pm key) : ∀ v, Equiv.Perm (Fin (s.val.fields v)) :=
    cast (congrArg Pm s.property.1.symm) p
  let move (p : Pm key) (s : S) : S :=
    ⟨s.val.permuteLegFields (order s p), s.property.1, (hP s.val _).mp s.property.2⟩
  let rev (p : Pm key) : Pm key := fun v => (p v).symm
  have hOrder (s : S) (p : Pm key) (v : Fin (s.val.r+1)) :
      order s (rev p) v = (order s p v).symm := by
    have hcast (a b : _) (h : a = b) (q : Pm b) :
        cast (congrArg Pm h.symm) (fun v => (q v).symm) =
          (fun v => (cast (congrArg Pm h.symm) q v).symm) := by
      cases h
      rfl
    exact congrFun (hcast _ _ s.property.1 p) v
  have hinv (p : Pm key) (s : S) : move (rev p) (move p s) = s := by
    apply Subtype.ext
    have h := s.val.permuteLegFields_inv (order s p)
    have e : order (move p s) (rev p) = fun v => (order s p v).symm := by
      funext v
      exact hOrder s p v
    change (s.val.permuteLegFields (order s p)).permuteLegFields (order (move p s) (rev p)) = _
    rw [e]
    exact h
  refine ⟨move π, move (rev π), hinv π, ?_⟩
  intro s
  exact hinv (rev π) s

/-- The matching reindexing compensates the two new orders of the fast slots. -/
@[expose] noncomputable def routeBLegMatchingPermEquiv
    (s : SelectedPlaneShape (m := m) out) (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    Equiv.Perm (Fin s.q) ≃ Equiv.Perm (Fin (s.permuteLegFields π).q) :=
  wickRelabel (s.legFieldCutSorts π).1.symm (s.legFieldCutSorts π).2.symm

/-- After transporting the matching, each of its two slots is the image of the original slot under
the same local field permutation. -/
theorem routeB_legMatchingPermEquiv_slots
    (s : SelectedPlaneShape (m := m) out) (π : ∀ v, Equiv.Perm (Fin (s.fields v)))
    (σ : Equiv.Perm (Fin s.q)) (i : Fin s.q) :
    let u := s.permuteLegFields π
    let e := (s.legFieldCutSorts π).2.symm
    let τ := routeBLegMatchingPermEquiv s π σ
    u.pick (.inr (.inl (e i))) = Equiv.sigmaCongrRight π (s.pick (.inr (.inl i))) ∧
    u.pick (.inl (τ (e i))) = Equiv.sigmaCongrRight π (s.pick (.inl (σ i))) := by
  intro u e τ
  constructor
  · change Equiv.sigmaCongrRight π
        (s.pick (.inr (.inl ((s.legFieldCutSorts π).2 (e i))))) = _
    rw [show (s.legFieldCutSorts π).2 (e i) = i from Equiv.apply_symm_apply _ _]
  · rw [show τ (e i) = (s.legFieldCutSorts π).1.symm (σ i) from wickRelabel_apply _ _ _ _]
    change Equiv.sigmaCongrRight π
        (s.pick (.inl ((s.legFieldCutSorts π).1 ((s.legFieldCutSorts π).1.symm (σ i))))) = _
    rw [Equiv.apply_symm_apply]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
