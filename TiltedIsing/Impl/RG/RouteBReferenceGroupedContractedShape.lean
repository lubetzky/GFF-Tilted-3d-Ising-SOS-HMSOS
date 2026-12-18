-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedWordPick
public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceOwners

/-! # Contracted plane shapes grouped by arity, child words and source owners -/

public section

open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- All indices of a contracted plane shape with fixed retained degree and source order.
The owner map determines the ordered source allocation. The exterior labels are read
from the ordered pick. -/
structure RouteBGroupedContractedShape (f m : ℕ) where
  r : ℕ
  fields : Fin (r+1) → ℕ
  even : ∀ i, Even (fields i)
  positive : ∀ i, 0 < fields i
  legs : ∀ i, Fin (fields i) → SelectedPlaneLeg
  owner : Fin m → Fin (r+1)
  cut : RouteBFixedWordContractedPick fields (fun i l => (legs i l).1) f

private abbrev ContractedShape (f m : ℕ) :=
  {x : Σ β : Fin f → SelectedPlaneLeg, SelectedPlaneShape (m := m) β // x.2.r = 0 → 0 < x.2.q}

private def groupShape {f m : ℕ} (x : ContractedShape f m) : RouteBGroupedContractedShape f m :=
  let s := x.val.2
  ⟨s.r,s.fields,s.fields_even,s.fields_positive,s.legs,
    fun l => (s.sourceSlots l).1,
    s.q,s.pick,s.black,s.white,s.black_ordered,s.white_ordered,x.property⟩

private noncomputable def ungroupShape {f m : ℕ}
    (x : RouteBGroupedContractedShape f m) : ContractedShape f m :=
  let P := x.cut.2.val
  ⟨⟨fun l => x.legs (P (.inr (.inr l))).1 (P (.inr (.inr l))).2,
    { r := x.r
      fields := x.fields
      fields_even := x.even
      fields_positive := x.positive
      sources := finiteWindowAllocationDegree x.owner
      legs := x.legs
      q := x.cut.1
      pick := P
      sourceSlots := finiteWindowAllocationSlots x.owner
      sourceSlots_ordered := finiteWindowAllocationSlots_strictMono x.owner
      black := x.cut.2.property.1
      white := x.cut.2.property.2.1
      black_ordered := x.cut.2.property.2.2.1
      white_ordered := x.cut.2.property.2.2.2.1
      output := fun _ => rfl }⟩, x.cut.2.property.2.2.2.2⟩

private abbrev SourceAlloc (m s : ℕ) :=
  Σ n : Fin s → ℕ, {e : Fin m ≃ Σ v, Fin (n v) // ∀ v, StrictMono (fun l => e.symm ⟨v,l⟩)}

private theorem sourceAlloc_eq_grouped
    {m s : ℕ} (src : Fin s → ℕ) (keep : Fin m ≃ Σ v, Fin (src v))
    (ord : ∀ v, StrictMono (fun l => keep.symm ⟨v,l⟩)) :
    let owner (l : Fin m) := (keep l).1
    (⟨finiteWindowAllocationDegree owner, finiteWindowAllocationSlots owner,
        finiteWindowAllocationSlots_strictMono owner⟩ : SourceAlloc m s) = ⟨src,keep,ord⟩ := by
  dsimp only
  obtain ⟨hDegree,hSlots⟩ := packet9RouteB_sourceSlots_eq_groupedAllocation src keep ord
  generalize hOwner : (fun l => (keep l).1) = owner at hDegree hSlots ⊢
  have hSrc := funext hDegree
  subst src
  have hId : (Equiv.sigmaCongrRight fun i => finCongr (hDegree i)) = Equiv.refl _ := by
    apply Equiv.ext
    rintro ⟨i,l⟩
    rfl
  rw [hId, Equiv.trans_refl] at hSlots
  subst keep
  rfl

private theorem groupShape_left_inv (f m : ℕ) :
    Function.LeftInverse (@ungroupShape f m) (@groupShape f m) := by
  rintro ⟨⟨β,⟨r,F,he,hp,src,legs,q,P,keep,ord,hb,hw,hbo,hwo,hout⟩⟩,hc⟩
  have hOut := funext hout
  subst β
  apply Subtype.ext
  let shape (a : SourceAlloc m (r+1)) :
      SelectedPlaneShape (m := m) (fun l => legs (P (.inr (.inr l))).1 (P (.inr (.inr l))).2) :=
    ⟨r,F,he,hp,a.1,legs,q,P,a.2.val,a.2.property,hb,hw,hbo,hwo,fun _ => rfl⟩
  exact congrArg (fun a => Sigma.mk _ (shape a)) (sourceAlloc_eq_grouped src keep ord)

private theorem groupShape_right_inv (f m : ℕ) :
    Function.RightInverse (@ungroupShape f m) (@groupShape f m) := by
  rintro ⟨r,F,he,hp,legs,owner,cut⟩
  have hOwner : (fun l => (finiteWindowAllocationSlots owner l).1) = owner := by
    funext l
    rfl
  exact congrArg (fun a => RouteBGroupedContractedShape.mk r F he hp legs a cut) hOwner

/-- Group the actual contracted plane shapes by their incoming words and owner map.
The inverse uses the ordered source slots for that owner map and keeps every fast
and exterior leg label. -/
noncomputable def routeBGroupedContractedShapeEquiv (f m : ℕ) :
    {x : Σ β : Fin f → SelectedPlaneLeg, SelectedPlaneShape (m := m) β // x.2.r = 0 → 0 < x.2.q} ≃
      RouteBGroupedContractedShape f m where
  toFun := groupShape
  invFun := ungroupShape
  left_inv := groupShape_left_inv f m
  right_inv := groupShape_right_inv f m

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
