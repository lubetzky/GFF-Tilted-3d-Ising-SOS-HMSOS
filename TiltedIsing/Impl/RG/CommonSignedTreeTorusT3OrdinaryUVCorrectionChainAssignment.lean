-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainGrouping
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainSectionLabels
import Mathlib.Tactic

/-! # The supported chain assignments at a fixed receiving word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The four labelled chain lengths in correction order `n`. -/
abbrev PhysicalT3ChainLengths (n : ℕ) := {r : Fin 4 → ℕ // (∑ l, r l) = n}

instance physicalT3ChainLengthsFinite (n : ℕ) : Finite (PhysicalT3ChainLengths n) := by
  let f (r : PhysicalT3ChainLengths n) (l : Fin 4) : Fin (n+1) := ⟨r.val l, by
    have h := Finset.single_le_sum (f := r.val) (fun i _ => Nat.zero_le (r.val i))
      (Finset.mem_univ l)
    rw [r.property] at h
    omega⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (funext fun l =>
    congrArg Fin.val (congrFun h l)))

/-- A common enumeration of the labelled links, used only to group the
two contracted blocks. -/
noncomputable def physicalT3ChainLinkOrder {n : ℕ} (r : PhysicalT3ChainLengths n) :
    (Σ l : Fin 4, Fin (r.val l)) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, r.property])

/-- On the labelled receiving leg `l`, the start and both coordinates
of every successive link stay in the section. The terminal coordinate
is the original receiving coordinate, including for an empty chain. -/
structure PhysicalT3ChainAssignment {ι : Type*} (color : ι → Bool)
    (output : Fin 4 → ι) (r : Fin 4 → ℕ) where
  start : Fin 4 → ι
  path : (l : Fin 4) → PhysicalT3NeumannChain ι (r l)
  colors : ∀ l j, color (path l j).1 = !color (start l) ∧
    color (path l j).2 = color (start l)
  receives : ∀ l, Fin.cons (α := fun _ => ι) (start l) (Prod.snd ∘ path l)
    (Fin.last (r l)) = output l

instance physicalT3ChainAssignmentFinite {ι : Type*} [Finite ι] (color : ι → Bool)
    (output : Fin 4 → ι) (r : Fin 4 → ℕ) : Finite (PhysicalT3ChainAssignment color output r) :=
  Finite.of_injective (fun a => (a.start,a.path)) (by
    rintro ⟨s,p,hs,hp⟩ ⟨s',p',hs',hp'⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl)

/-- The initial colour of the chain equals the colour at its actual
receiving slot. -/
theorem PhysicalT3ChainAssignment.start_color {ι : Type*} {color : ι → Bool}
    {output : Fin 4 → ι} {r : Fin 4 → ℕ} (b : PhysicalT3ChainAssignment color output r) :
    color ∘ b.start = color ∘ output := by
  funext l
  have tail_color (k : ℕ) (a : ι) (p : PhysicalT3NeumannChain ι k)
      (hp : ∀ j, color (p j).2 = color a) :
      color (Fin.cons (α := fun _ => ι) a (Prod.snd ∘ p) (Fin.last k)) = color a := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [Fin.cons_last]
      exact hp (Fin.last k)
  exact (tail_color (r l) (b.start l) (b.path l) (fun j => (b.colors l j).2)).symm.trans
    (congrArg color (b.receives l))

/-- Four chains with their labelled children and their within-child slot
orders. The lengths are the only dependency of the orbit. -/
abbrev PhysicalT3ChainPlacements {ι : Type*} (color : ι → Bool) (output : Fin 4 → ι) (n : ℕ) :=
  Σ r : PhysicalT3ChainLengths n,
    PhysicalT3ChainAssignment color output r.val × PhysicalT3LabelledCorrectionOrbit r.val n

/-- The native occurrence labels carrying a candidate chain placement.
This records an equality of physical coordinates after permuting the
original labelled slots, as well as the two blocks and original pairs. -/
@[expose] def PhysicalT3ChainPlacementMatches {ι : Type*} (color : ι → Bool)
    (output : Fin 4 → ι) {n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (π : Equiv.Perm (Fin 4))
    (tag : Fin (n+1)) (coords : Fin (n+n+4) → ι)
    (b : PhysicalT3ChainPlacements color output n) : Prop :=
  let r := b.1.val
  let black := color ∘ output
  let edge := physicalT3ChainLinkOrder b.1
  let orb := b.2.2
  orb.1 none = tag ∧
  ∃ (hdeg : ∀ i, (a.words i).length = physicalT3ChainChildDegree orb.1 i+2)
    (g : PhysicalT3ChainGrouping orb.1 black edge a H π),
    (∀ i j, g.slots ((a.words i).get j) =
      physicalT3ChainChildOrder black edge orb ⟨i,Fin.cast (hdeg i) j⟩) ∧
    coords ∘ g.slots.symm ∘ (physicalT3ChainGroupedSlots black edge).symm =
      physicalT3ChainSlotValue r black b.2.1.start b.2.1.path

/-- For a native correction vertex, there is at most one reference
placement with the prescribed receiving labels and original matching. -/
theorem physicalT3_chainPlacementMatches_unique {ι : Type*} (color : ι → Bool)
    (output : Fin 4 → ι) {n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (π : Equiv.Perm (Fin 4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (coords : Fin (n+n+4) → ι)
    (b b' : PhysicalT3ChainPlacements color output n)
    (h : PhysicalT3ChainPlacementMatches color output a H π tag coords b)
    (h' : PhysicalT3ChainPlacementMatches color output a H π tag coords b') :
    b = b' := by
  rcases b with ⟨r, b, p, perms⟩
  rcases b' with ⟨r', b', p', perms'⟩
  rcases h with ⟨hp,hd,g,hw,hc⟩
  rcases h' with ⟨hp',hd',g',hw',hc'⟩
  obtain ⟨hr,hread⟩ := g.readPlacement tag hp hlen
  obtain ⟨hr',hread'⟩ := g'.readPlacement tag hp' hlen
  have heq : r = r' := Subtype.ext (hr.symm.trans hr')
  subst r'
  have hpEq : p = p' := by
    have h := hread.symm.trans hread'
    apply Equiv.ext
    intro j
    obtain ⟨i,rfl⟩ := (Equiv.cast (congrArg PhysicalT3ReferenceChainVertex hr)).surjective j
    exact congrArg (fun e => e i) h
  subst p'
  let black := color ∘ output
  let edge := physicalT3ChainLinkOrder r
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) H.1.val
  let nativeLength (l : Fin 4) := G.dist (a.owner (Fin.natAdd (n+n) (π.symm l))) tag
  have helper (hr : nativeLength = r.val)
      (hread : physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 π =
        (Equiv.cast (congrArg PhysicalT3ReferenceChainVertex hr)).trans p)
      (g g' : PhysicalT3ChainGrouping p black edge a H π) : g = g' := by
    rcases r with ⟨r,hs⟩
    change nativeLength = r at hr
    subst r
    change physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 π = p at hread
    subst p
    exact (PhysicalT3ChainGrouping.subsingleton a tag hlen H π black edge).allEq _ _
  have hg : g = g' := helper hr hread g g'
  subst g'
  have hVal : (b.start,b.path) = (b'.start,b'.path) :=
    (physicalT3ChainSlotValueEquiv r.val black).injective (hc.symm.trans hc')
  have hb : b = b' := by
    cases b
    cases b'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hVal
    rfl
  subst b'
  obtain ⟨q,hq,hu⟩ := physicalT3_chainChildOrder_existsUnique_of_groupedOwner
    p black edge a hd g.slots g.owner
  exact congrArg (fun x => (⟨r,b,p,x⟩ : PhysicalT3ChainPlacements color output n))
    ((hu perms hw).trans (hu perms' hw').symm)

end TiltedIsing.Impl.RG.Packet3
