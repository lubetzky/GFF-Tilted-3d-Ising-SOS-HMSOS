-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3QuotientChildSum
public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode

/-! # Ordered child addresses of a finite torus production vertex -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The exterior degree and the uncollected ordered site slots of a
quotient child coefficient. -/
abbrev QuotientWord (T : RGTorusShape) := Σ d : ℕ, Fin d → JetLeg × Q[T]

/-- A finite section of one native torus production operation.
The internal assignments, outgoing words and receiving sites are fixed
before the coefficient is evaluated. -/
structure QuotientProductionCutoff (T : RGTorusShape) where
  order : ℕ
  datum : JetKernelOneStepColorDatum (order + 1)
  internal : Finset (Fin (datum.pairs + datum.pairs) → JetLeg × Q[T])
  outgoing : Finset (Fin datum.external → JetLeg × Q[T])
  receiving : Finset (Fin datum.external → Q[T])

/-- A shell cutoff gives each original production datum one window.
The retained selections and masks are part of the datum. -/
structure QuotientShellCutoff (T : RGTorusShape) where
  productions : Finset (QuotientProductionCutoff T)
  uniqueDatum : Set.InjOn
    (fun b : QuotientProductionCutoff T =>
      (⟨b.order, b.datum⟩ : Σ r : ℕ, JetKernelOneStepColorDatum (r + 1)))
    (↑productions : Set (QuotientProductionCutoff T))

noncomputable abbrev QuotientProductionCutoff.pairs {T : RGTorusShape} (F : QuotientProductionCutoff T) :=
  F.datum.pairs

noncomputable abbrev QuotientProductionCutoff.degree {T : RGTorusShape} (F : QuotientProductionCutoff T) :=
  F.datum.external

noncomputable abbrev QuotientProductionCutoff.family {T : RGTorusShape}
    (F : QuotientProductionCutoff T) := F.datum.family

theorem QuotientProductionCutoff.even {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (i : Fin (F.order + 1)) : Even (F.family.words i).length :=
  (F.datum.length i).symm ▸ F.datum.even i

/-- The original colour selection tests all slots, including those
that survive as exterior output. -/
@[expose] def QuotientProductionCutoff.matchesColor {T : RGTorusShape}
    (F : QuotientProductionCutoff T) (i : Fin (F.order + 1))
    (u : Fin (F.family.words i).length → JetLeg × Q[T]) : Prop :=
  F.datum.mask i (Prod.fst ∘ u)

/-- The independent coefficient at one native quotient vertex. Its
inputs and output are in raw kernel units. -/
@[expose] noncomputable def QuotientProductionCutoff.coefficient {T : RGTorusShape}
    (F : QuotientProductionCutoff T)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ)
    (w : SourceWord) (u : Fin F.degree → JetLeg × Q[T]) : ℂ :=
  physicalT3FiniteQuotientContraction Γ[T] F.family w F.internal g
    (fun i w v => if F.matchesColor i v then K w ⟨_, v⟩ else 0) (Prod.fst ∘ u) (Prod.snd ∘ u)

/-- The exact lower child address supplied by a native production vertex. -/
@[expose] noncomputable def QuotientProductionCutoff.childWord {T : RGTorusShape}
    (F : QuotientProductionCutoff T) (w : SourceWord)
    (u : Fin F.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal))
    (i : Fin (F.order + 1)) : QuotientWord T :=
  let v := physicalT3CutoffVertexEquiv F.family w (physicalT3QuotientWindow Γ[T] F.internal)
    (Prod.fst ∘ u) (fun j => (u j).2.out) p
  ⟨_, physicalT3QuotientLeg Γ[T] ∘ v.children i⟩

/-- At every Wick slot, reading its prepared child by the original
owner and word slot gives the actual absolute quotient position.
This includes slots later used in a grouped residual entry. -/
theorem QuotientProductionCutoff.childWord_ownerSlot
    {T : RGTorusShape} (F : QuotientProductionCutoff T) (w : SourceWord)
    (u : Fin F.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal))
    (t : Fin (F.pairs + F.pairs + F.degree)) :
    let p' := physicalT3QuotientProductionEquiv Γ[T] F.family w F.internal p
    (F.childWord w u p (F.family.owner t)).2 (F.family.wordSlot t) =
      jetKernelOneStepOccurrences p'.2.2.1.val (Prod.fst ∘ u ∘ p'.2.1)
        (Prod.snd ∘ u ∘ p'.2.1) t := by
  intro p'
  have h := physicalT3QuotientProductionEquiv_child Γ[T] F.family w F.internal
    (Prod.fst ∘ u) (Prod.snd ∘ u) p (F.family.owner t) (F.family.wordSlot t)
  let slots := jetKernelOneStepOccurrences p'.2.2.1.val (Prod.fst ∘ u ∘ p'.2.1)
    (Prod.snd ∘ u ∘ p'.2.1)
  exact h.trans (congrArg slots (F.family.get_wordSlot t))

/-- An exact child fibre inhabits only its original colour sector. -/
@[expose] def QuotientProductionCutoff.ChildFibre {T : RGTorusShape}
    (F : QuotientProductionCutoff T) (w : SourceWord)
    (u : Fin F.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal))
    (i : Fin (F.order + 1)) (Lower : SourceWord → QuotientWord T → Type) :=
  let v := physicalT3CutoffVertexEquiv F.family w (physicalT3QuotientWindow Γ[T] F.internal)
    (Prod.fst ∘ u) (fun j => (u j).2.out) p
  {_h : Lower (subword w p.1 i) (F.childWord w u p i) //
    F.matchesColor i (physicalT3QuotientLeg Γ[T] ∘ v.children i)}

noncomputable instance QuotientProductionCutoff.childFibreFintype {T : RGTorusShape}
    (F : QuotientProductionCutoff T) (w : SourceWord)
    (u : Fin F.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal))
    (i : Fin (F.order + 1)) (Lower : SourceWord → QuotientWord T → Type)
    [∀ w v, Fintype (Lower w v)] :
    Fintype (F.ChildFibre w u p i Lower) := by
  unfold QuotientProductionCutoff.ChildFibre
  infer_instance

/-- The native weight of a fixed occurrence vertex. Its BBF channel
keeps the same internal assignment and deletion history as the
independent quotient contraction. -/
@[expose] noncomputable def QuotientProductionCutoff.vertexWeight {T : RGTorusShape}
    (F : QuotientProductionCutoff T)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ) (w : SourceWord)
    (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal)) :
    ℂ :=
  let p' := physicalT3QuotientProductionEquiv Γ[T] F.family w F.internal p
  physicalT3CutoffVertexFactor w p.1 p.2.1 * jetKernelOneStepDatumNormalization F.family *
    renormalizedVertexBBFChannel F.family (jetKernelOneStepCovariance g p'.2.2.1.val)
      p.2.2.2.1.val p.2.2.2.2.val

/-- A binding at every exact child word distributes the independent
quotient contraction over the original child fibres. The domain still
contains the native masks, Wick assignment and deletion histories. -/
theorem QuotientProductionCutoff.coefficient_eq_occurrenceSum_of_childSum
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ)
    (Lower : SourceWord → QuotientWord T → Type) [∀ w v, Fintype (Lower w v)]
    (amp : ∀ w v, Lower w v → ℂ) (hK : ∀ w v, K w v = ∑ a, amp w v a)
    (w : SourceWord) (u : Fin F.degree → JetLeg × Q[T]) :
    F.coefficient g K w u =
      ∑ p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal),
        ∑ h : (i : Fin (F.order + 1)) → F.ChildFibre w u p i Lower,
          F.vertexWeight g w p * ∏ i, amp (subword w p.1 i) (F.childWord w u p i) (h i).val := by
  classical
  unfold QuotientProductionCutoff.coefficient
  apply physicalT3FiniteQuotientContraction_eq_nestedSum_of_childSum Γ[T] F.family F.even w
    F.internal g _ (Prod.fst ∘ u) (Prod.snd ∘ u)
    (fun p i => F.ChildFibre w u p i Lower)
    (fun p i h => amp (subword w p.1 i) (F.childWord w u p i) h.val)
  intro p i
  let a := physicalT3CutoffVertexEquiv F.family w (physicalT3QuotientWindow Γ[T] F.internal)
    (Prod.fst ∘ u) (fun j => (u j).2.out) p
  let ok := F.matchesColor i (physicalT3QuotientLeg Γ[T] ∘ a.children i)
  change (if ok then K (subword w p.1 i) (F.childWord w u p i) else 0) =
    ∑ h : {_h : Lower (subword w p.1 i) (F.childWord w u p i) // ok},
      amp (subword w p.1 i) (F.childWord w u p i) h.val
  rw [← Finset.sum_subtype (Finset.univ.filter fun _ => ok)
    (fun _ => by by_cases ho : ok <;> simp [ho]), Finset.sum_filter]
  by_cases ho : ok <;> simp [ho, hK]

/-- The quotient weight of a single chosen lower atom in every child
slot. The address transport uses exactly the donor's native weight
identity, before evaluating a retained exterior word. -/
theorem QuotientProductionCutoff.vertexWeight_mul_children
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ) (w : SourceWord)
    (u : Fin F.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal))
    (c : Fin (F.order + 1) → ℂ) :
    let p' := physicalT3QuotientProductionEquiv Γ[T] F.family w F.internal p
    F.vertexWeight g w p * ∏ i, c i =
      (physicalT3CutoffVertexFactor w p'.1 p'.2.1 * jetKernelOneStepDatumNormalization F.family *
        renormalizedVertexBBFChannel F.family (jetKernelOneStepCovariance g p'.2.2.1.val)
          p'.2.2.2.1.val p'.2.2.2.2.val) * ∏ i, c i := by
  exact physicalT3QuotientProductionEquiv_weight Γ[T] F.family w F.internal g
    (fun i _ _ => c i) (Prod.fst ∘ u) (Prod.snd ∘ u) p

/-- The nested address equivalence on the exact prepared child fibres.
The quotient side tests the same colour sector and reads the same
allocated subword and the same absolute ordered sites. -/
@[expose] noncomputable def QuotientProductionCutoff.preparedChildrenEquiv
    {T : RGTorusShape} (F : QuotientProductionCutoff T) (w : SourceWord)
    (u : Fin F.degree → JetLeg × Q[T]) (Lower : SourceWord → QuotientWord T → Type) :
    let Address := (Fin w.length → Fin (F.order + 1)) × Equiv.Perm (Fin F.degree) ×
          (↥F.internal × JetKernelOneStepWickHistories F.family.blackVertex F.family.whiteVertex)
    let Child (p : Address) (i : Fin (F.order + 1))
        (j : Fin (F.family.words i).length) :=
      jetKernelOneStepOccurrences p.2.2.1.val
        (Prod.fst ∘ u ∘ p.2.1) (Prod.snd ∘ u ∘ p.2.1) ((F.family.words i).get j)
    (Σ p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal),
      (i : Fin (F.order + 1)) → F.ChildFibre w u p i Lower) ≃
    (Σ p : Address, (i : Fin (F.order + 1)) →
      {_h : Lower (subword w p.1 i) ⟨_, Child p i⟩ // F.matchesColor i (Child p i)}) := by
  intro Address Child
  let e := physicalT3QuotientProductionEquiv Γ[T] F.family w F.internal
  let Fibre (p : Address) (i : Fin (F.order + 1)) :=
    {_h : Lower (subword w p.1 i) ⟨_, Child p i⟩ // F.matchesColor i (Child p i)}
  have h (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal))
      (i : Fin (F.order + 1)) : F.ChildFibre w u p i Lower = Fibre (e p) i := by
    let q := physicalT3QuotientLeg Γ[T] ∘
      (physicalT3CutoffVertexEquiv F.family w (physicalT3QuotientWindow Γ[T] F.internal)
        (Prod.fst ∘ u) (fun j => (u j).2.out) p).children i
    have hword : q = Child (e p) i :=
      funext (physicalT3QuotientProductionEquiv_child Γ[T] F.family w F.internal
        (Prod.fst ∘ u) (Prod.snd ∘ u) p i)
    change ({_h : Lower (subword w p.1 i) ⟨_, q⟩ // F.matchesColor i q} : Type) =
      {_h : Lower (subword w p.1 i) ⟨_, Child (e p) i⟩ // F.matchesColor i (Child (e p) i)}
    rw [hword]
  exact (Equiv.sigmaCongrRight (fun p => Equiv.piCongrRight (fun i =>
    Equiv.cast (h p i)))).trans
      (physicalT3QuotientProductionEquiv_children Γ[T] F.family w F.internal Fibre)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

