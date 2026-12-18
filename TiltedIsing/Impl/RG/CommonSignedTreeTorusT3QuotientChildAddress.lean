-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeCutoffVertex
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog

/-! # Quotient positions at a native torus production address -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Forget the representative of an occurrence position, keeping its
field label and derivative. -/
@[expose] def physicalT3QuotientLeg (Γ : AddSubgroup (ℤ × ℤ))
    (l : JetLeg × (ℤ × ℤ)) : JetLeg × Q[Γ] :=
  (l.1, (l.2 : Q[Γ]))

/-- A representative used to encode a quotient label in a lattice
production address. -/
@[expose] noncomputable def physicalT3QuotientLegRepresentative (Γ : AddSubgroup (ℤ × ℤ))
    (l : JetLeg × Q[Γ]) : JetLeg × (ℤ × ℤ) :=
  (l.1, l.2.out)

private theorem quotientLegRepresentative_project (Γ : AddSubgroup (ℤ × ℤ))
    (l : JetLeg × Q[Γ]) :
    physicalT3QuotientLeg Γ (physicalT3QuotientLegRepresentative Γ l) = l :=
  Prod.ext rfl (Quotient.out_eq l.2)

/-- Give each quotient internal assignment exactly one representative
in the lattice-valued production address. This uses a section of the
quotient before any geometric lifting or length test. -/
@[expose] noncomputable def physicalT3QuotientWindow
    (Γ : AddSubgroup (ℤ × ℤ)) {q : ℕ}
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ])) :
    Finset (Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
  S.image (fun z => physicalT3QuotientLegRepresentative Γ ∘ z)

/-- The lattice representative in the production address and the
native quotient internal assignment determine one another. -/
@[expose] noncomputable def physicalT3QuotientWindowEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {q : ℕ}
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ])) :
    ↥(physicalT3QuotientWindow Γ S) ≃ ↥S where
  toFun z := ⟨physicalT3QuotientLeg Γ ∘ z.val, by
    obtain ⟨y, hy, hz⟩ := Finset.mem_image.mp z.property
    have h : physicalT3QuotientLeg Γ ∘ z.val = y := by
      rw [← hz]
      exact funext (fun i => quotientLegRepresentative_project Γ (y i))
    exact h.symm ▸ hy⟩
  invFun z := ⟨physicalT3QuotientLegRepresentative Γ ∘ z.val, Finset.mem_image_of_mem _ z.property⟩
  left_inv z := by
    apply Subtype.ext
    obtain ⟨y, _, hz⟩ := Finset.mem_image.mp z.property
    change physicalT3QuotientLegRepresentative Γ ∘ (physicalT3QuotientLeg Γ ∘ z.val) = z.val
    rw [← hz]
    exact funext (fun i => congrArg (physicalT3QuotientLegRepresentative Γ)
      (quotientLegRepresentative_project Γ (y i)))
  right_inv z := by
    apply Subtype.ext
    exact funext (fun i => quotientLegRepresentative_project Γ (z.val i))

/-- Both directions preserve the labelled allocation, output permutation
and BBF deletion history. Only the internal position coordinates change. -/
@[expose] noncomputable def physicalT3QuotientProductionEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ])) :
    PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S) ≃
      (Fin word.length → Fin s) × Equiv.Perm (Fin n) ×
        (↥S × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
    ((physicalT3QuotientWindowEquiv Γ S).prodCongr (Equiv.refl _)))

/-- The two production address maps extend to a dependent family of
lower occurrences in the original ordered child slots. -/
@[expose] noncomputable def physicalT3QuotientProductionEquiv_children
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ]))
    (Fibre : ((Fin word.length → Fin s) × Equiv.Perm (Fin n) ×
      (↥S × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)) → Fin s → Type*) :
    (Σ p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S),
      (i : Fin s) → Fibre (physicalT3QuotientProductionEquiv Γ a word S p) i) ≃
    Σ p : (Fin word.length → Fin s) × Equiv.Perm (Fin n) ×
      (↥S × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex), (i : Fin s) → Fibre p i :=
  Equiv.sigmaCongrLeft (β := fun p => (i : Fin s) → Fibre p i)
    (physicalT3QuotientProductionEquiv Γ a word S)

/-- On each ordered child slot, reading the production occurrence
and then passing to the quotient gives the native absolute site label. -/
theorem physicalT3QuotientProductionEquiv_child
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ])) (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S))
    (i : Fin s) (j : Fin (a.words i).length) :
    let p' := physicalT3QuotientProductionEquiv Γ a word S p
    let v := physicalT3CutoffVertexEquiv a word (physicalT3QuotientWindow Γ S)
      α (fun j => (x j).out) p
    physicalT3QuotientLeg Γ (v.children i j) =
      jetKernelOneStepOccurrences p'.2.2.1.val (α ∘ p'.2.1) (x ∘ p'.2.1) ((a.words i).get j) := by
  intro p' v
  change physicalT3QuotientLeg Γ
      (jetKernelOneStepOccurrences p.2.2.1.val (α ∘ p.2.1)
        ((fun j => (x j).out) ∘ p.2.1) ((a.words i).get j)) =
    jetKernelOneStepOccurrences (physicalT3QuotientLeg Γ ∘ p.2.2.1.val)
      (α ∘ p.2.1) (x ∘ p.2.1) ((a.words i).get j)
  generalize (a.words i).get j = l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply]
  · simp only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply]
    exact Prod.ext rfl (Quotient.out_eq _)

/-- At the corresponding absolute site word the native child coefficient
has the same origin normalization and leg gauges as the independent
site-word evaluator, before any exterior pairing. -/
theorem physicalT3SiteWordCoefficient_atAbsoluteWord
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (K : FiniteVolumeJetRows Γ)
    (weight : ℕ → ℂ) {d : ℕ} (k : Fin (2 * d))
    (v : Fin (k.val + 2) → JetLeg × Q[Γ]) :
    finiteVolumeBBFSiteWordCoefficient Γ τ K weight
        ⟨k, (finiteVolumeBBFSiteWordCoordinates Γ k.val).symm v⟩ =
      weight k.val / (Fintype.card Q[Γ] : ℂ) *
        (K k.val (Prod.fst ∘ v) (fun j => (v j.succ).2 - (v 0).2) *
          ∏ j : Fin (k.val + 1),
            finiteVolumeBBFLegGauge Γ τ (v j.succ).1.1 ((v j.succ).2 - (v 0).2)) := by
  rfl

end TiltedIsing.Impl.RG.Packet3

