-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
public import TiltedIsing.Impl.RG.RenormalizedTreeFields
import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # Labelled addresses of a native contraction at a finite cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Production addresses after expanding the labelled source allocation,
output alternation, finite internal window and BBF cumulant. -/
abbrev PhysicalT3ProductionVertex {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))) :=
  (Fin word.length → Fin s) × Equiv.Perm (Fin n) ×
    (↥S × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)

/-- The same cutoff addresses in the original child-word order. The
retained occurrences belong to the declared output permutation. The
integrated occurrences, reconstructed from the child words, lie in
the given window. A repeated physical label still has distinct slots. -/
@[ext] structure PhysicalT3CutoffVertex {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) where
  allocation : Fin word.length → Fin s
  permutation : Equiv.Perm (Fin n)
  children : (i : Fin s) → Fin (a.words i).length → JetLeg × (ℤ × ℤ)
  internal_mem : (fun j => children (a.owner (Fin.castAdd n j))
    (a.wordSlot (Fin.castAdd n j))) ∈ S
  retained_eq : ∀ j : Fin n,
    children (a.owner (Fin.natAdd (q + q) j)) (a.wordSlot (Fin.natAdd (q + q) j)) =
      (α (permutation j), x (permutation j))
  history : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex

/-- Reassemble the internal Wick occurrences by their child addresses. -/
@[expose] noncomputable def PhysicalT3CutoffVertex.internal {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin s) (q + q + n)} {word : SourceWord}
    {S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))}
    {α : Fin n → JetLeg} {x : Fin n → ℤ × ℤ} (v : PhysicalT3CutoffVertex a word S α x) :
    ↥S :=
  ⟨fun j => v.children (a.owner (Fin.castAdd n j)) (a.wordSlot (Fin.castAdd n j)),
    v.internal_mem⟩

private theorem childAddress_get {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N)
    (i : Fin s) (j : Fin (a.words i).length) :
    (⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ :
      Σ k : Fin s, Fin (a.words k).length) = ⟨i, j⟩ :=
  a.word_slots_bijective.injective (a.get_wordSlot ((a.words i).get j))

/-- Both address maps keep the original source slots, output permutation
and BBF deletion history. The proof reconstructs all child slots, even
when geometric addresses repeat. -/
@[expose] noncomputable def physicalT3CutoffVertexEquiv {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    PhysicalT3ProductionVertex a word S ≃ PhysicalT3CutoffVertex a word S α x where
  toFun p :=
    let y := jetKernelOneStepOccurrences p.2.2.1.val (α ∘ p.2.1) (x ∘ p.2.1)
    { allocation := p.1
      permutation := p.2.1
      children := fun i j => y ((a.words i).get j)
      internal_mem := by
        simpa only [y, a.get_wordSlot, jetKernelOneStepOccurrences, Fin.append_left] using
          p.2.2.1.property
      retained_eq := by
        intro j
        simp only [y, a.get_wordSlot, jetKernelOneStepOccurrences, Fin.append_right,
          Function.comp_apply]
      history := p.2.2.2 }
  invFun v := (v.allocation, v.permutation, v.internal, v.history)
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
    funext j
    simp only [PhysicalT3CutoffVertex.internal, a.get_wordSlot, jetKernelOneStepOccurrences,
      Fin.append_left]
  right_inv v := by
    suffices h : (fun i j => jetKernelOneStepOccurrences v.internal.val
        (α ∘ v.permutation) (x ∘ v.permutation) ((a.words i).get j)) = v.children by
      exact PhysicalT3CutoffVertex.ext rfl rfl h rfl
    have hAll (j : Fin (q + q + n)) :
        jetKernelOneStepOccurrences v.internal.val (α ∘ v.permutation) (x ∘ v.permutation) j =
          v.children (a.owner j) (a.wordSlot j) :=
      Fin.addCases (fun _ => Fin.append_left ..) (fun k => (Fin.append_right ..).trans
        (v.retained_eq k).symm) j
    funext i j
    exact (hAll _).trans
      (congrArg (fun p : Σ k : Fin s, Fin (a.words k).length => v.children p.1 p.2)
        (childAddress_get a i j))

/-- Connected-order, labelled allocation and output-alternation factor.
The native field factorial and Wick factor belong to the contraction. -/
@[expose] noncomputable def physicalT3CutoffVertexFactor {s n : ℕ} (word : SourceWord)
    (f : Fin word.length → Fin s) (π : Equiv.Perm (Fin n)) : ℂ :=
  ((s.factorial : ℂ) * (word.length.factorial : ℂ))⁻¹ *
    (∏ i, ((subword word f i).length.factorial : ℂ)) *
    ((n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ))

/-- Weight computed in the production order, before reindexing the
internal occurrences into child words. -/
@[expose] noncomputable def physicalT3ProductionVertexWeight {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + n)} {word : SourceWord}
    {S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))}
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (U : SourceWord → Raw)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (p : PhysicalT3ProductionVertex a word S) : ℂ :=
  let f := p.1
  let π := p.2.1
  let (z, h) := p.2.2
  physicalT3CutoffVertexFactor word f π * (jetKernelOneStepDatumNormalization a *
    (jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask (fun i => U (subword word f i)))
        (jetKernelOneStepOccurrences z.val (α ∘ π) (x ∘ π)) *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z.val) h.1.val h.2.val))

/-- Weight evaluated directly from the child words. Each actual child
coefficient is tested against the native colour mask in child order. -/
@[expose] noncomputable def PhysicalT3CutoffVertex.weight {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + n)} {word : SourceWord}
    {S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))}
    {α : Fin n → JetLeg} {x : Fin n → ℤ × ℤ}
    (v : PhysicalT3CutoffVertex a word S α x)
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (U : SourceWord → Raw) : ℂ :=
  physicalT3CutoffVertexFactor word v.allocation v.permutation *
    (jetKernelOneStepDatumNormalization a *
      ((∏ i, sourceRGRawMaskedInput a mask (fun k => U (subword word v.allocation k))
          i (Prod.fst ∘ v.children i) (Prod.snd ∘ v.children i)) *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g v.internal.val)
          v.history.1.val v.history.2.val))

/-- Equality holds on each individual address, with its sign and every
factorial. In particular it holds before exterior or source summation. -/
theorem physicalT3CutoffVertexEquiv_weight {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (U : SourceWord → Raw)
    (p : PhysicalT3ProductionVertex a word S) :
    (physicalT3CutoffVertexEquiv a word S α x p).weight mask g U =
      physicalT3ProductionVertexWeight mask g U α x p := by
  rcases p with ⟨f, π, z, h⟩
  have hz : ((physicalT3CutoffVertexEquiv a word S α x (f, π, z, h)).internal : ↥S) = z :=
    congrArg (fun p : PhysicalT3ProductionVertex a word S => p.2.2.1)
      ((physicalT3CutoffVertexEquiv a word S α x).left_inv (f, π, z, h))
  unfold PhysicalT3CutoffVertex.weight
  rw [hz]
  rfl

end TiltedIsing.Impl.RG.Packet3
