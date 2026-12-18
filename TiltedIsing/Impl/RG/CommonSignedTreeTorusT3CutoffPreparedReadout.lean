-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3QuotientChildSum

/-! # Consuming the S-10 binding at original quotient child slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- An absolute native quotient word carries its degree and ordered site slots. -/
abbrev PhysicalT3AbsoluteQuotientWord (Γ : AddSubgroup (ℤ × ℤ)) :=
  Σ d : ℕ, Fin d → JetLeg × Q[Γ]

/-- The S-10 input for one fixed cutoff and depth. Specialize `K` to the
independently prepared raw coefficient and `Fibre` to the native prepared
atoms. This requires equality before exterior evaluation. -/
@[expose] def PhysicalT3PreparedQuotientBinding
    {Γ : AddSubgroup (ℤ × ℤ)}
    (K : SourceWord → PhysicalT3AbsoluteQuotientWord Γ → ℂ)
    (Fibre : SourceWord → PhysicalT3AbsoluteQuotientWord Γ → Type*)
    [∀ w v, Fintype (Fibre w v)] (amplitude : ∀ w v, Fibre w v → ℂ) : Prop :=
  ∀ w v, K w v = ∑ h : Fibre w v, amplitude w v h

/-- Each upper child reads its original ordered quotient slots. -/
@[expose] noncomputable def physicalT3PreparedChildWordAt
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ])) (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S))
    (i : Fin (s + 1)) : PhysicalT3AbsoluteQuotientWord Γ :=
  let v := physicalT3CutoffVertexEquiv a word (physicalT3QuotientWindow Γ S)
    α (fun j => (x j).out) p
  ⟨(a.words i).length, physicalT3QuotientLeg Γ ∘ v.children i⟩

/-- Instantiate the native distribution with S-10 at the exact source
subword and absolute child word. The torus weight is the inherited
production factor times the unchanged child amplitudes. -/
theorem physicalT3FiniteQuotientContraction_eq_occurrences_of_preparedBinding
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ]))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg × Q[Γ]) → Prop)
    (K : SourceWord → PhysicalT3AbsoluteQuotientWord Γ → ℂ)
    (Fibre : SourceWord → PhysicalT3AbsoluteQuotientWord Γ → Type*)
    [∀ w v, Fintype (Fibre w v)] (amplitude : ∀ w v, Fibre w v → ℂ)
    (hS10 : PhysicalT3PreparedQuotientBinding K Fibre amplitude)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :
    let child := physicalT3PreparedChildWordAt Γ a word S α x
    physicalT3FiniteQuotientContraction Γ a word S g
      (fun i w v => if mask i v then K w ⟨(a.words i).length,v⟩ else 0) α x =
      ∑ p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S),
        let p' := physicalT3QuotientProductionEquiv Γ a word S p
        ∑ h : (i : Fin (s + 1)) →
          {h : Fibre (subword word p.1 i) (child p i) // mask i (child p i).2},
          (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
            renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p'.2.2.1.val)
              p.2.2.2.1.val p.2.2.2.2.val) *
            ∏ i, amplitude (subword word p.1 i) (child p i) (h i).val := by
  intro child
  let lower (p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S)) (i : Fin (s + 1)) :=
    {h : Fibre (subword word p.1 i) (child p i) // mask i (child p i).2}
  refine physicalT3FiniteQuotientContraction_eq_nestedSum_of_childSum
    Γ a heven word S g (fun i w v => if mask i v then K w ⟨(a.words i).length,v⟩ else 0) α x
    lower (fun p i h => amplitude (subword word p.1 i) (child p i) h.val) ?_
  intro p i
  let z := child p i
  let w := subword word p.1 i
  change (if mask i z.2 then K w z else 0) =
    ∑ h : {h : Fibre w z // mask i z.2}, amplitude w z h.val
  have hsum : (∑ h : {h : Fibre w z // mask i z.2}, amplitude w z h.val) =
      ∑ h ∈ Finset.univ.filter (fun _ : Fibre w z => mask i z.2), amplitude w z h :=
    (Finset.sum_subtype _ (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _).symm
  rw [hsum, hS10 w z]
  by_cases hm : mask i z.2 <;> simp [hm]

end TiltedIsing.Impl.RG.Packet3
