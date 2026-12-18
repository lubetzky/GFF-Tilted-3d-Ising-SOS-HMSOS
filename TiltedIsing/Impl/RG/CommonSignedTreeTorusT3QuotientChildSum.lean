-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3QuotientChildAddress
public import TiltedIsing.Impl.RG.JetKernelOneStepFinite
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # Finite quotient contraction on labelled production occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The selected torus vertex on the finite quotient. The input
coefficient is evaluated at its absolute ordered child word and at
the original allocated source subword. The native colour tests
belong to the supplied quotient input coefficient. -/
@[expose] noncomputable def physicalT3FiniteQuotientContraction
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ]))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (K : (i : Fin (s + 1)) → SourceWord → (Fin (a.words i).length → JetLeg × Q[Γ]) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) : ℂ :=
  (((s + 1).factorial : ℂ) * (word.length.factorial : ℂ))⁻¹ *
    ∑ f : Fin word.length → Fin (s + 1),
      (∏ i, ((subword word f i).length.factorial : ℂ)) *
        jetKernelOneStepAlternating (fun b y =>
          jetKernelOneStepDatumNormalization a *
            jetKernelOneStepFiniteContraction a g S
              (fun i β z => K i (subword word f i) (fun j => (β j, z j))) b y) α x

/-- At a single address the quotient representation preserves the native
scalar, the signed BBF channel and every ordered child coefficient. -/
theorem physicalT3QuotientProductionEquiv_weight
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ]))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (K : (i : Fin (s + 1)) → SourceWord → (Fin (a.words i).length → JetLeg × Q[Γ]) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S)) :
    let p' := physicalT3QuotientProductionEquiv Γ a word S p
    let v := physicalT3CutoffVertexEquiv a word (physicalT3QuotientWindow Γ S)
      α (fun j => (x j).out) p
    let y := jetKernelOneStepOccurrences p'.2.2.1.val (α ∘ p'.2.1) (x ∘ p'.2.1)
    (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p'.2.2.1.val)
          p.2.2.2.1.val p.2.2.2.2.val) *
      (∏ i, K i (subword word p.1 i) (physicalT3QuotientLeg Γ ∘ v.children i)) =
    (physicalT3CutoffVertexFactor word p'.1 p'.2.1 * jetKernelOneStepDatumNormalization a *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p'.2.2.1.val)
          p'.2.2.2.1.val p'.2.2.2.2.val) *
      ∏ i, K i (subword word p'.1 i) (fun j => y ((a.words i).get j)) := by
  intro p' v y
  have hword (i : Fin (s + 1)) :
      (physicalT3QuotientLeg Γ ∘ v.children i) = fun j => y ((a.words i).get j) :=
    funext (physicalT3QuotientProductionEquiv_child Γ a word S α x p i)
  simp_rw [hword]
  rfl

/-- The quotient contraction uses exactly the native allocation,
permutation, and BBF history. The two address maps in
`physicalT3QuotientProductionEquiv` keep each child in its original
slot order, so this equality requires no exterior collection. -/
theorem physicalT3FiniteQuotientContraction_eq_productionSum
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ]))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (K : (i : Fin (s + 1)) → SourceWord → (Fin (a.words i).length → JetLeg × Q[Γ]) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :
    physicalT3FiniteQuotientContraction Γ a word S g K α x =
      ∑ p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S),
        let p' := physicalT3QuotientProductionEquiv Γ a word S p
        let v := physicalT3CutoffVertexEquiv a word (physicalT3QuotientWindow Γ S)
          α (fun j => (x j).out) p
        (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p'.2.2.1.val)
            p.2.2.2.1.val p.2.2.2.2.val) *
          ∏ i, K i (subword word p.1 i) (physicalT3QuotientLeg Γ ∘ v.children i) := by
  let e := physicalT3QuotientProductionEquiv Γ a word S
  let term (p : (Fin word.length → Fin (s + 1)) × Equiv.Perm (Fin n) ×
      (↥S × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)) : ℂ :=
    let y := jetKernelOneStepOccurrences p.2.2.1.val (α ∘ p.2.1) (x ∘ p.2.1)
    physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p.2.2.1.val)
        p.2.2.2.1.val p.2.2.2.2.val *
      ∏ i, K i (subword word p.1 i) (fun j => y ((a.words i).get j))
  have hC (C : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a C =
        ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a C h.1.val h.2.val := by
    rw [renormalizedVertexCumulant_eq_bbf a heven, Fintype.sum_sigma]
    refine (Finset.sum_coe_sort _ _).symm.trans ?_
    exact Finset.sum_congr rfl (fun _ _ => (Finset.sum_coe_sort _ _).symm)
  calc
    _ = ∑ p, term p := by
      unfold physicalT3FiniteQuotientContraction jetKernelOneStepAlternating
      simp only [jetKernelOneStepFiniteContraction_apply, hC,
        Fintype.sum_prod_type, term, jetKernelOneStepInputProduct]
      simp_rw [← Finset.sum_coe_sort S, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro π _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro h _
      unfold physicalT3CutoffVertexFactor
      ring
    _ = _ := by
      rw [← e.sum_comp term]
      apply Finset.sum_congr rfl
      intro p _
      exact (physicalT3QuotientProductionEquiv_weight Γ a word S g K α x p).symm

/-- Given the finite child readout at each address, distribution
assigns one lower occurrence to each ordered child. The outer scalar
in the resulting row is the native vertex factor. -/
theorem physicalT3FiniteQuotientContraction_eq_nestedSum_of_childSum
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ]))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (K : (i : Fin (s + 1)) → SourceWord → (Fin (a.words i).length → JetLeg × Q[Γ]) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (Fibre : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S) → Fin (s + 1) → Type*)
    [∀ p i, Fintype (Fibre p i)] (amplitude : ∀ p i, Fibre p i → ℂ)
    (hChild : ∀ p i,
      let v := physicalT3CutoffVertexEquiv a word (physicalT3QuotientWindow Γ S)
        α (fun j => (x j).out) p
      K i (subword word p.1 i) (physicalT3QuotientLeg Γ ∘ v.children i) =
        ∑ h : Fibre p i, amplitude p i h) :
    physicalT3FiniteQuotientContraction Γ a word S g K α x =
      ∑ p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ S),
        let p' := physicalT3QuotientProductionEquiv Γ a word S p
        ∑ child : (i : Fin (s + 1)) → Fibre p i,
          (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
            renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p'.2.2.1.val)
              p.2.2.2.1.val p.2.2.2.2.val) *
            ∏ i, amplitude p i (child i) := by
  rw [physicalT3FiniteQuotientContraction_eq_productionSum Γ a heven]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  simp_rw [hChild p]
  rw [Fintype.prod_sum, Finset.mul_sum]

end TiltedIsing.Impl.RG.Packet3

