-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional

/-! # The restated joint-limit contract against the generic joint-diagonal conclusion

Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The generic
conclusion `JointDiagonalLimitStatement` of `Probability/JointDiagonalCorollary.lean` (the
shape of Corollary 6.14 [`cor:history-joint-diagonal`], produced by `jointDiagonal_of_annealedLocality`) implies the
restated Interface contract `InterfaceJointDiagonalLimitStatement` on the product carrier, after
reindexing the sequence from `ℕ` to `ℕ+`. This checks that the restatement is the
shape the provider theorem delivers (with the base datum `Fin 3`, see `InterfaceJointCarrier`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl

/-- Convergence along `ℕ+` is convergence of the reindexed sequence along `ℕ`. -/
theorem tendsto_pnat_atTop_iff {α : Type*} {l : Filter α} (f : ℕ+ → α) :
    Tendsto f atTop l ↔ Tendsto (fun n : ℕ => f n.succPNat) atTop l := by
  have h1 : Tendsto (fun n : ℕ => n.succPNat) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b =>
      ⟨(b : ℕ), fun a ha => by
        rw [← PNat.coe_le_coe]
        simp only [Nat.succPNat_coe]
        omega⟩
  have h2 : Tendsto (fun m : ℕ+ => m.natPred) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b =>
      ⟨b.succPNat, fun a ha => by
        rw [← PNat.coe_le_coe] at ha
        simp only [Nat.succPNat_coe] at ha
        change b ≤ (a : ℕ) - 1
        omega⟩
  constructor
  · intro h
    exact h.comp h1
  · intro h
    have := h.comp h2
    refine this.congr fun m => ?_
    simp

/-- The translation action of the joint carrier transfers cofinite mixing along `Multiplicative`. -/
theorem tendsto_cofinite_ofAdd {α : Type*} {l : Filter α} (G : Multiplicative (ℤ × ℤ) → α)
    (h : Tendsto G cofinite l) : Tendsto (fun v : ℤ × ℤ => G (Multiplicative.ofAdd v)) cofinite l :=
  h.comp (Multiplicative.ofAdd.injective.tendsto_cofinite)

/-- Corollary 6.14 [`cor:history-joint-diagonal`] on the product carrier, from the generic joint
diagonal conclusion for the reindexed sequence (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). Conditional helper: the
hypothesis is the output of `jointDiagonal_of_annealedLocality_of_kernelLaw` at the Interface
data (base `Fin 3`, surface `Option (Finset InterfaceJointLimitGroup)`, planarity `isSome`,
horizontal face `orientation = 2`); it is not a source result. -/
theorem interfaceJointDiagonalLimit_of_jointDiagonalLimitStatement
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
    (h : JointDiagonalLimitStatement (V := InterfaceJointLimitBase)
      (W := InterfaceJointLimitSurface)
      (fun n : ℕ => (P n.succPNat : Measure InterfaceJointLimitConfiguration))
      (fun w : InterfaceJointLimitSurface => w.isSome)
      {b : InterfaceJointLimitBase | b = 2}) :
    InterfaceJointDiagonalLimitStatement P := by
  obtain ⟨Q, hQprob, hloc, -, ⟨hstat, hmix⟩, ⟨hpos, hface, hcond⟩, hplanar, huniq⟩ := h
  -- the local convergence predicates agree after reindexing
  have hlocP : ∀ μ : Measure InterfaceJointLimitConfiguration,
      InterfaceJointConvergesLocally (fun n => (P n : Measure _)) μ ↔
        jointLimitLocally
          (fun n : ℕ => (P n.succPNat : Measure InterfaceJointLimitConfiguration)) μ := by
    intro μ
    constructor
    · intro hμ A C s
      exact (tendsto_pnat_atTop_iff _).1 (hμ A C s)
    · intro hμ A C s
      exact (tendsto_pnat_atTop_iff _).2 (hμ A C s)
  refine ⟨⟨Q, hQprob⟩, ⟨(hlocP Q).2 hloc, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨fun v => ?_, fun E F hE hF => ?_⟩
    · rw [interfaceJointLimitShift_eq]
      exact hstat (Multiplicative.ofAdd v)
    · simp only [interfaceJointLimitShift_eq]
      exact tendsto_cofinite_ofAdd
        (fun g : JointDiagonalShift => Q.real (E ∩ jointLimitTranslation g ⁻¹' F))
        (hmix E F hE hF)
  · unfold InterfaceJointHorizontalConditioningStatement
    refine ⟨hpos, ?_, ?_⟩
    · exact (tendsto_pnat_atTop_iff _).2 hface
    · intro A C S
      exact (tendsto_pnat_atTop_iff _).2 (hcond A C S)
  · exact hplanar
  · rintro μ' ⟨hμ'loc, -⟩
    apply Subtype.ext
    exact huniq μ' μ'.property ((hlocP μ').1 hμ'loc)

end TiltedIsing.Impl.Transfer

end

/-!
## Statement — `interfaceJointDiagonalLimit_of_jointDiagonalLimitStatement`

Source: Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (statement) and
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (proof). This theorem is CONDITIONAL (the name contains `_of_`); it is a consistency
check of the restatement and not a source result.

Lean statement, verbatim:

```lean
theorem interfaceJointDiagonalLimit_of_jointDiagonalLimitStatement
 (P: ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
 (h: JointDiagonalLimitStatement (V := InterfaceJointLimitBase)
 (W := InterfaceJointLimitSurface)
 (fun n: ℕ => (P n.succPNat: Measure InterfaceJointLimitConfiguration))
 (fun w: InterfaceJointLimitSurface => w.isSome)
 {b: InterfaceJointLimitBase | b = 2}):
 InterfaceJointDiagonalLimitStatement P
```

Quantifier order and constants: no constants; `P` is fixed before the hypothesis. Premise: the
generic joint-diagonal conclusion for the reindexed sequence `n ↦ P (n+1)`, which is what
`jointDiagonal_of_annealedLocality_of_kernelLaw` delivers from the annealed locality inputs
(`hstat`, `hface`, `hbaseConv`, `hbaseMix`, `hann'`, `hcov`, `hlift`, `hKplanar` of
`Transfer/InterfaceJointDiagonalLimit.lean`, instantiated at base `Fin 3`). The premise is discharged
neither here nor anywhere in the repository for the Interface carrier: the instance of the
provider is stated with the base `Fin 3 × ℤ` (rooted heights), for which the stationarity premise
`hstat` fails (see `InterfaceJointCarrier`), so it must be re-instantiated at the base `Fin 3`.
-/
