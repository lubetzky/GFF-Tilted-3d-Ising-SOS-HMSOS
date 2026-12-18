-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityCoefficients

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The shared lift and diagonal-translation action prove reference independence of all three
actual enlarged sums; the already established positive-budget estimate supplies the bound
clause of `prop:sos-mixed-envelopes#locality-and-bound` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_locality_and_bound :
    SosEnlargedCoefficientLocality ∧
      (∃ C β₀ : ℝ, 0 < C ∧
        ∀ (β : ℝ), β₀ ≤ β →
          ∀ (n Θ₁ Θ₂ : ℕ+) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
            (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
            (P : Finset (PeriodicTile n Θ₁ Θ₂)),
            sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
                ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) ∧
              sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
                ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ)))) := by
  refine ⟨?_, sosMixedEnvelopes_totalAndFat_positiveBudgetBound⟩
  intro β n Θ₁ Θ₂ S φ ψ hφ hψ P hPφ hPψ hconn
  obtain ⟨K, hK⟩ :=
    sosMixedEnvelopes_sharedLift φ ψ hφ hψ P hPφ hPψ hconn
  let φ' := sosMixedLiftTranslateReference K φ
  let hφ' := sosMixedLiftTranslate_monotone K φ hφ
  have hface : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K) := by
    intro t ht
    have h := hK t ht
    exact ⟨h.1.symm, h.2⟩
  have heq := sosMixedEnvelopes_patternFaceSet_eq
    φ ψ hφ hψ P hPφ hPψ K hface
  have himage : surfacePlaquetteImage φ'.1 = surfacePlaquetteImage φ.1 := by
    simpa [φ', sosMixedLiftTranslateReference] using
      sosMixedLiftTranslate_surfacePlaquetteImage K φ.1
  have hPφ' : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ'.1 := by
    intro t ht
    obtain ⟨q, hq, hproj⟩ := hPφ ht
    refine ⟨q, ?_, hproj⟩
    rw [himage]
    exact hq
  let F := sosMixedEnvelopes_patternFaceSet φ' hφ' P
  have hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F := by
    rw [← heq]
  have hFφ : F ⊆ orientedReferenceFaces φ'.1 := fun q hq => hq.1
  have hFψ : F ⊆ orientedReferenceFaces ψ.1 := by
    intro q hq
    change q ∈ sosMixedEnvelopes_patternFaceSet φ' hφ' P at hq
    rw [heq] at hq
    exact hq.1
  have hlocalFull := sosMixedEnvelopes_localCoefficient_eq
    (φ := φ') (ψ := ψ) (hφ := hφ') (hψ := hψ) S P hPφ' hPψ F
    (Set.Subset.rfl) hfaceψ hFφ hFψ
  have hlocalThinFat := sosMixedEnvelopes_localThinFatCoefficient_eq
    (φ := φ') (ψ := ψ) (hφ := hφ') (hψ := hψ) S P hPφ' hPψ F
    (Set.Subset.rfl) hfaceψ hFφ hFψ
  have htranslate := sosMixedTranslateEnlargedCoefficients_eq K φ hφ S P
  refine ⟨htranslate.1.trans hlocalFull, ?_⟩
  exact ⟨htranslate.2.1.trans hlocalThinFat.1,
    htranslate.2.2.trans hlocalThinFat.2⟩

/-- Assembly of the source proposition from the completed locality-and-bound node and the
previously compiled expansion, thin/fat envelope, and rooted-count clauses
(Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_statement_node : SosMixedEnvelopesStatement :=
  sosMixedEnvelopes_of_locality sosMixedEnvelopes_locality_and_bound.1

/-! ## `prop:sos-mixed-envelopes#locality-and-bound`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_locality_and_bound :
    SosEnlargedCoefficientLocality ∧
      (∃ C β₀ : ℝ, 0 < C ∧
        ∀ (β : ℝ), β₀ ≤ β →
          ∀ (n Θ₁ Θ₂ : ℕ+) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
            (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
            (P : Finset (PeriodicTile n Θ₁ Θ₂)),
            sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
                ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) ∧
              sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
                ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))))
```

* Locality's references, monotonicity proofs, pattern `P`, projected containment hypotheses and
  connected quotient support occur in the first conjunct `SosEnlargedCoefficientLocality`.
* The full coefficient and thin coefficient equalities for those references are the first two
  equality clauses in that definition; the fat coefficient equality is its third clause.
* The uniform large-β total and fat bounds appear in the second conjunct with the positive
  constant `C` and threshold `β₀`; this is the already proved positive-budget estimate.
* The fixed quotient retains all torus period offsets through `sosMixedEnvelopes_sharedLift` and
  its translated face-slice equivalence.

-/

/-! ## `prop:sos-mixed-envelopes`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_statement_node : SosMixedEnvelopesStatement
```

* The locality-and-bound clause is the first conjunct of `SosMixedEnvelopesStatement`, supplied
  by `sosMixedEnvelopes_locality_and_bound.1`.
* The exact enlarged expansion, coefficient split, thin and fat envelopes, fatness criterion,
  and rooted counts are the remaining clauses of `SosMixedEnvelopesStatement`; they are assembled
  by `sosMixedEnvelopes_of_locality` from their compiled declarations.

-/

end
end TiltedIsing.Impl.Sos
end
