-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCarrierTests

/-! # Intrinsic finite histories and actual periodic copies

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. This is the carrier and energy part of the
comparison on a prescribed embedded window. Exhaustive contributing
windows and their geometric source thresholds are separate obligations.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (W : Finset Cube) (T : Set Cube) (hWT : (W : Set Cube) ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ W,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hWV : ∀ j : Fin 2, (W : Set Cube) ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hstar : ∀ j : Fin 2, ∀ x ∈ axisPlanePoint (j.castAdd 1) '' (W : Set Cube),
      ∀ y, SqStarAdj x y → y ∈ V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))

/-- Copying and lifting actual intrinsic histories are inverse on an
embedded physical window, retaining both unordered defect families. -/
def planarHistory_periodicWindowEquiv :
    SosConfinedPlanarHistory (planarHistory_reference φ hφ) W ≃
      SosEmbeddedHistory φ hφ (W : Set Cube) :=
  (planarHistory_windowEquiv φ W hφ).trans
    (sosSmallLocality_historyEquiv φ hφ (W : Set Cube) T W.finite_toSet
      hWT hT hnb V hWV hstar hV)

/-- Each physical stage energy agrees with the corresponding source
period-cell energy, with the intermediate reference retained. -/
theorem planarHistory_periodicWindowEquiv_stageEnergy
    (h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W) :
    let k := (planarHistory_periodicWindowEquiv φ hφ W T hWT hT hnb V hWV hstar hV h).1
    h.1.excess1 = ((TiltedIsing.isingEnergy n k.intermediate : ℤ) -
        TiltedIsing.isingEnergy n φ.1 : ℝ) ∧
    h.1.excess2 = ((TiltedIsing.isingEnergy n k.finalSurface : ℤ) -
        TiltedIsing.isingEnergy n k.intermediate : ℝ) := by
  let a := planarHistory_localize φ W hφ h
  have he := sosSmallLocality_historyEquiv_stageEnergy φ hφ (W : Set Cube) T W.finite_toSet
    hWT hT hnb V hWV hstar hV a
  have hh := planarHistory_forget_localize φ W hφ h
  have h₁ := congrArg SosFinitePlanarHistory.excess1 hh
  have h₂ := congrArg SosFinitePlanarHistory.excess2 hh
  change ((a.outerExcess : ℝ) = h.1.excess1) at h₁
  change ((a.innerExcess : ℝ) = h.1.excess2) at h₂
  constructor
  · exact h₁.symm.trans (by simpa only [Int.cast_sub, Int.cast_natCast, planarHistory_periodicWindowEquiv,
      Equiv.trans_apply, planarHistory_windowEquiv, Equiv.coe_fn_mk, a] using congrArg (fun z : ℤ => (z : ℝ)) he.1)
  · exact h₂.symm.trans (by simpa only [Int.cast_sub, Int.cast_natCast, planarHistory_periodicWindowEquiv,
      Equiv.trans_apply, planarHistory_windowEquiv, Equiv.coe_fn_mk, a] using congrArg (fun z : ℤ => (z : ℝ)) he.2)

/-- The intrinsic physical Boltzmann energy agrees with the actual
periodic history energy under the carrier equivalence. -/
theorem planarHistory_periodicWindowEquiv_excess
    (h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W) :
    h.1.excess =
      (planarHistory_periodicWindowEquiv φ hφ W T hWT hT hnb V hWV hstar hV h).1.excess := by
  let a := planarHistory_localize φ W hφ h
  have hh := planarHistory_forget_localize φ W hφ h
  calc
    h.1.excess = (planarHistory_forget φ W hφ a).excess :=
      congrArg SosFinitePlanarHistory.excess hh.symm
    _ = a.excess := rfl
    _ = _ := sosSmallLocality_historyEquiv_excess φ hφ (W : Set Cube) T W.finite_toSet
      hWT hT hnb V hWV hstar hV a

include hWT hT hnb hWV hstar hV in
/-- Reindex any restriction of the intrinsic decorated-history sum.
The restriction remains explicit on the inverse intrinsic history. -/
theorem planarHistory_periodicWindowWeightSum (β : ℝ)
    (A : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W → Prop)
    [DecidablePred A] :
    let e := planarHistory_periodicWindowEquiv φ hφ W T hWT hT hnb V hWV hstar hV
    (∑' h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W,
      if A h then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) =
    ∑' k : SosEmbeddedHistory φ hφ (W : Set Cube),
      if A (e.symm k) then ENNReal.ofReal (Real.exp (-β * k.1.excess)) else 0 := by
  let e := planarHistory_periodicWindowEquiv φ hφ W T hWT hT hnb V hWV hstar hV
  dsimp only
  rw [← e.tsum_eq]
  apply tsum_congr
  intro h
  rw [e.symm_apply_apply, planarHistory_periodicWindowEquiv_excess]

end
end TiltedIsing.Impl.Sos
end

/-!
## Construction and comparison lemmas

These are construction helpers for Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; §3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`], not registrations of the aggregate source nodes.

* History quantifiers: the explicit `h`, `d`, `C`, `P`, `β` binders are
 universal; finite-window sums count each complete unordered history once.
* Reference hypotheses: `φ`, `hφ` provide an actual admissible periodic
 reference when present. `τ`, `ρ` in reference-transport helpers are
 arbitrary planar spin fields with exactly their listed directional orders
 and sorting ends. No periodicity is assumed of those fields.
* Window hypotheses: `W`, `T`, `V` and their inclusion, neighbor and
 injectivity conditions are explicit helper premises. They do not replace
 the source uniform-threshold proof.
* Common-pattern hypotheses: `hPτ`, `hPρ` mean containment in the same
 physical oriented-face pattern. Local agreement is derived by normal
 dots in `planarHistory_referenceEq_of_commonFootprint`.
* Explicit local-agreement hypotheses belong only to transport ingredients;
 the actual pattern-candidate equivalence derives them from footprint
 containment. They are not added hypotheses of a source result.
* Conclusions: each displayed equality preserves precisely the named full
 physical field, support, carrier, slice, graph, energy, or source test.
 `Equiv` and graph-isomorphism conclusions supply both inverse operations.
* Coefficient conclusions: the window identities identify literal full,
 thin and fat history sums using the same exhaustive window. Their
 existence quantifier is before every history summand. The periodic
 weight reindexing still evaluates restrictions on the inverse intrinsic
 history; it does not identify them with actual periodic enlargement tests.

### `planarHistory_periodicWindowEquiv`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_periodicWindowEquiv:
 SosConfinedPlanarHistory (planarHistory_reference φ hφ) W ≃
 SosEmbeddedHistory φ hφ (W: Set Cube)
```

### `planarHistory_periodicWindowEquiv_stageEnergy`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_periodicWindowEquiv_stageEnergy
 (h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) W):
 let k
```

### `planarHistory_periodicWindowEquiv_excess`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_periodicWindowEquiv_excess
 (h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) W):
 h.1.excess =
 (planarHistory_periodicWindowEquiv φ hφ W T hWT hT hnb V hWV hstar hV h).1.excess
```

### `planarHistory_periodicWindowWeightSum`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_periodicWindowWeightSum (β : ℝ)
 (A: SosConfinedPlanarHistory (planarHistory_reference φ hφ) W → Prop)
 [DecidablePred A]:
 let e
```

-/
