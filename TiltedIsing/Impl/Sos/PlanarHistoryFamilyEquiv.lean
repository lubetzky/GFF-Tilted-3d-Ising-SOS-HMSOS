-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceHistory

/-! # Actual members of rebased finite families

Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]. Whole-fiber copying is injective on actual
candidate configurations and introduces no new family multiplicity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Where the references agree, whole-fiber rebasing leaves the actual
candidate value unchanged, whether or not the fiber is supported. -/
theorem planarHistory_rebaseSpin_eq_of_reference_eq (i : Fin 3) (σ τ ρ : Cube → Bool)
    (c : Cube) (hc : τ c = ρ c) : planarHistory_rebaseSpin i σ τ ρ c = σ c := by
  by_cases hs : axisPlanePoint i c ∈ axisDefectSupport i σ τ
  · exact if_pos hs
  · exact (if_neg hs).trans (hc.symm.trans (planarHistory_eq_off_support i σ τ c hs).symm)

section Family
variable (i : Fin 3) (τ ρ : Cube → Bool)
    (F : Finset (SosFinitePlanarDefect i τ))
    (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
    (hloc : ∀ d ∈ F, ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c)

/-- The actual member map on an unordered family is injective. -/
theorem planarHistory_rebaseFamily_member_injective :
    Function.Injective (fun d : ↥F =>
      planarHistory_rebaseDefect_of_localAgreement i τ ρ d.1 hρ hvρ (hloc d.1 d.2)) := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have hcfg := congrArg (fun d => d.1.1) he
  have ha : ∀ c, axisPlanePoint i c ∈ axisDefectSupport i a.1.1.1 τ → τ c = ρ c :=
    fun c hc => hloc a.1 a.2 c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  have hb : ∀ c, axisPlanePoint i c ∈ axisDefectSupport i b.1.1.1 τ → τ c = ρ c :=
    fun c hc => hloc b.1 b.2 c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  calc
    a.1.1.1 = planarHistory_rebaseSpin i (planarHistory_rebaseSpin i a.1.1.1 τ ρ) ρ τ :=
      (planarHistory_rebaseSpin_roundtrip i a.1.1.1 τ ρ ha).symm
    _ = planarHistory_rebaseSpin i (planarHistory_rebaseSpin i b.1.1.1 τ ρ) ρ τ :=
      congrArg (fun σ => planarHistory_rebaseSpin i σ ρ τ) hcfg
    _ = b.1.1.1 := planarHistory_rebaseSpin_roundtrip i b.1.1.1 τ ρ hb

/-- Actual family members are in bijection, retaining their full finite
spin fields and their actual supports. -/
def planarHistory_rebaseFamilyEquiv :
    ↥F ≃ ↥(planarHistory_rebaseFamily_of_localAgreement i τ ρ F hρ hvρ hloc) :=
  Equiv.ofBijective
    (fun d => ⟨planarHistory_rebaseDefect_of_localAgreement i τ ρ d.1 hρ hvρ (hloc d.1 d.2),
      Finset.mem_image.mpr ⟨d, Finset.mem_attach _ _, rfl⟩⟩)
    ⟨fun a b he => planarHistory_rebaseFamily_member_injective i τ ρ F hρ hvρ hloc
      (congrArg Subtype.val he), by
      rintro ⟨d, hd⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨a, rfl⟩⟩

/-- The family-member equivalence preserves its full transverse support. -/
theorem planarHistory_rebaseFamilyEquiv_support (d : ↥F) :
    axisDefectSupport i (planarHistory_rebaseFamilyEquiv i τ ρ F hρ hvρ hloc d).1.1.1 ρ =
      axisDefectSupport i d.1.1.1 τ :=
  planarHistory_rebaseDefect_support i τ ρ d.1 hρ hvρ (hloc d.1 d.2)

/-- The member's actual isolated physical excess is preserved. -/
theorem planarHistory_rebaseFamilyEquiv_excess (d : ↥F) :
    (∑' b : Bond, sosLocalityBondWeight
      (planarHistory_rebaseFamilyEquiv i τ ρ F hρ hvρ hloc d).1.1.1 ρ b : ℤ) =
    ∑' b : Bond, sosLocalityBondWeight d.1.1.1 τ b :=
  planarHistory_rebaseDefect_excess i τ ρ d.1 hρ hvρ (hloc d.1 d.2)

end Family

end
end TiltedIsing.Impl.Sos
end

/-!
## Transport construction

The statements below are verbatim in the module's namespace and section
variables. They are construction and transport helpers; no aggregate
`lem:sos-small-locality` or canonical marked-input node is registered here.

* Reference hypotheses: `φ`, `ψ` are actual ended monotone planar
 references; `τ`, `ρ` in generic ingredients carry exactly the listed
 directional orders and sorting ends. No fixed-period assumption is made.
* Pattern hypotheses: `hP` bounds every actual assigned physical footprint;
 `hPφ`, `hPψ` place the same physical pattern in the two references.
 `hQφ`, `hQψ` place the finite lozenge pattern in both actual tilings.
* Source radius regime: `hR` is the construction regime `2 ≤ historyRadius β`.
 It is used to derive exhaustive footprint containment for every summand.
* Local-agreement clauses: ingredients named `of_localAgreement` expose
 their local input; the pattern and whole-history transports derive that
 input from common normal dots and the carried-footprint formula.
* Quantifiers: every explicit history/member/component binder is universal.
 `∃ N₀, ∀ N ≥ N₀` gives arbitrarily large admissible auxiliary sectors,
 with the threshold before the realized reference and every history.
* Actual data conclusions: the field, support, carrier, graph, slice and
 energy equalities preserve their whole physical carriers, both direction
 labels and every creating owner. The intermediate remains the inner
 stage reference. Exact inverse laws preserve both unordered families.
* Enlargement conclusions: closure containment in a common finite pattern
 is used only in the conditional tube ingredient. For included histories,
 exact enlarged union supplies that containment, so `rebase_summandIncluded`
 has no separate closure-preservation premise. High-excess mass and thin/fat
 labels agree separately.
* Coefficient conclusions: the full/thin/fat sums are the literal sums over
 intrinsic histories. `hlift` is equality of the physical oriented lifts;
 the `of_commonLift` theorem does not itself establish diagonal lift-shift
 covariance. Endpoint-preserving realizations derive `hlift` by face
 projection injectivity. These compare planar sums at periodic references,
 not the actual periodic coefficient tests.
* Translation ingredients: `v` acts on actual cube fields, transverse supports,
 retained orders, sorting constraints and physical bond energy. No window
 or realization is introduced as a counting label.

### `planarHistory_rebaseSpin_eq_of_reference_eq`

```lean
theorem planarHistory_rebaseSpin_eq_of_reference_eq (i: Fin 3) (σ τ ρ : Cube → Bool)
 (c: Cube) (hc: τ c = ρ c): planarHistory_rebaseSpin i σ τ ρ c = σ c
```

### `planarHistory_rebaseFamily_member_injective`

```lean
theorem planarHistory_rebaseFamily_member_injective:
 Function.Injective (fun d: ↥F =>
 planarHistory_rebaseDefect_of_localAgreement i τ ρ d.1 hρ hvρ (hloc d.1 d.2))
```

### `planarHistory_rebaseFamilyEquiv`

```lean
def planarHistory_rebaseFamilyEquiv:
 ↥F ≃ ↥(planarHistory_rebaseFamily_of_localAgreement i τ ρ F hρ hvρ hloc)
```

### `planarHistory_rebaseFamilyEquiv_support`

```lean
theorem planarHistory_rebaseFamilyEquiv_support (d: ↥F):
 axisDefectSupport i (planarHistory_rebaseFamilyEquiv i τ ρ F hρ hvρ hloc d).1.1.1 ρ =
 axisDefectSupport i d.1.1.1 τ
```

### `planarHistory_rebaseFamilyEquiv_excess`

```lean
theorem planarHistory_rebaseFamilyEquiv_excess (d: ↥F):
 (∑' b: Bond, sosLocalityBondWeight
 (planarHistory_rebaseFamilyEquiv i τ ρ F hρ hvρ hloc d).1.1.1 ρ b: ℤ) =
 ∑' b: Bond, sosLocalityBondWeight d.1.1.1 τ b
```

-/
