-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferencePatches

/-! # Repatching whole finite planar families

Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]. Both the actual supported fibers and the full
exterior patch equation are preserved under changing the reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The patch identity identifies its actual support with the union of
all its members' actual supports. There is no independent support choice. -/
theorem planarHistory_patch_support_iff (i : Fin 3) (τ σ : Cube → Bool)
    (F : Finset (SosFinitePlanarDefect i τ)) (hp : SosFinitePlanarRealizes F σ)
    (v : Square) :
    v ∈ axisDefectSupport i σ τ ↔ ∃ d ∈ F, v ∈ axisDefectSupport i d.1.1 τ := by
  constructor
  · intro hv
    rw [axisDefectSupport_eq_changedCube_image] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    by_contra hn
    push_neg at hn
    exact hc (hp.2 c hn)
  · rintro ⟨d, hd, hv⟩
    rw [axisDefectSupport_eq_changedCube_image] at hv ⊢
    obtain ⟨c, hc, rfl⟩ := hv
    refine ⟨c, ?_, rfl⟩
    have hs : axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ := by
      rw [axisDefectSupport_eq_changedCube_image]
      exact ⟨c, hc, rfl⟩
    change σ c ≠ τ c
    rwa [hp.1 d hd c hs]

section Family
variable (i : Fin 3) (τ ρ : Cube → Bool)
    (F : Finset (SosFinitePlanarDefect i τ))
    (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
    (hloc : ∀ d ∈ F, ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c)

/-- Rebuild an unordered finite family by whole-fiber copying each member. -/
def planarHistory_rebaseFamily_of_localAgreement : Finset (SosFinitePlanarDefect i ρ) :=
  F.attach.image (fun d => planarHistory_rebaseDefect_of_localAgreement i τ ρ d.1 hρ hvρ
    (hloc d.1 d.2))

/-- Separation is preserved because the actual supports are unchanged and
whole-fiber copying is injective on the original candidate members. -/
theorem planarHistory_rebaseFamily_separated (hF : SosFinitePlanarSeparated F) :
    SosFinitePlanarSeparated (planarHistory_rebaseFamily_of_localAgreement i τ ρ F hρ hvρ hloc) := by
  intro d hd e he hne x hx y hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
  rw [planarHistory_rebaseDefect_support] at hx hy
  apply hF a.1 a.2 b.1 b.2 _ x hx y hy
  intro hab
  apply hne
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun d => planarHistory_rebaseSpin i d.1.1 τ ρ) hab

include hloc in
/-- Local reference agreement on every member's neighborhood gives the
agreement on the neighborhood of the resulting patch automatically. -/
theorem planarHistory_rebaseFamily_patch_referenceEq (σ : Cube → Bool)
    (hp : SosFinitePlanarRealizes F σ) :
    ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i σ τ) → τ c = ρ c := by
  intro c hc
  obtain ⟨v, hv, hdist⟩ := mem_nbhd2_exists hc
  obtain ⟨d, hd, hvd⟩ := (planarHistory_patch_support_iff i τ σ F hp v).mp hv
  exact hloc d hd c (mem_nbhd2_of_sqStarDist_le hvd hdist)

/-- The whole rebased family satisfies the exact patch equation for the
rebased intermediate or final configuration, including its exterior. -/
theorem planarHistory_rebaseFamily_realizes (σ : Cube → Bool)
    (hp : SosFinitePlanarRealizes F σ) :
    SosFinitePlanarRealizes (planarHistory_rebaseFamily_of_localAgreement i τ ρ F hρ hvρ hloc)
      (planarHistory_rebaseSpin i σ τ ρ) := by
  constructor
  · intro d hd c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd
    rw [planarHistory_rebaseDefect_support] at hc
    have hσ : axisPlanePoint i c ∈ axisDefectSupport i σ τ :=
      (planarHistory_patch_support_iff i τ σ F hp _).mpr ⟨a.1, a.2, hc⟩
    change (if axisPlanePoint i c ∈ axisDefectSupport i σ τ then σ c else ρ c) =
      (if axisPlanePoint i c ∈ axisDefectSupport i a.1.1.1 τ then a.1.1.1 c else ρ c)
    rw [if_pos hσ, if_pos hc]
    exact hp.1 a.1 a.2 c hc
  · intro c hc
    have hnone : ∀ d ∈ F, axisPlanePoint i c ∉ axisDefectSupport i d.1.1 τ := by
      intro d hd hs
      let e := planarHistory_rebaseDefect_of_localAgreement i τ ρ d hρ hvρ (hloc d hd)
      have he : e ∈ planarHistory_rebaseFamily_of_localAgreement i τ ρ F hρ hvρ hloc :=
        Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩
      apply hc e he
      rwa [planarHistory_rebaseDefect_support]
    have hs : axisPlanePoint i c ∉ axisDefectSupport i σ τ := by
      intro hs
      obtain ⟨d, hd, hs⟩ := (planarHistory_patch_support_iff i τ σ F hp _).mp hs
      exact hnone d hd hs
    exact if_neg hs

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

### `planarHistory_patch_support_iff`

```lean
theorem planarHistory_patch_support_iff (i: Fin 3) (τ σ : Cube → Bool)
 (F: Finset (SosFinitePlanarDefect i τ)) (hp: SosFinitePlanarRealizes F σ)
 (v: Square):
 v ∈ axisDefectSupport i σ τ ↔ ∃ d ∈ F, v ∈ axisDefectSupport i d.1.1 τ
```

### `planarHistory_rebaseFamily_of_localAgreement`

```lean
def planarHistory_rebaseFamily_of_localAgreement: Finset (SosFinitePlanarDefect i ρ)
```

### `planarHistory_rebaseFamily_separated`

```lean
theorem planarHistory_rebaseFamily_separated (hF: SosFinitePlanarSeparated F):
 SosFinitePlanarSeparated (planarHistory_rebaseFamily_of_localAgreement i τ ρ F hρ hvρ hloc)
```

### `planarHistory_rebaseFamily_patch_referenceEq`

```lean
theorem planarHistory_rebaseFamily_patch_referenceEq (σ : Cube → Bool)
 (hp: SosFinitePlanarRealizes F σ):
 ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i σ τ) → τ c = ρ c
```

### `planarHistory_rebaseFamily_realizes`

```lean
theorem planarHistory_rebaseFamily_realizes (σ : Cube → Bool)
 (hp: SosFinitePlanarRealizes F σ):
 SosFinitePlanarRealizes (planarHistory_rebaseFamily_of_localAgreement i τ ρ F hρ hvρ hloc)
 (planarHistory_rebaseSpin i σ τ ρ)
```

-/
