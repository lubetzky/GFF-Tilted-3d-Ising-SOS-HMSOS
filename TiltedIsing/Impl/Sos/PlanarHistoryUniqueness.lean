-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceInvariants

/-! # Canonical intrinsic planar defect decompositions

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Nonempty connected actual supports and family
separation make both unordered families determined by the two spin fields.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A connected actual support cannot cross between separated members
of a covering family. -/
theorem planarHistory_connected_support_subset {i : Fin 3} {τ : Cube → Bool}
    (G : Finset (SosFinitePlanarDefect i τ)) (hG : SosFinitePlanarSeparated G)
    (d e : SosFinitePlanarDefect i τ) (he : e ∈ G)
    (hcover : ∀ q ∈ axisDefectSupport i d.1.1 τ,
      ∃ f ∈ G, q ∈ axisDefectSupport i f.1.1 τ)
    {q : Square} (hqd : q ∈ axisDefectSupport i d.1.1 τ)
    (hqe : q ∈ axisDefectSupport i e.1.1 τ) :
    axisDefectSupport i d.1.1 τ ⊆ axisDefectSupport i e.1.1 τ := by
  intro r hr
  have hp := d.2.2.2.2 hqd hr
  induction hp with
  | refl => exact hqe
  | @tail a b hp hab ih =>
    obtain ⟨f, hf, hbf⟩ := hcover b hab.2.1
    by_cases hfe : e = f
    · exact hfe.symm ▸ hbf
    · exact False.elim (hG e he f hf hfe a (ih hab.1) b hbf (Or.inr hab.2.2))

/-- The full patch equation determines the complete unordered finite
family, with no enumeration or decomposition multiplicity. -/
theorem planarHistory_family_eq_of_patch {i : Fin 3} {τ σ : Cube → Bool}
    (F G : Finset (SosFinitePlanarDefect i τ))
    (hF : SosFinitePlanarSeparated F) (hG : SosFinitePlanarSeparated G)
    (hpF : SosFinitePlanarRealizes F σ) (hpG : SosFinitePlanarRealizes G σ) : F = G := by
  have hsub (F G : Finset (SosFinitePlanarDefect i τ))
      (hF : SosFinitePlanarSeparated F) (hG : SosFinitePlanarSeparated G)
      (hpF : SosFinitePlanarRealizes F σ) (hpG : SosFinitePlanarRealizes G σ) : F ⊆ G := by
    intro d hd
    obtain ⟨q, hqd⟩ := d.2.2.2.1
    have hu (v : Square) : (∃ d ∈ F, v ∈ axisDefectSupport i d.1.1 τ) ↔
        ∃ e ∈ G, v ∈ axisDefectSupport i e.1.1 τ :=
      (planarHistory_patch_support_iff i τ σ F hpF v).symm.trans
        (planarHistory_patch_support_iff i τ σ G hpG v)
    obtain ⟨e, he, hqe⟩ := (hu q).mp ⟨d, hd, hqd⟩
    have hde := planarHistory_connected_support_subset G hG d e he
      (fun r hr => (hu r).mp ⟨d, hd, hr⟩) hqd hqe
    have hed := planarHistory_connected_support_subset F hF e d hd
      (fun r hr => (hu r).mpr ⟨e, he, hr⟩) hqe hqd
    have hs := Set.Subset.antisymm hde hed
    have heq : d = e := by
      apply Subtype.ext
      apply Subtype.ext
      funext c
      by_cases hm : axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ
      · exact (hpF.1 d hd c hm).symm.trans (hpG.1 e he c (hs ▸ hm))
      · exact (planarHistory_eq_off_support i d.1.1 τ c hm).trans
          (planarHistory_eq_off_support i e.1.1 τ c (hs ▸ hm)).symm
    exact heq.symm ▸ he
  exact Finset.Subset.antisymm (hsub F G hF hG hpF hpG) (hsub G F hG hF hpG hpF)

/-- The intermediate and final physical configurations determine the
whole intrinsic history, including the dependent inner family. -/
theorem planarHistory_eq_of_states {φ : PlanarFootprintReference}
    (h k : SosFinitePlanarHistory φ)
    (hH : h.intermediate.1 = k.intermediate.1)
    (hF : h.finalState.1 = k.finalState.1) : h = k := by
  rcases h with ⟨H, F, hs, O, ho, po, I, hi, pi⟩
  rcases k with ⟨H', F', hs', O', ho', po', I', hi', pi'⟩
  have heH : H = H' := Subtype.ext hH
  have heF : F = F' := Subtype.ext hF
  cases heH
  cases heF
  have hO := planarHistory_family_eq_of_patch O O' ho ho' po po'
  cases hO
  have hI := planarHistory_family_eq_of_patch I I' hi hi' pi pi'
  cases hI
  rfl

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

### `planarHistory_connected_support_subset`

```lean
theorem planarHistory_connected_support_subset {i: Fin 3} {τ : Cube → Bool}
 (G: Finset (SosFinitePlanarDefect i τ)) (hG: SosFinitePlanarSeparated G)
 (d e: SosFinitePlanarDefect i τ) (he: e ∈ G)
 (hcover: ∀ q ∈ axisDefectSupport i d.1.1 τ,
 ∃ f ∈ G, q ∈ axisDefectSupport i f.1.1 τ)
 {q: Square} (hqd: q ∈ axisDefectSupport i d.1.1 τ)
 (hqe: q ∈ axisDefectSupport i e.1.1 τ):
 axisDefectSupport i d.1.1 τ ⊆ axisDefectSupport i e.1.1 τ
```

### `planarHistory_family_eq_of_patch`

```lean
theorem planarHistory_family_eq_of_patch {i: Fin 3} {τ σ : Cube → Bool}
 (F G: Finset (SosFinitePlanarDefect i τ))
 (hF: SosFinitePlanarSeparated F) (hG: SosFinitePlanarSeparated G)
 (hpF: SosFinitePlanarRealizes F σ) (hpG: SosFinitePlanarRealizes G σ): F = G
```

### `planarHistory_eq_of_states`

```lean
theorem planarHistory_eq_of_states {φ : PlanarFootprintReference}
 (h k: SosFinitePlanarHistory φ)
 (hH: h.intermediate.1 = k.intermediate.1)
 (hF: h.finalState.1 = k.finalState.1): h = k
```

-/
