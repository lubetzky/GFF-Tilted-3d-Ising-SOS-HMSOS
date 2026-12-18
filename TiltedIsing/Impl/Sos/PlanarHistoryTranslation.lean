-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryRealizationCoefficient
public import TiltedIsing.Impl.Sos.SmallLocalityFootprintTranslation

/-! # Physical translation of intrinsic finite planar fields

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Translations act on the full
spin fields and actual supports, without a chosen window or realization.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- All sorting ends are preserved by physical translations. -/
theorem planarHistory_shift_ends (v : Cube) (i : Fin 3) (σ : Cube → Bool)
    (hσ : HasFiberEnds i σ) : HasFiberEnds i (sosLocalitySpinShift v σ) := by
  intro c
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hσ (c + v)
  have hf (z : ℤ) : fiber i (sosLocalitySpinShift v σ) c z =
      fiber i σ (c + v) (z + cubeCoord v i) := by
    fin_cases i <;> rfl
  refine ⟨⟨L - cubeCoord v i, fun z hz => (hf z).trans (hL _ (by omega))⟩,
    ⟨R - cubeCoord v i, fun z hz => (hf z).trans (hR _ (by omega))⟩⟩

/-- Translate an ended monotone planar reference. -/
def planarHistory_referenceShift (v : Cube) (φ : PlanarFootprintReference) : PlanarFootprintReference where
  spin := sosLocalitySpinShift v φ.spin
  monotone := by
    intro c i hc
    have hh := φ.monotone (c + v) i hc
    change φ.spin (c - TiltedIsing.unitVec i + v) = true
    convert hh using 1 <;> congr 1 <;> abel
  ends := fun i => planarHistory_shift_ends v i φ.spin (φ.ends i)

/-- Translate a finite modification, keeping its actual spin field. -/
def planarHistory_stateShift (v : Cube) {τ : Cube → Bool} (σ : SosFinitePlanarState τ) :
    SosFinitePlanarState (sosLocalitySpinShift v τ) := by
  refine ⟨sosLocalitySpinShift v σ.1, ?_⟩
  apply (σ.2.image (fun c => c - v)).subset
  intro c hc
  exact ⟨c + v, hc, by simp⟩

/-- Square-star connectivity is invariant under transverse translation. -/
theorem planarHistory_connected_shift (p : Square) (D : Set Square) (hD : SqStarConnected D) :
    SqStarConnected ((fun x => x + p) ⁻¹' D) := by
  intro x y hx hy
  have hp := hD hx hy
  have hmap {a b : Square}
      (h : Relation.ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ SqStarAdj u v) a b) :
      Relation.ReflTransGen
        (fun u v => u + p ∈ D ∧ v + p ∈ D ∧ SqStarAdj u v) (a - p) (b - p) := by
    induction h with
    | refl => exact .refl
    | @tail b c h hbc ih =>
      apply ih.tail
      refine ⟨by simpa using hbc.1, by simpa using hbc.2.1, ?_⟩
      simpa [SqStarAdj, Prod.sub_def, Prod.ext_iff] using hbc.2.2
  simpa using hmap hp

/-- Translate an actual finite candidate with its complete sorting fibers
and the source retained vertical order. -/
def planarHistory_defectShift (v : Cube) (i : Fin 3) (τ : Cube → Bool)
    (hτ : HasFiberEnds i τ) (d : SosFinitePlanarDefect i τ) :
    SosFinitePlanarDefect i (sosLocalitySpinShift v τ) := by
  refine ⟨planarHistory_stateShift v d.1, ?_, ?_, ?_, ?_⟩
  · funext c
    change tetris i (sosLocalitySpinShift v d.1.1) c = sosLocalitySpinShift v τ c
    unfold sosLocalitySpinShift
    rw [tetris_translate i d.1.1 (planarHistory_state_ends d.1 i hτ), d.2.1]
  · exact sosLocalitySpinShift_antitone v 2 d.1.1 d.2.2.1
  · change (axisDefectSupport i (sosLocalitySpinShift v d.1.1) (sosLocalitySpinShift v τ)).Nonempty
    rw [sosLocalitySpinShift_axisDefectSupport]
    obtain ⟨x, hx⟩ := d.2.2.2.1
    exact ⟨x - axisPlanePoint i v, by simpa using hx⟩
  · change SqStarConnected (axisDefectSupport i (sosLocalitySpinShift v d.1.1) (sosLocalitySpinShift v τ))
    rw [sosLocalitySpinShift_axisDefectSupport]
    exact planarHistory_connected_shift _ _ d.2.2.2.2

/-- Physical translation of actual candidates is injective. -/
theorem planarHistory_defectShift_injective (v : Cube) (i : Fin 3) (τ : Cube → Bool)
    (hτ : HasFiberEnds i τ) : Function.Injective (planarHistory_defectShift v i τ hτ) := by
  intro d e he
  apply Subtype.ext
  apply Subtype.ext
  funext c
  have hc := congrFun (congrArg (fun d => d.1.1) he) (c - v)
  simpa only [planarHistory_defectShift, planarHistory_stateShift, sosLocalitySpinShift,
    sub_add_cancel] using hc

/-- Translation reindexes relative physical bond energy exactly. -/
theorem planarHistory_shift_energy (v : Cube) (σ τ : Cube → Bool) :
    (∑' b : Bond, sosLocalityBondWeight (sosLocalitySpinShift v σ) (sosLocalitySpinShift v τ) b : ℤ) =
      ∑' b : Bond, sosLocalityBondWeight σ τ b := by
  let e : Bond ≃ Bond := Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)
  have he (b : Bond) : sosLocalityBondWeight (sosLocalitySpinShift v σ)
      (sosLocalitySpinShift v τ) b = sosLocalityBondWeight σ τ (e b) := by
    change sosLocalityBondWeight (sosLocalitySpinShift v σ) (sosLocalitySpinShift v τ) b =
      sosLocalityBondWeight σ τ (b.1 + v, b.2)
    simp only [sosLocalityBondWeight, sosLocalitySpinShift, add_right_comm]

  simp_rw [he]
  exact e.tsum_eq _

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

### `planarHistory_shift_ends`

```lean
theorem planarHistory_shift_ends (v: Cube) (i: Fin 3) (σ : Cube → Bool)
 (hσ : HasFiberEnds i σ): HasFiberEnds i (sosLocalitySpinShift v σ)
```

### `planarHistory_referenceShift`

```lean
def planarHistory_referenceShift (v: Cube) (φ : PlanarFootprintReference): PlanarFootprintReference
```

### `planarHistory_stateShift`

```lean
def planarHistory_stateShift (v: Cube) {τ : Cube → Bool} (σ : SosFinitePlanarState τ):
 SosFinitePlanarState (sosLocalitySpinShift v τ)
```

### `planarHistory_connected_shift`

```lean
theorem planarHistory_connected_shift (p: Square) (D: Set Square) (hD: SqStarConnected D):
 SqStarConnected ((fun x => x + p) ⁻¹' D)
```

### `planarHistory_defectShift`

```lean
def planarHistory_defectShift (v: Cube) (i: Fin 3) (τ : Cube → Bool)
 (hτ : HasFiberEnds i τ) (d: SosFinitePlanarDefect i τ):
 SosFinitePlanarDefect i (sosLocalitySpinShift v τ)
```

### `planarHistory_defectShift_injective`

```lean
theorem planarHistory_defectShift_injective (v: Cube) (i: Fin 3) (τ : Cube → Bool)
 (hτ : HasFiberEnds i τ): Function.Injective (planarHistory_defectShift v i τ hτ)
```

### `planarHistory_shift_energy`

```lean
theorem planarHistory_shift_energy (v: Cube) (σ τ : Cube → Bool):
 (∑' b: Bond, sosLocalityBondWeight (sosLocalitySpinShift v σ) (sosLocalitySpinShift v τ) b: ℤ) =
 ∑' b: Bond, sosLocalityBondWeight σ τ b
```

-/
