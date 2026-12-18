-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.PatternCount
public import TiltedIsing.Impl.Probability.ConnectingUnion
public import TiltedIsing.Impl.Combinatorics.ConnectedSets
public import TiltedIsing.Impl.Lozenge.TorusGraph
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Tactic

/-!
# Rooted connected-pattern count in the SOS conditional-locality estimate

The count needed in the proof of Proposition 6.18 [`prop:sos-conditional-locality`], must hold both on the planar
honeycomb and on the full honeycomb quotient, so winding connected unions are included. The
planar count is from §3.2.3 [`sec:sos-positive-expansion`]; the quotient count is supplied by the torus pattern module.
The returned constant is the `C₀` used in `lem:connecting-union-budget`; its separate parameter
condition is `1 ≤ a * δ - b - Real.log C₀`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Lozenge

private theorem sosNcardRangeLeThree {α : Type} (f : Fin 3 → α) :
    (Set.range f).ncard ≤ 3 := by
  calc
    (Set.range f).ncard = (f '' (Set.univ : Set (Fin 3))).ncard := by
      congr 1
      ext x
      simp
    _ ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_image_le
    _ = 3 := by simp

private theorem sosHoneycombDegreeLeThree (v : HexVertex) : honeycomb.degree v ≤ 3 := by
  rcases v with ⟨p, color⟩
  cases color
  · change honeycomb.degree (whiteVertex p) ≤ 3
    rw [← SimpleGraph.ncard_neighborSet, honeycomb_neighborSet_white]
    exact sosNcardRangeLeThree _
  · change honeycomb.degree (blackVertex p) ≤ 3
    rw [← SimpleGraph.ncard_neighborSet, honeycomb_neighborSet_black]
    exact sosNcardRangeLeThree _

/-- Rooted connected triangle sets on a honeycomb quotient. This is the carrier counted by the
`hcount` argument of the connecting-union budget, including wrapping sets. -/
def QuotientIsConnectingPattern {L : AddSubgroup HexCoord}
    (U : Finset (QuotientHexVertex L)) : Prop :=
  U.Nonempty ∧
    ((TiltedIsing.Impl.Lozenge.quotientHoneycomb L).induce
      (U : Set (QuotientHexVertex L))).Connected

/-- Rooted connected triangle sets with a fixed size on a honeycomb quotient. -/
abbrev QuotientRootedConnectingPattern (L : AddSubgroup HexCoord)
    (x : QuotientHexVertex L) (m : ℕ) :=
  {U : Finset (QuotientHexVertex L) //
    x ∈ U ∧ QuotientIsConnectingPattern U ∧ U.card = m}

theorem rootedConnectingPatternFinite (root : HexVertex) (m : ℕ) :
    Finite (TiltedIsing.Impl.RootedConnectingPattern root m) := by
  classical
  let animals := TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots
    honeycomb {root} m
  have hanimals : animals.Finite :=
    TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots_finite
      honeycomb {root} m
  let f : TiltedIsing.Impl.RootedConnectingPattern root m → {U // U ∈ animals} := fun U =>
    ⟨U.1, ⟨U.2.2.2, U.2.2.1.2, root, by simp, U.2.1⟩⟩
  have hf : Function.Injective f := by
    intro U V h
    apply Subtype.ext
    exact congrArg (fun z : {S : Finset HexVertex // S ∈ animals} => z.1) h
  letI : Fintype {U // U ∈ animals} := hanimals.fintype
  exact Finite.of_injective f hf

noncomputable instance rootedConnectingPatternFintype (root : HexVertex) (m : ℕ) :
    Fintype (TiltedIsing.Impl.RootedConnectingPattern root m) := by
  letI : Finite (TiltedIsing.Impl.RootedConnectingPattern root m) :=
    rootedConnectingPatternFinite root m
  exact Fintype.ofFinite _

theorem quotientRootedConnectingPatternFinite {L : AddSubgroup HexCoord}
    (root : QuotientHexVertex L) (m : ℕ) :
    Finite (QuotientRootedConnectingPattern L root m) := by
  classical
  let G := TiltedIsing.Impl.Lozenge.quotientHoneycomb L
  let animals := TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots G {root} m
  have hanimals : animals.Finite :=
    TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots_finite G {root} m
  let f : QuotientRootedConnectingPattern L root m → {U // U ∈ animals} := fun U =>
    ⟨U.1, ⟨U.2.2.2, U.2.2.1.2, root, by simp, U.2.1⟩⟩
  have hf : Function.Injective f := by
    intro U V h
    apply Subtype.ext
    exact congrArg (fun z : {S : Finset (QuotientHexVertex L) // S ∈ animals} => z.1) h
  letI : Fintype {U // U ∈ animals} := hanimals.fintype
  exact Finite.of_injective f hf

noncomputable instance quotientRootedConnectingPatternFintype {L : AddSubgroup HexCoord}
    (root : QuotientHexVertex L) (m : ℕ) :
    Fintype (QuotientRootedConnectingPattern L root m) := by
  letI : Finite (QuotientRootedConnectingPattern L root m) :=
    quotientRootedConnectingPatternFinite root m
  exact Fintype.ofFinite _

/-- The rooted connected-triangle count consumed by `connectingUnionBudget`, on the plane and
every quotient. The same absolute constant works in both carriers. -/
theorem sosConditionalLocality_connectedTriangleCount :
    (∀ (root : HexVertex) (m : ℕ),
      (Fintype.card (TiltedIsing.Impl.RootedConnectingPattern root m) : ℝ) ≤ 729 ^ m) ∧
    (∀ (L : AddSubgroup HexCoord) (root : QuotientHexVertex L) (m : ℕ),
      (Fintype.card (QuotientRootedConnectingPattern L root m) : ℝ) ≤ 729 ^ m) := by
  constructor
  · intro root m
    classical
    let animals := TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots
      honeycomb {root} m
    have hanimals : animals.Finite :=
      TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots_finite
        honeycomb {root} m
    let f : TiltedIsing.Impl.RootedConnectingPattern root m → {U // U ∈ animals} := fun U =>
      ⟨U.1, ⟨U.2.2.2, U.2.2.1.2, root, by simp, U.2.1⟩⟩
    have hf : Function.Injective f := by
      intro U V h
      apply Subtype.ext
      exact congrArg (fun z : {S : Finset HexVertex // S ∈ animals} => z.1) h
    letI : Fintype {U // U ∈ animals} := hanimals.fintype
    have hsubcard : Fintype.card (TiltedIsing.Impl.RootedConnectingPattern root m) ≤
        Fintype.card {U // U ∈ animals} := Fintype.card_le_of_injective f hf
    have hcard : Fintype.card {U // U ∈ animals} = animals.ncard := by
      simpa using (Set.fintypeCard_eq_ncard animals)
    have hcount := TiltedIsing.Impl.Combinatorics.connectedSetCountOnRoots
      honeycomb 3 sosHoneycombDegreeLeThree {root} m
    have hpow : 3 ^ (2 * (m - 1)) ≤ 729 ^ m := by
      calc
        3 ^ (2 * (m - 1)) ≤ 3 ^ (2 * m) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 9 ^ m := by rw [show 9 = 3 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 729 ^ m := Nat.pow_le_pow_left (by norm_num) m
    have hbound : animals.ncard ≤ 729 ^ m := by
      have hcount' : animals.ncard ≤ 3 ^ (2 * (m - 1)) := by
        simpa [animals] using hcount
      exact hcount'.trans hpow
    have hnat : Fintype.card (TiltedIsing.Impl.RootedConnectingPattern root m) ≤ 729 ^ m := by
      calc
        _ ≤ Fintype.card {U // U ∈ animals} := hsubcard
        _ = animals.ncard := hcard
        _ ≤ 729 ^ m := hbound
    exact_mod_cast hnat
  · intro L root m
    classical
    let G := TiltedIsing.Impl.Lozenge.quotientHoneycomb L
    let animals := TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots G {root} m
    have hanimals : animals.Finite :=
      TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots_finite G {root} m
    let f : QuotientRootedConnectingPattern L root m → {U // U ∈ animals} := fun U =>
      ⟨U.1, ⟨U.2.2.2, U.2.2.1.2, root, by simp, U.2.1⟩⟩
    have hf : Function.Injective f := by
      intro U V h
      apply Subtype.ext
      exact congrArg (fun z : {S : Finset (QuotientHexVertex L) // S ∈ animals} => z.1) h
    letI : Fintype {U // U ∈ animals} := hanimals.fintype
    have hsubcard : Fintype.card (QuotientRootedConnectingPattern L root m) ≤
        Fintype.card {U // U ∈ animals} := Fintype.card_le_of_injective f hf
    have hcard : Fintype.card {U // U ∈ animals} = animals.ncard := by
      simpa using (Set.fintypeCard_eq_ncard animals)
    have hcount := TiltedIsing.Impl.Combinatorics.connectedSetCountOnRoots
      G 3 (TiltedIsing.Impl.Lozenge.quotientHoneycomb_degree_le L) {root} m
    have hpow : 3 ^ (2 * (m - 1)) ≤ 729 ^ m := by
      calc
        3 ^ (2 * (m - 1)) ≤ 3 ^ (2 * m) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 9 ^ m := by rw [show 9 = 3 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 729 ^ m := Nat.pow_le_pow_left (by norm_num) m
    have hbound : animals.ncard ≤ 729 ^ m := by
      have hcount' : animals.ncard ≤ 3 ^ (2 * (m - 1)) := by
        simpa [animals, G] using hcount
      exact hcount'.trans hpow
    have hnat : Fintype.card (QuotientRootedConnectingPattern L root m) ≤ 729 ^ m := by
      calc
        _ ≤ Fintype.card {U // U ∈ animals} := hsubcard
        _ = animals.ncard := hcard
        _ ≤ 729 ^ m := hbound
    exact_mod_cast hnat

/- Statement — rooted connected-triangle count (budget helper)

Lean statement verbatim:
```lean
theorem sosConditionalLocality_connectedTriangleCount :
    (∀ (root : HexVertex) (m : ℕ),
      (Fintype.card (TiltedIsing.Impl.RootedConnectingPattern root m) : ℝ) ≤ 729 ^ m) ∧
    (∀ (L : AddSubgroup HexCoord) (root : QuotientHexVertex L) (m : ℕ),
      (Fintype.card (QuotientRootedConnectingPattern L root m) : ℝ) ≤ 729 ^ m)
```

* The planar root and size are the first clause's binders.
* The quotient subgroup, root, and size are the second clause's binders.
* Both cardinal bounds use the same constant 729, as shown in each conclusion.
* The two clauses together provide the rooted connected-triangle count required by the planar and
  finite-quotient connecting-union budgets; the graph degree bound is three on both carriers.
* Source role: supporting count for `lem:connecting-union-budget` at
  Lemma 6.11 [`lem:connecting-union-budget`].
-/

/-- Quotient rooted connected lozenge patterns have an exponential count uniform in the quotient
and its root (the proof of Proposition 6.18 [`prop:sos-conditional-locality`]). -/
theorem sosConditionalLocality_connectedPatternCount_quotient :
    ∃ C₀ : ℕ, 0 < C₀ ∧
      (∀ (L : AddSubgroup HexCoord) (s : ℕ)
        (root : QuotientHexVertex L),
        (TiltedIsing.Impl.Lozenge.TorusPatterns.rootedLozengePatterns root s).ncard ≤ C₀ ^ s) := by
  obtain ⟨C₀, hC₀, hcount⟩ :=
    TiltedIsing.Impl.Lozenge.TorusPatterns.rootedPatternCount_torus
  exact ⟨C₀, hC₀, hcount⟩

/-- Joint planar and quotient rooted connected-pattern count used for the two-copy union budget.
The same `C₀` works for every size, planar root, quotient, and quotient root. To apply
`connectingUnionBudget`, take its remaining exponential-tail hypothesis to be
`1 ≤ a * δ - b - Real.log C₀` (the proof of Proposition 6.18 [`prop:sos-conditional-locality`]). -/
theorem sosConditionalLocality_connectedPatternCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧
      (∀ (s : ℕ) (root : HexVertex),
        (rootedLozengePatterns root s).ncard ≤ C₀ ^ s) ∧
      (∀ (L : AddSubgroup HexCoord) (s : ℕ)
        (root : QuotientHexVertex L),
        (TiltedIsing.Impl.Lozenge.TorusPatterns.rootedLozengePatterns root s).ncard ≤ C₀ ^ s) := by
  exact connectedPatternCount

/-!
## `sosConditionalLocality_connectedPatternCount`

```lean
theorem sosConditionalLocality_connectedPatternCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧
      (∀ (s : ℕ) (root : HexVertex),
        (rootedLozengePatterns root s).ncard ≤ C₀ ^ s) ∧
      (∀ (L : AddSubgroup HexCoord) (s : ℕ)
        (root : QuotientHexVertex L),
        (TiltedIsing.Impl.Lozenge.TorusPatterns.rootedLozengePatterns root s).ncard ≤ C₀ ^ s)
```

* The source's connected union `U` through root `x` and of size `m` is quantified by every `root` and `s` in the planar and quotient clauses.
* A single positive `C₀` works in both clauses: the existential binder and `0 < C₀`.
* The planar rooted connected-pattern count is the first count clause.
* The full quotient rooted connected-pattern count, including winding unions, is the second count clause.
* The separate `λ ≥ 1` condition in the application proof is handled by `sosConditionalLocality_lambda_ge_one_of_errorRates`; it is a scalar application result, not a hypothesis of the pattern-count statement. See the proof of Proposition 6.18 [`prop:sos-conditional-locality`].
* For the count: the proof of Proposition 6.18 [`prop:sos-conditional-locality`]; the planar and quotient carriers are the established lozenge-pattern carriers.
-/

/-- The exponential tail parameter in the conditional-locality application is eventually at
least one when the source's vanishing collection errors are supplied. Here `Aβ = c β^(2/5)`,
`δ = β^(-1/10)`, and `bβ = 2 ζβ + 4 aβ`, so `aδ - b - log C₀` is the expression in the
conclusion (the proof of Proposition 6.18 [`prop:sos-conditional-locality`]). This is a rate helper for the application;
the rooted-pattern count itself remains independent of these numerical parameters. -/
theorem sosConditionalLocality_lambda_ge_one_of_errorRates
    (C₀ : ℕ) (_hC₀ : 0 < C₀) {c : ℝ} (hc : 0 < c)
    {ζ a : ℝ → ℝ}
    (hζ : Tendsto ζ atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0)) :
    ∀ᶠ β : ℝ in atTop,
      1 ≤ ((c * β ^ (2 / 5 : ℝ)) / 2) * β ^ (-(1 / 10 : ℝ)) -
        (2 * ζ β + 4 * a β) - Real.log C₀ := by
  have herr : Tendsto (fun β : ℝ => 2 * ζ β + 4 * a β) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hζ.const_mul 2).add (ha.const_mul 4)
  have hmain : Tendsto (fun β : ℝ => (c / 2) * β ^ (3 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).const_mul_atTop
      (div_pos hc (by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    herr.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hmain.eventually (eventually_ge_atTop (Real.log C₀ + 2))] with β hβ herrβ hmainβ
  have hscale :
      ((c * β ^ (2 / 5 : ℝ)) / 2) * β ^ (-(1 / 10 : ℝ)) =
        (c / 2) * β ^ (3 / 10 : ℝ) := by
    calc
      ((c * β ^ (2 / 5 : ℝ)) / 2) * β ^ (-(1 / 10 : ℝ)) =
          (c / 2) * (β ^ (2 / 5 : ℝ) * β ^ (-(1 / 10 : ℝ))) := by ring
      _ = (c / 2) * β ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_add hβ]
        congr 2
        norm_num
  rw [hscale]
  nlinarith

end TiltedIsing.Impl.Interface

end
