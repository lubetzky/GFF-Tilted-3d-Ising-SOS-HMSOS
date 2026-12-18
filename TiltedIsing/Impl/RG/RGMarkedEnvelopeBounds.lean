-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible

/-!
# Condition (W): the envelopes of the absolute insertion sum and their supports

The condition `it:rg-marked` (Definition 4.4 [`def:rg-witness`]) is imposed, for the witness conclusion only, on a
translation-covariant family of connected patterns of size at least `B_β`. It concerns the
nonnegative sum `b̄_{x,s}(U)` of `eq:rg-absolute-insertion` (Definition 4.4 [`def:rg-witness`]; the Lean sum is
`rgMarkedOverlapSum`) and says that this sum has envelopes `b̄ᵗ + b̄ᶠ`, with the exponential bounds
of Definition 4.4 [`def:rg-witness`], the fatness and rooted count of the *supports* `U` of `b̄ᶠ`
(Definition 4.4 [`def:rg-witness`]), and two consequences derived in Remark 4.5 [`rem:rg-sources`]: the
envelopes may be taken to vanish unless `x ∈ S(U)` and `|U| ≥ max(s, B_β)`, and the supports `U` of `b̄ᵗ`
through `x` of size `m` number at most `C₀^m`. The count and fatness clauses concern these supports, and not the marked patterns `W`; the record
`RGMarkedWitnessBounds` (`DefsAdmissible.lean`) attaches them to the patterns `W` and is therefore
not the source's `(W)`. The structure below renders Definition 4.4 [`def:rg-witness`], with the two consequences of
Remark 4.5 [`rem:rg-sources`] above, clause by clause (statement
at the end of the file). The older record is not a source premise.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Lozenge

noncomputable section

/-- The condition (W), `it:rg-marked`, Definition 4.4 [`def:rg-witness`], for an admissible family `D`.

The data are the marked family `𝒲_Λ`, the rates `ε'_β`, `R'_β`, and the envelopes `b̄ᵗ`, `b̄ᶠ` of the
absolute insertion sum `rgMarkedOverlapSum` (`eq:rg-absolute-insertion`, with
`q = qᵗ + qᶠ = D.torusThinEnvelope + D.torusFatEnvelope`). Every clause carries the source line it
renders. -/
structure RGMarkedEnvelopeBounds {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) where
  /-- The family `𝒲_Λ`, one finite set of patterns per torus `T` of the admissible family
  (Definition 4.4 [`def:rg-witness`]: "a translation-covariant family `𝒲_{T_n}` of witnesses. Its members are connected patterns of size at least `B_β`, counted without duplicates"; `Finset` counts without duplicates). -/
  marked : ∀ _β, Ξ → (T : RGTorusShape) → T ∈ D.tori → Finset (RGTorusPattern T)
  /-- Translation covariance of `𝒲_Λ` (Definition 4.4 [`def:rg-witness`]). -/
  marked_translation_covariant : ∀ β ξ T (hT : T ∈ D.tori) P Q,
    rgTorusTranslationRelated T P Q →
      (P ∈ marked β ξ T hT ↔ Q ∈ marked β ξ T hT)
  /-- Every member of `𝒲_Λ` has at least `B_β = D.fatSize β` lozenges, its size `rgTorusPatternSize` being
  its number of lozenges (Definition 4.4 [`def:rg-witness`]; `B_β` is the constant of Definition 4.3 [`def:rg-admissible`]). -/
  marked_size : ∀ β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) P, P ∈ marked β ξ T hT →
      D.fatSize β ≤ (rgTorusPatternSize P : ℝ)
  /-- The rate `ε'_β` of Definition 4.4 [`def:rg-witness`]. -/
  epsilonMarked : ℝ → ℝ
  epsilonMarked_pos : ∀ β ∈ D.betaRange, 0 < epsilonMarked β
  /-- `ε'_β → 0` (Definition 4.4 [`def:rg-witness`]). -/
  epsilonMarked_tendsto_zero : Tendsto epsilonMarked atTop (nhds 0)
  /-- The radius `R'_β` of Definition 4.4 [`def:rg-witness`]. -/
  markedRadius : ℝ → ℝ
  markedRadius_pos : ∀ β ∈ D.betaRange, 0 < markedRadius β
  /-- `R'_β → ∞` (Definition 4.4 [`def:rg-witness`]). -/
  markedRadius_tendsto_top : Tendsto markedRadius atTop atTop
  /-- The envelope `b̄ᵗ_{x,s}(U)` of Definition 4.4 [`def:rg-witness`], as a function of the root `x`, the threshold `s` and
  the support `U`. -/
  thinEnvelope : ℝ → Ξ → (T : RGTorusShape) → T ∈ D.tori →
    QuotientHexVertex (rgPeriodLattice T.basis) → ℕ →
      Finset (RGTorusEdgeOrbit T) → ℝ
  /-- The envelope `b̄ᶠ_{x,s}(U)` of Definition 4.4 [`def:rg-witness`]. -/
  fatEnvelope : ℝ → Ξ → (T : RGTorusShape) → T ∈ D.tori →
    QuotientHexVertex (rgPeriodLattice T.basis) → ℕ →
      Finset (RGTorusEdgeOrbit T) → ℝ
  /-- Both envelopes are nonnegative (Definition 4.4 [`def:rg-witness`] "envelope"; Definition 4.4 [`def:rg-witness`] "nonnegative sum"). The
  quantification is over all roots `x`, all thresholds `s ≥ 1` (Definition 4.4 [`def:rg-witness`]) and all connected
  partial matchings `U`, including noncontractible ones (Definition 4.4 [`def:rg-witness`]). -/
  envelope_nonneg : ∀ β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) x (s : ℕ), 1 ≤ s → ∀ U, IsConnectedRGPartialMatching U →
      0 ≤ thinEnvelope β ξ T hT x s U ∧ 0 ≤ fatEnvelope β ξ T hT x s U
  /-- The sum `b̄_{x,s}(U)` of `eq:rg-absolute-insertion` (Definition 4.4 [`def:rg-witness`]) has envelopes
  `b̄ᵗ + b̄ᶠ` (Definition 4.4 [`def:rg-witness`]). -/
  envelope_bound : ∀ β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) x (s : ℕ), 1 ≤ s → ∀ U, IsConnectedRGPartialMatching U →
      rgMarkedOverlapSum D β ξ T hT (marked β ξ T hT) x s U ≤
        thinEnvelope β ξ T hT x s U + fatEnvelope β ξ T hT x s U
  /-- `b̄ᵗ_{x,s}(U) ≤ e^{-c₀ β^{3/10} |U|}` (Definition 4.4 [`def:rg-witness`]). -/
  thin_bound : ∀ β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) x (s : ℕ), 1 ≤ s → ∀ U, IsConnectedRGPartialMatching U →
      thinEnvelope β ξ T hT x s U ≤
        Real.exp (-D.c₀ * Real.rpow β (3 / 10) * (U.card : ℝ))
  /-- `b̄ᶠ_{x,s}(U) ≤ e^{ε'_β |U|}` (Definition 4.4 [`def:rg-witness`]). -/
  fat_bound : ∀ β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) x (s : ℕ), 1 ≤ s → ∀ U, IsConnectedRGPartialMatching U →
      fatEnvelope β ξ T hT x s U ≤ Real.exp (epsilonMarked β * (U.card : ℝ))
  /-- Both envelopes vanish unless `x ∈ S(U)` and `|U| ≥ max(s, B_β)`: "Both parts vanish unless `x∈S(U)` and `|U|≥max(s,B)`"
 (Lemma 4.12 [`lem:marked-union-envelopes`], in accordance with Remark 4.5 [`rem:rg-sources`]; in Definition 4.4 [`def:rg-witness`] the sum defining `b_{x,s}(U)` runs over witnesses `W ⊂ U` with `x ∈ S(W)` and `|W| ≥ s`, of size at least `B_β`). -/
  envelopes_vanish : ∀ β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) x (s : ℕ), 1 ≤ s → ∀ U, IsConnectedRGPartialMatching U →
      (x ∉ rgTorusEdgeFamilySupport U ∨ (U.card : ℝ) < max (s : ℝ) (D.fatSize β)) →
        thinEnvelope β ξ T hT x s U = 0 ∧ fatEnvelope β ξ T hT x s U = 0
  /-- "The `thin` patterns `U` have at most `C₀^m` choices of size `m` through `x`" (Lemma 4.12 [`lem:marked-union-envelopes`]; for a general family the count is derived in
 Remark 4.5 [`rem:rg-sources`]): the
 supports `U` of `b̄ᵗ_{x,s}` that contain `x` and have `m` edges are at most `C₀^m` in number. -/
  thin_support_count : ∀ β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) x (s : ℕ), 1 ≤ s → ∀ m : ℕ,
      ((rgTorusRootedPatterns T x m
        (fun P => thinEnvelope β ξ T hT x s P.1 ≠ 0)).ncard : ℝ) ≤ D.C₀ ^ m
  /-- Definition 4.4 [`def:rg-witness`]: every support `U` of `b̄ᶠ_{x,s}`
  is `(ε'_β, R'_β)`-fat, including the noncontractible ones (Definition 4.4 [`def:rg-witness`]). -/
  fat_support_shape : ∀ β (hβ : β ∈ D.betaRange), ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) x (s : ℕ), 1 ≤ s → ∀ P : RGTorusPattern T,
      fatEnvelope β ξ T hT x s P.1 ≠ 0 →
        rgIsFatTorusPattern T P ⟨epsilonMarked β, epsilonMarked_pos β hβ⟩
          ⟨markedRadius β, markedRadius_pos β hβ⟩
  /-- "There are at most `e^{(ε'_β + C/n) m}` such patterns of size `m` through `x`" (Definition 4.4 [`def:rg-witness`]): the supports of
 `b̄ᶠ_{x,s}` through `x` with `m` edges are at most `e^{(ε'_β + C/n) m}` in number, where `C` is
 the shape constant of the family and `n` the scale of the torus. -/
  fat_support_count : ∀ β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
    ∀ T (hT : T ∈ D.tori) x (s : ℕ), 1 ≤ s → ∀ m : ℕ,
      ((rgTorusRootedPatterns T x m
        (fun P => fatEnvelope β ξ T hT x s P.1 ≠ 0)).ncard : ℝ) ≤
        Real.exp ((epsilonMarked β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) * (m : ℝ))

/-- Every `RGTorusPattern` is a connected partial matching in the sense of the condition (W). -/
theorem isConnectedRGPartialMatching_of_pattern {T : RGTorusShape} (P : RGTorusPattern T) :
    IsConnectedRGPartialMatching P.1 :=
  ⟨P.2.2.1, P.2.2.2⟩

/-- Conversely a connected partial matching `U` (in the sense of the condition (W)) is a nonempty
quotient-torus pattern, so the support counts of `RGMarkedEnvelopeBounds`, which range over
`RGTorusPattern T`, range over all supports `U` for which the envelope clauses are asserted. -/
theorem rgTorusPattern_nonempty_of_isConnectedRGPartialMatching {T : RGTorusShape}
    {U : Finset (RGTorusEdgeOrbit T)} (hU : IsConnectedRGPartialMatching U) : U.Nonempty := by
  obtain ⟨hm, hc⟩ := hU
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  have := hc.nonempty
  simp [rgTorusEdgeFamilySupport] at this

/-- The thin support count of `RGMarkedEnvelopeBounds` holds for every envelope whenever the
admissible family counts all rooted patterns as `thin` (as `hmsosRgAdmissible` does: its `thin`
predicate is `True`, so its `torus_thin_root_count` is the unrestricted lattice-animal count): the
supports of any function are among all connected patterns through `x`. -/
theorem rgMarkedEnvelope_thin_support_count_of_allThin
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ D.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori)
    (hall : ∀ P, D.torusThin β ξ T hT P)
    (env : Finset (RGTorusEdgeOrbit T) → ℝ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) :
    ((rgTorusRootedPatterns T x m (fun P => env P.1 ≠ 0)).ncard : ℝ) ≤ D.C₀ ^ m := by
  refine le_trans ?_ (D.torus_thin_root_count β hβ ξ hξ T hT x m)
  have hsub : rgTorusRootedPatterns T x m (fun P => env P.1 ≠ 0) ⊆
      rgTorusRootedPatterns T x m (D.torusThin β ξ T hT) :=
    fun P hP => ⟨hP.1, hall P, hP.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)

end

end TiltedIsing.Impl.RG

end

/-!
## `RGMarkedEnvelopeBounds` (condition (W), `it:rg-marked`, Definition 4.4 [`def:rg-witness`])

Lean statement: the structure `RGMarkedEnvelopeBounds D` above, for an admissible family
`D: RGAdmissible Ξ`. It is a hypothesis (§5.6 [`sec:interacting-witnesses`] begins by assuming condition (W)
of Definition 4.4 [`def:rg-witness`]), never a conclusion for an arbitrary `D`; for the HMSOS family a value is constructed in
`HmsosRgMarkedEnvelopeFinal.lean` (`hmsosRgMarkedEnvelopeBounds`), not in this file.

Line-by-line rendering.

* Definition 4.4 [`def:rg-witness`], "a translation-covariant family `𝒲_{T_n}` of witnesses. Its members are connected patterns of size at least `B_β`, counted without duplicates": `marked` (a `Finset` of `RGTorusPattern T`, which are connected), the field
 `marked_translation_covariant`, and `marked_size` (`D.fatSize β = B_β`).
* Definition 4.4 [`def:rg-witness`], "a root `x` and a size threshold `s ≥ 1`, define for each connected partial matching `U`":
 every envelope field quantifies over `T ∈ D.tori`, the root `x`, `1 ≤ s` and
 `IsConnectedRGPartialMatching U` (all connected partial matchings of the torus, contractible or
 not).
* eq. (4.2) [`eq:rg-absolute-insertion`], the sum `eq:rg-absolute-insertion` with `q = qᵗ + qᶠ`: `rgMarkedOverlapSum`
 (outer sum over `W ∈ marked`, `x ∈ S(W)`, `|W| ≥ s`, `W ⊆ U`; inner sum over finite collections
 of patterns with pairwise disjoint supports, `P_i ⊆ U`, `S(P_i) ∩ S(W) ≠ ∅`,
 `W ∪ ⋃ P_i = U`; product of `D.torusThinEnvelope + D.torusFatEnvelope`; the empty collection is
 allowed). The field `envelope_bound` states that this sum is at most `b̄ᵗ + b̄ᶠ`, the envelope that the sum `b̄_{x,s}(U)` admits in Definition 4.4 [`def:rg-witness`].
* Definition 4.4 [`def:rg-witness`], `b̄ᵗ ≤ e^{-c₀ β^{3/10} |U|}`, `b̄ᶠ ≤ e^{ε'_β |U|}`: `thin_bound` (with `c₀ =
 D.c₀`) and `fat_bound`; nonnegativity of the envelopes: `envelope_nonneg`.
* Remark 4.5 [`rem:rg-sources`], the envelopes may be taken to vanish unless `x ∈ S(U)` and `|U| ≥ max(s, B_β)` (`eq:rg-absolute-insertion` sums over `W` with `x ∈ S(W)`, `|W| ≥ s`, `W ⊂ U`, and the members of the family have size at least `B_β`; `eq:marked-union-size`): `envelopes_vanish`.
* Remark 4.5 [`rem:rg-sources`], the rooted count of the `thin` supports of size `m` through `x` by `C₀^m`, derived there from the count of connected supports (no such count is stated for the `thin` family in `it:rg-marked`):
 `thin_support_count`; the family is the set of supports `U` of `b̄ᵗ_{x,s}` (Lemma 4.12 [`lem:marked-union-envelopes`]), the count is `rgTorusRootedPatterns T x m` (size `m`, contains `x` in its support).
* Definition 4.4 [`def:rg-witness`], every `U` with `b̄ᶠ_{x,s}(U) > 0` is `(ε'_β, R'_β)`-`fat`: `fat_support_shape`
 (`rgIsFatTorusPattern`, which includes winding patterns).
* Definition 4.4 [`def:rg-witness`], at most `e^{(ε'_β + C/n) m}` such supports of size `m` through `x`: `fat_support_count`, with `C =
 D.shapeConstant` and `n = T.scale`.
* Definition 4.4 [`def:rg-witness`], `ε'_β → 0`, `R'_β → ∞`: `epsilonMarked_tendsto_zero`, `markedRadius_tendsto_top`.
* Definition 4.4 [`def:rg-witness`], "All bounds are uniform in `x, s` and include noncontractible patterns": the fields
 quantify over all `x`, `s ≥ 1` after the constants (`epsilonMarked`, `markedRadius`, `c₀`, `C₀`,
 `shapeConstant`), none of which depends on `x`, `s`, `U` or the torus beyond `n = T.scale` in the
 entropy correction.

Quantifier order and constants. `D` is fixed first, so `c₀`, `C₀`, `shapeConstant` are those of the
family; `epsilonMarked` and `markedRadius` are chosen with the record, before `β`, `ξ`, `T`, `x`,
`s`, `U`, `m`; the counts are uniform in `x`, `s`, `m` and the torus.

Readings that the source leaves open. (i) The thin/fat counts are per pair `(x, s)` (the supports
of `b̄ᵗ_{x,s}`, `b̄ᶠ_{x,s}`), not for the union over `s`; this is the reading of Lemma 4.12 [`lem:marked-union-envelopes`] and of
the Lean statement of `PeriodicMarkedEnvelopeConclusion`. (ii) The size threshold `s` is quantified
for `s ≥ 1` as in Definition 4.4 [`def:rg-witness`], whereas the older record `RGMarkedWitnessBounds` quantifies over all `s`.
(iii) The exponent of the thin bound is `D.c₀ β^{3/10}`, as in the older record.
-/

