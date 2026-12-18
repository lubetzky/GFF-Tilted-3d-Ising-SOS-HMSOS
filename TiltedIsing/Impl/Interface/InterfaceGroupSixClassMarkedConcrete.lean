-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarkedCounts

/-! # The marked absolute envelopes of the interface coefficients at the concrete contact labels

§3.3.8 [`sec:interface-perturbed-absolute-history`] (the two kinds of contact marks, their weights, footprints
`A_X^φ`), the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`] (`st:interface-completion-gas`, `st:interface-completion-geometry`), §4 [`sec:model-grassmann`]
(the proof of Theorem 4.7 [`thm:history-rg-input`]).

This file instantiates the abstract marks of `InterfaceGroupSixClassMarkedEnvelope.lean` by the contact
labels `x` of the physical cylinder (`U.family.Label (interfacePhysicalContactWorld U hn M)`), with

* footprint faces `interfaceMarkFaces` (the reference faces meeting the footprint `interfaceMarkFootprint`
  of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], at most `6 C₀ m_X` of them);
* mass `m_X`, footprint constant `c = 6 C₀`;
* the absolute mark weight `interfaceMarkEnvelopeWeight = exp(3^{2 C₀ m_X} |a_t(X)|) - 1`: the sum of the
  absolute weights `|b_X| e^{-t m_X} (|φ ∩ N_X|^{-1}` per reference mark, `|D_X(V)|` per interaction mark,
  §3.3.8 [`sec:interface-perturbed-absolute-history`]) of all multisets of marks with the label `X` is `exp(κ_X) - 1` with `κ_X` at most
  `|a_t(X)| 3^{|R_X|}` and `|R_X| ≤ 2 C₀ m_X` (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]).  NB. the domination of the absolute value
  of the source's labelled terms by this weight is NOT formalized here (the signed gas of groups with marks
  is not defined in Lean); the envelope below is a closed object whose bounds are what (W) uses.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology MeasureTheory TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Labels

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The contact labels of the physical cylinder of the tiling `M`. -/
abbrev InterfaceContactLabelOf :=
  U.family.Label (interfacePhysicalContactWorld U hn M.1)

/-- The mass `m_X` of a contact label. -/
def interfaceContactLabelMass (x : InterfaceContactLabelOf U hn M) : ℕ :=
  U.family.mass (interfacePhysicalContactWorld U hn M.1) x

/-- The reference faces carrying the footprint `mfoot(X)` of a contact label (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfaceMarkFaces (x : InterfaceContactLabelOf U hn M) : Finset (InterfaceFaceOf n Θ₁ Θ₂) :=
  interfaceFootprintFaces (interfaceReferenceSurface M)
    (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M) x)

theorem interfaceMarkFaces_subset_reference (x : InterfaceContactLabelOf U hn M) :
    (↑(interfaceMarkFaces U hn M x) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 :=
  interfaceFootprintFaces_subset_reference _ _

/-- A mark is carried by at most `6 C₀ m_X` reference faces (`interfaceMarkFootprint_card_le`). -/
theorem interfaceMarkFaces_card_le (x : InterfaceContactLabelOf U hn M) :
    ((interfaceMarkFaces U hn M x).card : ℝ) ≤
      (6 * (C₀ : ℝ)) * (interfaceContactLabelMass U hn M x : ℝ) := by
  have h1 := interfaceFootprintFaces_card_le (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)
    (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M) x)
  have h2 := interfaceMarkFootprint_card_le U hn M.1 M.2 (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M) x
  have h3 : (interfaceMarkFaces U hn M x).card ≤ 6 * C₀ * interfaceContactLabelMass U hn M x :=
    h1.trans h2
  unfold interfaceContactLabelMass
  exact_mod_cast h3

/-- The absolute mark weight `exp(3^{2 C₀ m_X} |a_t(X)|) - 1` (nonnegative, as an extended real). -/
def interfaceMarkEnvelopeWeight (t : ℝ) (x : InterfaceContactLabelOf U hn M) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((3 : ℝ) ^ (2 * C₀ * interfaceContactLabelMass U hn M x) *
    |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x|) - 1)

/-- The absolute mark weight decays at least like `e^{-(t - s) m_X}` when the temperature is raised from `s`
to `t ≥ s` (convexity of `exp - 1` at `0`; the mark mass carries the energy of the group: Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem interfaceMarkEnvelopeWeight_le (x : InterfaceContactLabelOf U hn M) {s t : ℝ} (hst : s ≤ t) :
    interfaceMarkEnvelopeWeight U hn M t x ≤
      ENNReal.ofReal (Real.exp (-(t - s) * (interfaceContactLabelMass U hn M x : ℝ))) *
        interfaceMarkEnvelopeWeight U hn M s x := by
  unfold interfaceMarkEnvelopeWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  set m : ℝ := (interfaceContactLabelMass U hn M x : ℝ) with hm
  set a : ℝ := (3 : ℝ) ^ (2 * C₀ * interfaceContactLabelMass U hn M x) *
    |contactActivity U.family s (interfacePhysicalContactWorld U hn M.1) x| with ha
  set k : ℝ := Real.exp (-(t - s) * m) with hk
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hk0 : 0 ≤ k := (Real.exp_pos _).le
  have hk1 : k ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hst) hm0])
  have hat : (3 : ℝ) ^ (2 * C₀ * interfaceContactLabelMass U hn M x) *
      |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x| = k * a := by
    simp only [ha, hk, hm, contactActivity, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [show (3 : ℝ) ^ (2 * C₀ * interfaceContactLabelMass U hn M x) *
      (|U.family.coefficient (interfacePhysicalContactWorld U hn M.1) x| *
        Real.exp (-t * (U.family.mass (interfacePhysicalContactWorld U hn M.1) x : ℝ))) =
      Real.exp (-(t - s) * (interfaceContactLabelMass U hn M x : ℝ)) *
        ((3 : ℝ) ^ (2 * C₀ * interfaceContactLabelMass U hn M x) *
          (|U.family.coefficient (interfacePhysicalContactWorld U hn M.1) x| *
            Real.exp (-s * (U.family.mass (interfacePhysicalContactWorld U hn M.1) x : ℝ)))) from by
      rw [show Real.exp (-t * (U.family.mass (interfacePhysicalContactWorld U hn M.1) x : ℝ)) =
        Real.exp (-(t - s) * (interfaceContactLabelMass U hn M x : ℝ)) *
          Real.exp (-s * (U.family.mass (interfacePhysicalContactWorld U hn M.1) x : ℝ)) from by
        rw [← Real.exp_add]; unfold interfaceContactLabelMass; congr 1; ring]
      ring]
  rw [hat]
  have hconvex := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (0 : ℝ))
    hk0 (sub_nonneg.mpr hk1) (show k + (1 - k) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconvex
  linarith

end Labels

section Envelopes

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- **The marked absolute envelope of the interface coefficients at the pattern `P`**, split by a label
(`thin`/`fat`): the sum over marked terms `(A, L)` at `P` of the concrete enlargement
`interfaceWitnessEnlargement U β M` of `e^{-tE(A)} ∏_{X ∈ L} w_t(X)` (the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]).
`attach A L` is the attachment constraint on the marks: each mark `X ∈ L` must be attached, at the level of
the plaquettes of the cylinder, to a reference face or to a changed face of the history `A` (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`],
`attached` of `interfacePerturbedMarkedFamilyBudget_of_rootBound`).  It is a parameter: all the geometric
results below hold for every `attach`; the numerical bounds of the envelopes need the genuine attachment
(without it, vertical translates of a label give infinitely many marks with the same footprint). -/
def interfaceMarkedCoefficientEnvelope (β t : ℝ)
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (attach : Finset (InterfaceAtomOf M) → Finset (InterfaceContactLabelOf U hn M) → Prop)
    (select : Finset (InterfaceAtomOf M) → Finset (InterfaceContactLabelOf U hn M) → Prop) : ℝ≥0∞ :=
  interfaceMarkedTermEnvelope (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M) t (interfaceMarkEnvelopeWeight U hn M t)
    (interfaceWitnessEnlargement U β M) (interfaceMarkFaces U hn M) P
    (fun A L => attach A L ∧ select A L)

/-- The `thin` label of the interface marked terms (`B = 2 ⌈√β⌉`, footprint constant `6 C₀`). -/
def interfaceMarkedCoefficientIsThin (β : ℝ) (A : Finset (InterfaceAtomOf M))
    (L : Finset (InterfaceContactLabelOf U hn M)) : Prop :=
  interfaceMarkedIsThin β (interfaceHistoryBudget β) (6 * (C₀ : ℝ)) (interfaceWitnessEnlargement U β M)
    (interfaceMarkFaces U hn M) (interfaceContactLabelMass U hn M) A L

/-- The `thin` envelope `q^t` (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def interfaceMarkedThinEnvelope (β t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (attach : Finset (InterfaceAtomOf M) → Finset (InterfaceContactLabelOf U hn M) → Prop) : ℝ≥0∞ :=
  interfaceMarkedCoefficientEnvelope U hn M β t P attach
    (fun A L => interfaceMarkedCoefficientIsThin U hn M β A L)

/-- The `fat` envelope `q^f` (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def interfaceMarkedFatEnvelope (β t : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (attach : Finset (InterfaceAtomOf M) → Finset (InterfaceContactLabelOf U hn M) → Prop) : ℝ≥0∞ :=
  interfaceMarkedCoefficientEnvelope U hn M β t P attach
    (fun A L => ¬ interfaceMarkedCoefficientIsThin U hn M β A L)

end Envelopes

/-- **Containment clause of the proof of Theorem 4.7 [`thm:history-rg-input`], with marks**. There is an absolute-in-`(n, Θ)` threshold `β₀` (depending only on the
perturbation through `C₀`... and nothing else) such that for `β ≥ β₀`, every torus with
`R_β ≤ interfaceCoverc · systole` and `2 < systole`, every physical tiling `M`, every temperature `t` and
every pattern `Q`: if the `fat` marked envelope at `Q` (marks included in the footprint, cost `H = E + M`)
does not vanish, then `B_β ≤ |Q|` and the tile pattern of `Q` is a member of
`𝒲_n^U = interfaceSixClassFamily U β n Θ₁ Θ₂`, at the same fixed constant as the mark-free fat groups. -/
theorem interfaceMarkedFatEnvelope_support_mem_sixClassFamily {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ (t : ℝ) (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂))
      (attach : Finset (InterfaceAtomOf M) → Finset (InterfaceContactLabelOf U hn M) → Prop),
      interfaceMarkedFatEnvelope U hn M β t Q attach ≠ 0 →
      interfaceHistoryBudget β ≤ Q.card ∧
      periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) Q) ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₀, h⟩ := interfaceMarkedFat_support_mem_sixClassFamily U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn M hs hs2 t Q attach hne => ?_⟩
  exact h β hβ M hs hs2 (interfaceMarkFaces U hn M) (interfaceContactLabelMass U hn M) (6 * (C₀ : ℝ))
    (by positivity) (interfaceMarkFaces_subset_reference U hn M)
    (interfaceMarkFaces_card_le U hn M) t (interfaceMarkEnvelopeWeight U hn M t)
    (fun A L => attach A L ∧ ¬ interfaceMarkedCoefficientIsThin U hn M β A L)
    (fun _ _ h => h.2) Q hne

/-- A marked term at the pattern `Q` of the concrete enlargement has a pattern of reference faces. -/
theorem interfaceMarkedTerm_subset_reference {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (A : Finset (InterfaceAtomOf M)) (L : Finset (InterfaceContactLabelOf U hn M)) :
    (↑(interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A
        (L.biUnion (interfaceMarkFaces U hn M))) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
  intro q hq
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with h | h
  · exact interfaceGroupPattern_mem_reference (interfaceWitnessEnlargement_props U β M) _ h
  · obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp h
    exact interfaceMarkFaces_subset_reference U hn M y (Finset.mem_coe.mpr hy)

/-- **Rooted count of the `thin` supports** (Definition 4.4 [`def:rg-witness`]): the patterns through `x` of a fixed size
`s` carrying a nonzero `thin` marked envelope are at most `729^s`. -/
theorem interfaceMarkedThinEnvelope_support_count {C₀ : ℕ} (U : InterfacePerturbation C₀) (β t : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (attach : Finset (InterfaceAtomOf M) → Finset (InterfaceContactLabelOf U hn M) → Prop)
    (hT : ∀ Q ∈ T, interfaceMarkedThinEnvelope U hn M β t Q attach ≠ 0 ∧
      x ∈ interfaceFaceFootprint Q) (s : ℕ) : ((T.filter (fun Q => Q.card = s)).card : ℝ) ≤ (729 : ℝ) ^ s := by
  refine interfaceFacePatternCount_le M x T (fun Q hQ => ?_) s
  obtain ⟨hne, hx⟩ := hT Q hQ
  have hnonempty : Nonempty (InterfaceMarkedTermsAtPattern
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      (interfaceWitnessEnlargement U β M) (interfaceMarkFaces U hn M) Q
      (fun A L => attach A L ∧ interfaceMarkedCoefficientIsThin U hn M β A L)) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (by
      unfold interfaceMarkedThinEnvelope interfaceMarkedCoefficientEnvelope interfaceMarkedTermEnvelope
      exact tsum_empty)
  obtain ⟨⟨⟨A, L⟩, -, hP, hconn, -⟩⟩ := hnonempty
  refine ⟨?_, hconn, hx⟩
  rw [← hP]
  exact interfaceMarkedTerm_subset_reference U β hn M A L

/-- **Rooted entropy of the `fat` supports** (Definition 4.4 [`def:rg-witness`]): the patterns through `x` of
a fixed size `s ≥ B` carrying a nonzero `fat` marked envelope are at most `exp(rate_β s)`, with a rate
tending to zero, uniformly in the temperatures and the marks. -/
theorem interfaceMarkedFatEnvelope_support_count {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ (c : ℝ) (rate : ℝ → ℝ) (β₁ : ℝ), 0 < c ∧ c ≤ interfaceCoverc ∧ Tendsto rate atTop (𝓝 0) ∧
      ∀ β : ℝ, β₁ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ → 2 < flatTorusSystole n Θ₁ Θ₂ → ∀ (t : ℝ)
      (attach : Finset (InterfaceAtomOf M) → Finset (InterfaceContactLabelOf U hn M) → Prop)
      (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂))),
      (∀ Q ∈ T, interfaceMarkedFatEnvelope U hn M β t Q attach ≠ 0 ∧ x ∈ interfaceFaceFootprint Q) →
      ∀ s : ℕ, interfaceHistoryBudget β ≤ (s : ℝ) →
        ((T.filter (fun Q => Q.card = s)).card : ℝ) ≤ Real.exp (rate β * (s : ℝ)) := by
  obtain ⟨c, rate, β₁, hc, hcc, hrate, h⟩ := interfaceMarkedFatPatternCount_le U
  refine ⟨c, rate, β₁, hc, hcc, hrate, fun β hβ n Θ₁ Θ₂ hn M hs hs2 t attach x T hT s hs' => ?_⟩
  refine h β hβ M hs hs2 (interfaceMarkFaces U hn M) (interfaceContactLabelMass U hn M)
    (6 * (C₀ : ℝ)) (by positivity) (interfaceMarkFaces_subset_reference U hn M)
    (interfaceMarkFaces_card_le U hn M) x T (fun Q hQ => ?_) s hs'
  obtain ⟨hne, hx⟩ := hT Q hQ
  have hnonempty : Nonempty (InterfaceMarkedTermsAtPattern
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      (interfaceWitnessEnlargement U β M) (interfaceMarkFaces U hn M) Q
      (fun A L => attach A L ∧ ¬ interfaceMarkedCoefficientIsThin U hn M β A L)) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (by
      unfold interfaceMarkedFatEnvelope interfaceMarkedCoefficientEnvelope interfaceMarkedTermEnvelope
      exact tsum_empty)
  obtain ⟨⟨⟨A, L⟩, hA, hP, hconn, hfat⟩⟩ := hnonempty
  exact ⟨A, L, hA, hP, hconn, hfat.2, hx⟩

/-- **Fatness of the `fat` supports** (Definition 4.4 [`def:rg-witness`]): a pattern with a nonzero `fat` marked envelope is
`(70/R + 32 δ, R/2)`-`fat` with `R = historyRadius β`, `δ = d_β + 2 C L/B`
(`interfaceMarkedFatEpsilon_tendsto`: the error tends to zero). -/
theorem interfaceMarkedFatEnvelope_support_isFat {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ (t : ℝ) (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂))
      (attach : Finset (InterfaceAtomOf M) → Finset (InterfaceContactLabelOf U hn M) → Prop),
      interfaceMarkedFatEnvelope U hn M β t Q attach ≠ 0 →
      ∃ ε r : {x : ℝ // 0 < x},
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ (faceSetTiles
          (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q) : Set _) ε r ∧
        ε.1 = 70 / historyRadius β + 32 * (historyThinThreshold β +
          2 * (interfaceCoverC * historyLength β / interfaceHistoryBudget β)) ∧
        r.1 = historyRadius β / 2 := by
  obtain ⟨β₀, h⟩ := interfaceMarkedFat_support_isFat U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn M hs hs2 t Q attach hne => ?_⟩
  exact h β hβ M hs hs2 (interfaceMarkFaces U hn M) (interfaceContactLabelMass U hn M) (6 * (C₀ : ℝ))
    (by positivity) (interfaceMarkFaces_subset_reference U hn M)
    (interfaceMarkFaces_card_le U hn M) t (interfaceMarkEnvelopeWeight U hn M t)
    (fun A L => attach A L ∧ ¬ interfaceMarkedCoefficientIsThin U hn M β A L)
    (fun _ _ h => h.2) Q hne

end
end TiltedIsing.Impl.Interface

/-!
## Statement — the concrete marked envelopes of the interface coefficients

Source: §3.3.8 [`sec:interface-perturbed-absolute-history`] (marks), the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`] (the proof of Theorem 4.7 [`thm:history-rg-input`]) (D).
Definitions: `interfaceMarkFaces` (reference faces meeting `interfaceMarkFootprint`; `interfaceMarkFaces_card_le`:
at most `6 C₀ m_X`), `interfaceMarkEnvelopeWeight` (`exp(3^{2 C₀ m_X} |a_t(X)|) - 1`, with
`interfaceMarkEnvelopeWeight_le`: the `e^{-(t - s) m_X}` decay), `interfaceMarkedCoefficientEnvelope` /
`interfaceMarkedThinEnvelope` / `interfaceMarkedFatEnvelope` (sum over marked terms with the attachment
parameter `attach`).
PROVEN here: containment `interfaceMarkedFatEnvelope_support_mem_sixClassFamily` (for EVERY `attach`),
`interfaceMarkedThinEnvelope_support_count` (≤ `729^s`), `interfaceMarkedFatEnvelope_support_count`
(≤ `exp(rate_β s)`, rate → 0, uniform in `t`, `attach`), `interfaceMarkedFatEnvelope_support_isFat`
(supports are `(70/R + 32δ, R/2)`-fat, `δ = d_β + 2CL/B`; the error → 0 by `interfaceMarkedFatEpsilon_tendsto`).
NOT proved: (i) that the weights dominate the absolute values of the source's labelled terms (the signed gas
of groups with marks is not defined in Lean); (ii) the genuine plaquette-level attachment `attach` of the
marks (to the reference faces or the changed faces of the history, the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]) is NOT defined: without it the
sums `interfaceMarkedTermEnvelope` can be infinite (vertical translates of a label have equal footprints), and
the thin bound `e^{-c β^{2/5}|P|}` and the fat bound `e^{η_β |P|}` of the ENVELOPES are not proved (they need
the anchored mark budget `eq:interface-perturbed-all-sector-absolute-budget`, whose Lean statement does not
exist).
-/
