-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstIntegration
public import TiltedIsing.Impl.Transfer.InteractingWitnessTailPinned
public import TiltedIsing.Impl.RG.TorusFirstStepFiniteConclusion
import Mathlib.Tactic

/-! # The witness first integration: the norm, the two source nodes, and their composition

* `singleInsertionNorm`: the norm `eq:single-insertion-norm` (eq. (5.60) [`eq:single-insertion-norm`]),
  `‖Q_x‖_{a,c;x} = |Q_x(∅)| + ∑_{S ≠ ∅} |Q_x(S)| c^{|S|} e^{aℓ(S ∪ {x})}`, on a spatial kernel (monomial
  coefficients in the first-step kernel convention, torus tree length `torusFirstTreesQuotientTreeLength`,
  a triangle identified with its honeycomb cell, §5.6 [`sec:interacting-witnesses`]);
* `SpatialKernelColourBalanced`: equal black and white degree in every monomial (the hypothesis of
  Lemma 5.47 [`lem:one-insertion-rg`]);
* `HasSingleInsertionRepresentative`, `HasBalancedSingleInsertionRepresentative`: a slow polynomial is
  the image under the first-step spatial output map of a (balanced) spatial kernel of norm `≤ q`;
* `WitnessFirstIntegrationBound`: `eq:witness-insertion-smallness` of `prop:witness-first-integration`
  (Proposition 5.46 [`prop:witness-first-integration`]) for `Q_{x,s} = witnessFirstIntegrationQ`; NOT proved;
* `WitnessFirstIntegrationBalancedBound`: the same with a balanced representative (adds the equal-degree hypothesis of
  Lemma 5.47 [`lem:one-insertion-rg`]); NOT proved;
* `OneInsertionRgBound`: `eq:one-insertion-unnormalized` of `lem:one-insertion-rg` (Lemma 5.47 [`lem:one-insertion-rg`])
  for every first-integrated torus insertion with a balanced representative of norm `≤ q`, with
  `𝓜_N` pinned; NOT proved;
* `witnessZeroSourceOutput_isUnit_of_finiteConclusion`: the zero-source output is a unit, from the
  `TorusFirstStepFiniteConclusion` (PROVEN);
* `witnessInsertionUniformBoundPinned_of_firstIntegration`: the two nodes compose to the pinned
  composite `WitnessInsertionUniformBoundPinned` (CONDITIONAL helper; the composition is the exact
  first integration `witnessInsertionBerezin_eq_firstIntegration` and the output identity).

The moving first integration at "fixed matched parameters" (Proposition 5.46 [`prop:witness-first-integration`]) is a
cutoff family `cutOf β ξ T w y`, a parameter of the Props: the repository does not pin the matched
cutoff, and the source fixes it in `lem:moving-first-integration`. The representative is taken in the
first step's spatial output fields at unit degree weight, `(r_B, r_W) = (d^{-1/2}, d^{1/2})` with `d`
the cutoff scale, so that the degree weight `c^{|S|}` appears once, explicitly, as in the source formula.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- The norm `eq:single-insertion-norm` (eq. (5.60) [`eq:single-insertion-norm`]) of a spatial kernel `K` with distinguished
vertex `x`: `|K(∅)| + ∑_{S ≠ ∅} |K(S)| c^{|S|} e^{a ℓ(S ∪ {x})}`, with `ℓ` the torus tree length. -/
def singleInsertionNorm {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (a c : ℝ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (K : Algebra d) : ℝ :=
  ‖(monomialBasis d).coord ∅ K‖ +
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).erase ∅,
      ‖(monomialBasis d).coord S K‖ * c ^ S.card *
        Real.exp (a * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
          (insert x (S.image out)))

/-- Equal black and white degree in every monomial of a spatial kernel (Lemma 5.47 [`lem:one-insertion-rg`]); the colour
of a spatial generator `i` is the colour bit of the vertex `out i`. -/
def SpatialKernelColourBalanced {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (K : Algebra d) : Prop :=
  ∀ S : Finset (Fin (2 * d)), (monomialBasis d).coord S K ≠ 0 →
    (S.filter (fun i => (out i).2 = true)).card = (S.filter (fun i => (out i).2 = false)).card

/-- The first step's spatial output map at unit degree weight, `(r_B, r_W) = (d^{-1/2}, d^{1/2})`. -/
def unitSpatialOutput {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    GeneratorSpace d →ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)) :=
  torusFirstStepSpatialOutputToRetained cut y (1 / Real.sqrt cut.cutoff.d.1)
    (Real.sqrt cut.cutoff.d.1) out

/-- A slow polynomial `Q` has a spatial representative of norm at most `q`. -/
def HasSingleInsertionRepresentative {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (a c : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y))) (q : ℝ) : Prop :=
  ∃ (d : ℕ) (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (K : Algebra d),
    ExteriorAlgebra.map (unitSpatialOutput cut y out) K = Q ∧ singleInsertionNorm out a c x K ≤ q

/-- A slow polynomial `Q` has a colour-balanced spatial representative of norm at most `q`. -/
def HasBalancedSingleInsertionRepresentative {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (a c : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y))) (q : ℝ) : Prop :=
  ∃ (d : ℕ) (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (K : Algebra d),
    ExteriorAlgebra.map (unitSpatialOutput cut y out) K = Q ∧ SpatialKernelColourBalanced out K ∧
      singleInsertionNorm out a c x K ≤ q

/-- A cutoff family for the moving first integration with the matched parameters held fixed. -/
abbrev RgCutoffFamily (Ξ : Type) : Type :=
  ℝ → Ξ → RGTorusShape → LiquidHoneycombWeights → (Fin 3 → ℂ) → TorusFirstStepCutoff

/-- `eq:witness-insertion-smallness` of `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]), for the
norm parameters `a, c`: `‖Q_{x,s}‖_{a,c;x} ≤ C e^{-c₁ max(s,B_β)}`, uniformly in the unit character
(the proof of Proposition 5.46 [`prop:witness-first-integration`]), the scalar term included (it is the `S = ∅` term of the norm), noncontractible witnesses
included (no restriction on `x, s`). NOT proved here. -/
def WitnessFirstIntegrationBound {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight) (cutOf : RgCutoffFamily Ξ)
    (a c : ℝ) : Prop :=
  ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
          HasSingleInsertionRepresentative (cutOf β ξ T w.toLiquidHoneycombWeights y) y a c x
            (witnessFirstIntegrationQ D marked β hβ ξ hξ T hT x s hs
              (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y)
            (C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)))

/-- `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]), estimate part, in the source's form: "for some `a,c,c₁>0`, `‖Q_{x,s}‖_{a,c;x} ≤ Ce^{-c₁m₀}`" — the norm parameters `a ≥ 0`, `c > 0`
are existential. NOT proved here. -/
def WitnessFirstIntegrationStatement {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight) (cutOf : RgCutoffFamily Ξ) :
    Prop :=
  ∃ a c : ℝ, 0 ≤ a ∧ 0 < c ∧ WitnessFirstIntegrationBound D marked K cutOf a c

/-- `WitnessFirstIntegrationBound` with a colour-balanced representative: `prop:witness-first-integration`
together with the equal-degree hypothesis of Lemma 5.47 [`lem:one-insertion-rg`]. NOT proved here. -/
def WitnessFirstIntegrationBalancedBound {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight) (cutOf : RgCutoffFamily Ξ)
    (a c : ℝ) : Prop :=
  ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
          HasBalancedSingleInsertionRepresentative (cutOf β ξ T w.toLiquidHoneycombWeights y) y a c x
            (witnessFirstIntegrationQ D marked β hβ ξ hξ T hT x s hs
              (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y)
            (C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)))

theorem witnessFirstIntegrationBound_of_balanced {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D} {K : Set NormalizedLiquidWeight}
    {cutOf : RgCutoffFamily Ξ} {a c : ℝ}
    (h : WitnessFirstIntegrationBalancedBound D marked K cutOf a c) :
    WitnessFirstIntegrationBound D marked K cutOf a c := by
  obtain ⟨C, c₁, hC, hc₁, hev⟩ := h
  refine ⟨C, c₁, hC, hc₁, ?_⟩
  filter_upwards [hev] with β hβ hβmem
  obtain ⟨N, hN⟩ := hβ hβmem
  refine ⟨N, fun ξ hξ T hT hNT w hw y hy x s hs => ?_⟩
  obtain ⟨d, out, K, hK, -, hn⟩ := hN ξ hξ T hT hNT w hw y hy x s hs
  exact ⟨d, out, K, hK, hn⟩

/-- The unnormalized Grassmann partition function of a first-integrated torus insertion `Q`, coefficient
of `t` (Lemma 5.47 [`lem:one-insertion-rg`]): `J⁻¹ 𝒩 ∫ dψ_slow e^{C+U} Q e^{(ψ, K_slow ψ)}`, with `e^{C+U}` the zero-source
first-step output. -/
def firstIntegratedInsertionBerezin {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori) (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T C y))) : ℂ :=
  ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
      firstStepConvolutionNormalization (torusFirstStepConvolutionSymbol T C y)
        (torusFirstStepConvolutionCutoff T C y)) *
    berezin (Fintype.card (TorusFirstTreesSlowModeIndex T C y))
      (witnessZeroSourceOutput D β ξ T hT C y * Q *
        bilinearExp (Fintype.card (TorusFirstTreesSlowModeIndex T C y))
          (torusFirstTreesActualSlowModeKernel C y))

/-- `eq:one-insertion-unnormalized` of `lem:one-insertion-rg` (Lemma 5.47 [`lem:one-insertion-rg`]), with
`𝓜_N = e^{V_N(p_D + Re Δ)}` pinned: for every first-integrated torus insertion `Q` with a balanced
representative of norm `≤ q`, `|[t]𝔷_N^θ[t]| ≤ C q 𝓜_N`, uniformly in the unit character (singular ones
included), with `C` independent of the support of the insertion. NOT proved here. -/
def OneInsertionRgBound {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (K : Set NormalizedLiquidWeight) (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ)
    (cutOf : RgCutoffFamily Ξ) (a c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
    ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
          (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T
            (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y))),
          HasBalancedSingleInsertionRepresentative (cutOf β ξ T w.toLiquidHoneycombWeights y) y a c
              x Q q →
            ‖firstIntegratedInsertionBerezin D β ξ T hT
                (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y Q‖ ≤
              C * q * rgDeletedDeterminantNormalization T (Dsp β ξ w.toLiquidHoneycombWeights)
                (Δ β ξ w.toLiquidHoneycombWeights)

/-- For the witness insertion, the coefficient of `t` of the unnormalized twisted integral is the
partition function of `Q_{x,s}` in the sense of `firstIntegratedInsertionBerezin` (from
`witnessInsertionBerezin_eq_firstIntegration` and the output identity), when the zero-source output is
a unit. -/
theorem witnessInsertionBerezin_eq_firstIntegratedInsertionBerezin {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
    (hunit : IsUnit (witnessZeroSourceOutput D β ξ T hT C y)) :
    witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs C.weights y =
      firstIntegratedInsertionBerezin D β ξ T hT C y
        (witnessFirstIntegrationQ D marked β hβ ξ hξ T hT x s hs C y) := by
  rw [witnessInsertionBerezin_eq_firstIntegration D marked β hβ ξ hξ T hT x s hs C y hy.1 hy.2.1
    hy.2.2]
  unfold firstIntegratedInsertionBerezin witnessFirstIntegrationQ
  rw [← mul_assoc (witnessZeroSourceOutput D β ξ T hT C y), Ring.mul_inverse_cancel _ hunit,
    one_mul]

/-- The composition of the two source nodes (Lemma 5.47 [`lem:one-insertion-rg`] applied to Proposition 5.46 [`prop:witness-first-integration`]) gives the
pinned composite `WitnessInsertionUniformBoundPinned`. CONDITIONAL helper: `hW`, `hO` are the two
nodes for the same norm parameters `a, c` and the same cutoff family; `hcutw` says the cutoff carries the
weights; `hunit` is the invertibility of the zero-source first-step output for large `β` and `N`
(discharged torus by torus by `witnessZeroSourceOutput_isUnit_of_finiteConclusion` from the finite
first step). -/
theorem witnessInsertionUniformBoundPinned_of_firstIntegration {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ) (cutOf : RgCutoffFamily Ξ)
    (hcutw : ∀ β ξ T w y, (cutOf β ξ T w y).cutoff.weights = w)
    (hunit : ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ ξ (T : RGTorusShape) (hT : T ∈ D.tori) w y,
      N ≤ (T.scale : ℕ) → IsUnitTwist y →
        IsUnit (witnessZeroSourceOutput D β ξ T hT (cutOf β ξ T w y).cutoff y))
    (a c : ℝ) (hW : WitnessFirstIntegrationBalancedBound D marked K cutOf a c)
    (hO : OneInsertionRgBound D K Dsp Δ cutOf a c) :
    WitnessInsertionUniformBoundPinned D marked K Dsp Δ := by
  obtain ⟨CW, c₁, hCW, hc₁, hevW⟩ := hW
  obtain ⟨CO, hCO, hevO⟩ := hO
  refine ⟨CO * CW, c₁, mul_pos hCO hCW, hc₁, ?_⟩
  filter_upwards [hevW, hevO, hunit] with β hβW hβO hβU hβ
  obtain ⟨N₁, hN₁⟩ := hβW hβ
  obtain ⟨N₂, hN₂⟩ := hβO hβ
  obtain ⟨N₃, hN₃⟩ := hβU
  refine ⟨max N₁ (max N₂ N₃), fun ξ hξ T hT hNT w hw y hy x s hs => ?_⟩
  set w' := w.toLiquidHoneycombWeights with hw'
  set cut := cutOf β ξ T w' y with hcut
  have hrep := hN₁ ξ hξ T hT ((le_max_left _ _).trans hNT) w hw y hy x s hs
  have hbd := hN₂ ξ hξ T hT (((le_max_left _ _).trans (le_max_right _ _)).trans hNT) w hw y hy x _ _
    hrep
  have heq := witnessInsertionBerezin_eq_firstIntegratedInsertionBerezin D marked β hβ ξ hξ T hT
    x s hs cut.cutoff y hy
    (hN₃ ξ T hT w' y (((le_max_right _ _).trans (le_max_right _ _)).trans hNT) hy)
  rw [hcutw] at heq
  rw [heq]
  calc _ ≤ CO * (CW * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β))) *
        rgDeletedDeterminantNormalization T (Dsp β ξ w') (Δ β ξ w') := hbd
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
open scoped FirstSourceGaussianBanach in
/-- An exponential in the Grassmann algebra is a unit, with two-sided inverse `e^{-Z}`. -/
theorem isUnit_normedSpaceExp_algebra {k : ℕ} (Z : Algebra k) : IsUnit (NormedSpace.exp Z) := by
  let +nondep : NormedAlgebra ℚ (Algebra k) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [isUnit_iff_exists]
  refine ⟨NormedSpace.exp (-Z), ?_, ?_⟩
  · rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl Z)), add_neg_cancel,
      NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl Z)), neg_add_cancel,
      NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
open scoped FirstSourceGaussianBanach in
/-- The zero-source first-step output is a unit whenever the finite first step holds: there it
equals `e^{C₀ + S V}` (first identity of `TorusFirstStepFiniteConclusion` at zero source). -/
theorem witnessZeroSourceOutput_isUnit_of_finiteConclusion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1) (c a ρ : ℝ) (hρ : 0 ≤ ρ)
    (M δ : ENNReal) {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hfin : TorusFirstStepFiniteConclusion D β hβ ξ hξ hT cut y hy c a ρ M δ (F := F) out) :
    IsUnit (witnessZeroSourceOutput D β ξ T hT cut.cutoff y) := by
  have h := hfin.2.2.2.2 (fun _ => 0) (fun _ _ => rfl) (fun _ => by simpa using hρ)
  obtain ⟨hid, -⟩ := h
  unfold witnessZeroSourceOutput witnessFirstStepIntegration witnessFirstStepLift
  rw [hid]
  exact isUnit_normedSpaceExp_algebra _

/-! ### Statements

* `witnessInsertionUniformBoundPinned_of_firstIntegration` (CONDITIONAL helper). Source: the proof of
  `lem:one-insertion-rg` (the proof of Lemma 5.47 [`lem:one-insertion-rg`]) applied to the witness insertion of
  `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]). Statement: for `D, marked, K, Dsp, Δ` and a
  cutoff family `cutOf` carrying the weights (`hcutw`), if the zero-source first-step output is a unit
  for large `β`, `N` (`hunit`), and for norm parameters `a, c` both
  `WitnessFirstIntegrationBalancedBound D marked K cutOf a c` (constants `C_W, c₁`) and
  `OneInsertionRgBound D K Dsp Δ cutOf a c` (constant `C_O`) hold, then
  `WitnessInsertionUniformBoundPinned D marked K Dsp Δ` holds with `C = C_O C_W` and the same `c₁`.
  Quantifier order: `K` first; constants depend on `K` and `a, c` only; `β` eventually; `N = N(β)` the
  maximum of the three `N`s; then `ξ, T, w ∈ K, y, x, s`. Premises: `hW`, `hO`, `hunit`, `hcutw`; none is
  discharged here except that `hunit` is available torus by torus from the finite first step
  (`witnessZeroSourceOutput_isUnit_of_finiteConclusion`).
* `witnessZeroSourceOutput_isUnit_of_finiteConclusion` (PROVEN from the definition). Statement:
  `TorusFirstStepFiniteConclusion D β hβ ξ hξ hT cut y hy c a ρ M δ out → 0 ≤ ρ →
  IsUnit (witnessZeroSourceOutput D β ξ T hT cut.cutoff y)`.
* `witnessInsertionBerezin_eq_firstIntegratedInsertionBerezin` (PROVEN; premise `hunit` at one torus):
  `[t]𝔷_N^θ[t] = J⁻¹ 𝒩 ∫ e^{C+U} Q_{x,s} e^{K_slow}` at every unit twist.
-/

end

end TiltedIsing.Impl.Transfer
