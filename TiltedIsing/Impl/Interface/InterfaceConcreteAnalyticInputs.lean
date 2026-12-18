-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceConditionalLocality
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsBudget
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionThinGeometry

/-! # The analytic inputs of the connecting-union estimate as closed statements

See the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]. Stated with the `thin` predicate, the bad event and the radius as free variables, the two analytic
inputs of the quenched clauses of `prop:interface-perturbed-conditional-locality`
(`InterfaceRootedGroupActivityBound`, `InterfaceMarkedWitnessInput`) would be schemas, not provable
statements: with
`bad := fun _ => False` the witness alternative is false, and with `thin := fun _ => True` the rooted
bound contradicts the fat activities. This module fixes the three objects at the source's, as defined
objects:

* `thin := interfaceThinGroup β` (`= interfacePerturbedGeometricGroupIsThin β (2 * historyBudget β)`,
 the `thin` label of the geometric groups at the original temperature, §4 [`sec:model-grassmann`];
 the source's `thin`/`fat` split of the group patterns of the connecting-union estimate, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]);
* `bad x := interfaceQuenchedBadEvent Wfam U β cw M r x`, the witness event
 `B_x^U(⌈c_w R r⌉)` of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] on the edges of the tiling `M` (`R = historyRadius β`);
* the radius `R := r`, the ball radius of the statement.

The remaining parameters, `Wfam` (`𝒲_n^U`, §4 [`sec:model-grassmann`]) and `enlarge` (the witness enlargement,
§4 [`sec:model-grassmann`]), are exactly where the source has them ( supplies
`interfaceSixClassFamily` and `interfaceWitnessEnlargementFn`). The two Props
`InterfaceRootedBudgetStatement enlarge` (the thin envelope and the fat rooted entropy,
`prop:interface-mixed-envelopes`) and `InterfaceWitnessAlternativeStatement Wfam enlarge` (the
six-class verification) are the closed statements to be proved; the consumers
`interfaceQuenchedLocality_of_rooted_witness` and
`interfaceConditionalLocality_of_rooted_witness_tail` take them as hypotheses (conditional helpers).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

/-- The `thin` label of the connecting-union estimate for the interface groups over the reference of
the physical tiling `M` at inverse temperature `β` (§4 [`sec:model-grassmann`]):
`interfacePerturbedGeometricGroupIsThin β (2 * historyBudget β)`. -/
abbrev interfaceThinGroup {n Θ₁ Θ₂ : ℕ+} {M : RootingVolumeTorusTiling n Θ₁ Θ₂} (β : ℝ)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    Finset (Finset (InterfaceAtomOf M)) → Prop :=
  interfacePerturbedGeometricGroupIsThin β (2 * historyBudget β) enl

/-- The bad event `B_x^U(⌈c_w R r⌉)` of `eq:interface-perturbed-conditional-locality`
(Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]), `R = historyRadius β`, on the edge set of the tiling `M` (the reference of its
image). -/
def interfaceQuenchedBadEvent {C₀ : ℕ} (Wfam : InterfaceSixClassFamily) (U : InterfacePerturbation C₀)
    (cw β : ℝ) {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (r : ℕ)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : Prop :=
  interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * (r : ℝ)⌉₊
    (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))

/-- **The thin envelope and the fat rooted entropy, as a closed statement** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]:
"Reserving half the energy as in `prop:history-group-tails` still gives the `thin` bound `e^{-A_β|P|}` with `A_β=cβ^{2/5}`. For `fat` groups the auxiliary sum `eq:interface-perturbed-auxiliary-budget` gives `e^{o_β(1)|P|}` and the same rooted entropy bound applies"). For every admissible `U`, compact
positive slope range `K` and shift constants `C, c > 0` (the shift `γ_β = 2 C e^{-cβ}` of the
absorption of the last energy factor; the shift of the proof of
`interfaceMarkedBudgetInput_of_rootBound`): an enhancement constant `k > 0`, rates `ζ, η → 0` and a
threshold `β₀`, such that for `β ≥ β₀` and large tori in `K` and every tiling `M`, the rooted shifted
activity bound `InterfaceRootedGroupActivityBound` holds for the enlargement `enlarge U β M` with the
`thin` label `interfaceThinGroup β` and enhancement `a = k β^{2/5}/4`. The Prop is closed on defined
objects; `enlarge` is the source's enlargement. NOT proved: RG side. -/
def InterfaceRootedBudgetStatement (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∀ C c : ℝ, 0 < C → 0 < c →
      ∃ (k : ℝ) (ζ η : ℝ → ℝ) (β₀ : ℝ), 0 < k ∧ Tendsto ζ atTop (𝓝 0) ∧
        Tendsto η atTop (𝓝 0) ∧
        ∀ β : ℝ, β₀ ≤ β → 0 ≤ ζ β ∧ ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
          ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
          ∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
            InterfaceRootedGroupActivityBound U M (enlarge U β M)
              (interfaceThinGroup β (enlarge U β M)) β (k * β ^ (2 / 5 : ℝ) / 4)
              (2 * C * Real.exp (-c * β)) (ζ β) (η β)

/-- **The witness alternative of the connecting-union estimate, as a closed statement** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "If `Q<β^{-1/10}m`, the three-class estimate following `eq:sos-two-copy-budget` with `k=C_1M` gives `B_x^U(cRr)`"). For every admissible `U` and compact positive slope range `K`: a footprint
constant `C₁`, the witness constant `c_w > 0`, the radius constant `c_* > 0` and a threshold `β₀`; for
`β ≥ β₀` a threshold `n₀`; for large tori in `K`, every tiling `M`, every radius `r ≤ c_* n` and every
observation set `A`, `InterfaceMarkedWitnessInput` holds for the enlargement `enlarge U β M`, the mark
footprints `interfaceMarkFootprint`, the `thin` label `interfaceThinGroup β`, ball radius `r` and the bad
event `interfaceQuenchedBadEvent Wfam U c_w β M r`. Closed on defined objects, with `Wfam`, `enlarge`
where the source has them. NOT proved: the six-class verification. -/
def InterfaceWitnessAlternativeStatement (Wfam : InterfaceSixClassFamily)
    (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C₁ cw cstar β₀ : ℝ, 0 < cw ∧ 0 < cstar ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (r : ℕ),
          (r : ℝ) ≤ cstar * (n : ℝ) →
          ∀ A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
            InterfaceMarkedWitnessInput U hn M (enlarge U β M)
              (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M))
              (interfaceThinGroup β (enlarge U β M)) A (r : ℝ)
              (interfaceQuenchedBadEvent Wfam U cw β M r) C₁ β

/-- For every `k, C₁`, eventually `k β^{2/5} C₁ / 4 ≤ β / 8` (the side condition `a C₁ ≤ β/8` of the
mark enhancement, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: `A_β C₁/4 < c₀ β/2` for large `β`). -/
theorem interfaceMarkEnhancement_eventually (k C₁ : ℝ) :
    ∀ᶠ β : ℝ in atTop, k * β ^ (2 / 5 : ℝ) / 4 * C₁ ≤ β / 8 := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).eventually_ge_atTop
    (2 * |k * C₁|)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with β hβ hβ1
  have hβ0 : 0 < β := by linarith
  have hmul : β ^ (2 / 5 : ℝ) * β ^ (3 / 5 : ℝ) = β := by
    rw [← Real.rpow_add hβ0]; norm_num
  have hp : 0 ≤ β ^ (2 / 5 : ℝ) := Real.rpow_nonneg hβ0.le _
  calc k * β ^ (2 / 5 : ℝ) / 4 * C₁ = (k * C₁) * β ^ (2 / 5 : ℝ) / 4 := by ring
    _ ≤ |k * C₁| * β ^ (2 / 5 : ℝ) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp) (by norm_num)
    _ ≤ (β ^ (3 / 5 : ℝ) / 2) * β ^ (2 / 5 : ℝ) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp) (by norm_num)
    _ = (β ^ (2 / 5 : ℝ) * β ^ (3 / 5 : ℝ)) / 8 := by ring
    _ = β / 8 := by rw [hmul]

/-- **The analytic inputs of the quenched clauses from the two closed statements.** PROVEN UNDER
FURTHER ASSUMPTIONS: `hE` (the unconditional properties of the enlargement), `hroot`
(`InterfaceRootedBudgetStatement`) and `hwit` (`InterfaceWitnessAlternativeStatement`); the budget
input of every instance is `interfaceMarkedBudgetInput_of_rootBound` with the constants `C, c` of that
theorem, `b = 2ζ + 2η → 0`, and the witness part is `hwit` verbatim; the `thin` predicate of the
existential is `interfaceThinGroup β`. -/
theorem interfaceQuenchedAnalyticInputs_of_rooted_witness {Wfam : InterfaceSixClassFamily}
    {enlarge : InterfaceSixClassEnlargement} (hE : InterfaceEnlargementPropsAll enlarge)
    (hroot : InterfaceRootedBudgetStatement enlarge)
    (hwit : InterfaceWitnessAlternativeStatement Wfam enlarge) :
    InterfaceQuenchedAnalyticInputs Wfam enlarge := by
  intro C₀ U K hK
  obtain ⟨C, c, β₁, hC, hc, hbud⟩ := interfaceMarkedBudgetInput_of_rootBound U
  obtain ⟨C₁, cw, cs, β₂, hcw, hcs, hβ₂, hwβ⟩ := hwit U K hK
  obtain ⟨k, ζ, η, β₃, hk, hζ, hη, hrβ⟩ := hroot U K hK C c hC hc
  obtain ⟨β₄, hβ₄⟩ := eventually_atTop.mp (interfaceMarkEnhancement_eventually k C₁)
  have hb : Tendsto (fun β => 2 * ζ β + 2 * η β) atTop (𝓝 0) := by
    simpa using (hζ.const_mul 2).add (hη.const_mul 2)
  refine ⟨k, fun β => 2 * ζ β + 2 * η β, C₁, cw, cs, max (max β₁ β₂) (max β₃ β₄), hk, hb, hcw,
    hcs, lt_max_of_lt_left (lt_max_of_lt_right hβ₂), ?_⟩
  intro β hβ
  have h1 : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have h2 : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have h3 : β₃ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have h4 : β₄ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  obtain ⟨hζβ, n₁, hrn⟩ := hrβ β h3
  obtain ⟨n₂, hwn⟩ := hwβ β h2
  refine ⟨max n₁ n₂, ?_⟩
  intro n Θ₁ Θ₂ hn hKs hn3 M
  have hn₁ : n₁ ≤ (n : ℕ) := (le_max_left _ _).trans hn
  have hn₂ : n₂ ≤ (n : ℕ) := (le_max_right _ _).trans hn
  refine ⟨interfaceThinGroup β (enlarge U β M), ?_, ?_⟩
  · exact hbud β h1 hn3 M (enlarge U β M) (hE U β M) _ k (fun β => 2 * ζ β + 2 * η β) C₁ (ζ β)
      (η β) (hβ₄ β h4) hζβ rfl (hrn n Θ₁ Θ₂ hn₁ hKs M)
  · intro r hr A
    exact hwn n Θ₁ Θ₂ hn₂ hKs hn3 M r hr A

/-- **The quenched clauses (1), (2) of `prop:interface-perturbed-conditional-locality` from the two
closed analytic statements.** PROVEN UNDER FURTHER ASSUMPTIONS: `hE`, `hroot`, `hwit` (none is proved here). New declaration; `interfaceQuenchedLocality_of_budget_witness` (free `thin`)
stays as the helper it was. -/
theorem interfaceQuenchedLocality_of_rooted_witness {Wfam : InterfaceSixClassFamily}
    {enlarge : InterfaceSixClassEnlargement} (hE : InterfaceEnlargementPropsAll enlarge)
    (hroot : InterfaceRootedBudgetStatement enlarge)
    (hwit : InterfaceWitnessAlternativeStatement Wfam enlarge) :
    InterfaceQuenchedLocalityStatement Wfam enlarge :=
  interfaceQuenchedLocality_of_budget_witness hE
    (interfaceQuenchedAnalyticInputs_of_rooted_witness hE hroot hwit)

/-- **The full perturbed conditional locality (all four clauses) from the two closed analytic
statements and the witness tail.** PROVEN UNDER FURTHER ASSUMPTIONS: `hE`, `hroot`, `hwit`, `ht`. -/
theorem interfaceConditionalLocality_of_rooted_witness_tail {Wfam : InterfaceSixClassFamily}
    {enlarge : InterfaceSixClassEnlargement} (hE : InterfaceEnlargementPropsAll enlarge)
    (hroot : InterfaceRootedBudgetStatement enlarge)
    (hwit : InterfaceWitnessAlternativeStatement Wfam enlarge)
    (ht : InterfaceInteractingWitnessTail Wfam) :
    InterfaceConditionalLocalityStatement Wfam enlarge :=
  interfaceConditionalLocality_of_quenched_and_witnessTail Wfam enlarge
    (interfaceQuenchedLocality_of_rooted_witness hE hroot hwit) ht

end

end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfaceRootedBudgetStatement`, `InterfaceWitnessAlternativeStatement`

Sources: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (enhanced a priori bound `eq:interface-perturbed-marked-two-copy-budget`: the
`thin` envelope `e^{-A_β |P|}`, `A_β = c β^{2/5}`, the `fat` envelope `e^{o(1)|P|}` with rooted entropy
`o(1)`, group enhancement `e^{-ζ_β |P|}`, `A_β C₁/4 < c₀β/2`), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the witness alternative:
`Q < δ m` forces a `fat` group, the six-class verification of `prop:sos-conditional-locality`, `m ≥ c R diam U
≥ c R r`, hence `B_x^U(c R r)`).
`InterfaceRootedBudgetStatement enlarge` (a Prop): `U` (with `C₀`), compact positive slope range `K`,
shift constants `C, c > 0`, then `k > 0`, rates `ζ, η → 0`, `β₀`; `β ≥ β₀` gives `0 ≤ ζ β` and `n₀`; every
torus with `n ≥ n₀`, slopes in `K`, every tiling `M`: `InterfaceRootedGroupActivityBound U M (enlarge U β M)
(interfaceThinGroup β _) β (k β^{2/5}/4) (2 C e^{-cβ}) (ζ β) (η β)`. The three free objects of the old
standalone Prop are fixed: `thin := interfaceThinGroup β` (= `interfacePerturbedGeometricGroupIsThin β
(2 * historyBudget β)`, §4 [`sec:model-grassmann`]), enhancement `a = k β^{2/5}/4`, shift `γ = 2 C e^{-cβ}` for every
`C, c > 0` (the shift is `o(1)`, so the statement holds for each choice in the source's argument:
"replacing `β` with `β - C ε_β`", §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; `ε_β = ‖U‖ e^{-c‖U‖β}`); `ζ ≥ 0`.
`InterfaceWitnessAlternativeStatement Wfam enlarge` (a Prop): `U`, `K`, then `C₁` (the mark footprint
constant of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: a mark footprint has at most `C₁ m_X` tiles), `c_w, c_* > 0`, `β₀`; `β ≥ β₀` gives `n₀`;
every torus, `3 ≤ n`, tiling `M`, `r ≤ c_* n`, finite `A`: `InterfaceMarkedWitnessInput U hn M (enlarge U β M)
(interfaceMarkFootprint ..) (interfaceThinGroup β _) A r (interfaceQuenchedBadEvent Wfam U c_w β M r) C₁ β`
(ball radius `R := r`; `bad x = B_x^U(⌈c_w R r⌉)` of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] on the edges of `M`, `R = historyRadius
β`). The family `Wfam` (`𝒲_n^U`, §4 [`sec:model-grassmann`]) and the enlargement appear exactly where the source has them;
the instantiations are the `@interfaceSixClassFamily` and `interfaceWitnessEnlargementFn`
(`InterfaceWitnessEnlargement.lean`), and then `hE: InterfaceEnlargementPropsAll interfaceWitnessEnlargementFn`
is `fun U β M => ⟨fun B => interfaceWitnessEnlargement_cover U β M B,
fun B => interfaceWitnessEnlargement_subset_reference U β M B,
fun B => interfaceWitnessEnlargement_connected U β M B⟩` (the `cover`/`conn` fields differ from the types
only by unfolding `interfaceExpandedComponentPattern = mixedFamilyPattern interfacePerturbedExpandedPattern`;
this instantiation is not compiled here). Without the instantiation the two Props are
schemas in the sense (a degenerate enlargement makes them trivially true or false), and no
conclusion may be drawn from `∃ Wfam enlarge, ...`. Neither is proved.
-/
