-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceCompleteCovarianceBound

/-! # The quenched clauses of the conditional locality of the perturbed interface histories

Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]: for
`r ≤ c_* n` the complete perturbed interface conditional history satisfies
`‖L(R_A | φ) - K^U_{A,r}(φ)‖_TV ≤ C|A| e^{-c β^{3/10} r} + C Σ_{x∈A} 1_{B_x^U(c R r)}`
(`eq:interface-perturbed-conditional-locality`, Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]), and conditional covariances of
bounded observables of the groups on sets `A`, `A'` at distance at least `r` have the same bound
multiplied by `C ‖F‖_∞ ‖G‖_∞` (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). This module states these two quenched clauses as a
Prop on the defined objects of the formalization, with the witness family `𝒲_n^U` (§4 [`sec:model-grassmann`])
and the witness enlargement (§4 [`sec:model-grassmann`]) as the only parameters, exactly where the source has them
(they are the RG side's, and the Prop is not claimed for a free instance), and
derives them from the proved connection step.

PROVEN UNDER FURTHER ASSUMPTIONS: `interfaceQuenchedLocality_of_budget_witness` takes the unconditional
properties `InterfaceEnlargementPropsAll enlarge` of the enlargement (clauses (i), (iv) and the
reference-face clause of the specification, which hold unconditionally for the concrete
enlargement; clause (iii) is not used in this step) and the two analytic inputs of the
connecting-union estimate for the concrete groups and marks, `InterfaceQuenchedAnalyticInputs`
(the enhanced a priori budget of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] and the witness alternative of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`],
with the bad event `B_x^U(⌈c_w R r⌉)` of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]); everything else (the geometric fields of
the connection bundle, the marked switching, the exhaustion of the truncations, the connecting-union
estimate) is proved.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

/-- **The quenched clauses (1), (2) of `prop:interface-perturbed-conditional-locality`** (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]), for a witness family `𝒲_n^U` and a witness enlargement. For every admissible
perturbation `U` and compact positive slope range `K`: constants `C, c, c_w, c_* > 0` and a threshold
`β₀`; for `β ≥ β₀` a threshold `n₀`; for tori with `n ≥ n₀` and slopes in `K`, radii `r ≤ c_* n` and
finite observation sets `A`:
(1) for every tiling `M` and ball center `o` with `A ⊆ B(o, r/2)`, the event total variation between
`L(R_A | φ_M)` (`interfaceCompleteMeasure`) and the restricted kernel `K^U_{A,r}(φ_M)`
(`interfaceRestrictedMeasure`) is at most `C|A| e^{-cβ^{3/10} r} + C Σ_{x∈A} 1_{B_x^U(⌈c_w R r⌉)}`;
(2) for every tiling `M` and `A'` at flat distance at least `r` from `A` and observables `F`, `G`
bounded by `u`, `v`, the conditional covariance `interfaceCompleteCovariance` is at most the same
bound times `u v`. -/
def InterfaceQuenchedLocalityStatement (Wfam : InterfaceSixClassFamily)
    (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c cw cstar β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < cw ∧ 0 < cstar ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (r : ℕ), (r : ℝ) ≤ cstar * (n : ℝ) →
        ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
          (∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (o : FlatDiagonalTorus n Θ₁ Θ₂),
            A ⊆ sosTriangleBall n Θ₁ Θ₂ o ((r : ℝ) / 2) →
            interfaceEventTV (interfaceCompleteMeasure U β hn M (enlarge U β M) A)
                (interfaceRestrictedMeasure U β hn M (enlarge U β M) o r A) ≤
              ENNReal.ofReal (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
                C * interfaceLocalityReferenceError (Wfam U) cw β A r M)) ∧
          (∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
            (A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            SosTriangleSetsSeparated A A' r →
            ∀ (F G : InterfaceObservationOf M → ℝ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
            (∀ S, |F S| ≤ u) → (∀ S, |G S| ≤ v) →
            |interfaceCompleteCovariance U β hn M (enlarge U β M) A A' F G| ≤
              (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
                C * interfaceLocalityReferenceError (Wfam U) cw β A r M) * u * v)

/-- **The two analytic inputs of the connecting-union estimate, for the concrete groups and marks**
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), in the form in which the quenched clauses consume them. For
every admissible `U` and compact positive slope range `K`: a mark-budget enhancement `k > 0`, a
function `b → 0`, a footprint constant `C₁`, the witness constant `c_w > 0` and the radius constant
`c_* > 0`, and a threshold `β₀`; for `β ≥ β₀` a threshold `n₀`; for every torus with `n ≥ n₀` and slopes in
`K` and every tiling `M` a `thin` predicate on groups such that
(budget) the enhanced a priori bound `eq:interface-perturbed-marked-two-copy-budget` holds
(`InterfaceMarkedBudgetInput`; the rooted shifted activity bound `InterfaceRootedGroupActivityBound`
reduces it, `interfaceMarkedBudgetInput_of_rootBound`) and
(witness) for every radius `r ≤ c_* n` and every observation set `A` the witness alternative holds
with the bad event `B_x^U(⌈c_w R r⌉)` of the statement (`InterfaceMarkedWitnessInput`, the six-class
verification of `prop:sos-conditional-locality` for the concrete `𝒲_n^U`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
NOT proved: both are RG-side outputs. -/
def InterfaceQuenchedAnalyticInputs (Wfam : InterfaceSixClassFamily)
    (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ (k : ℝ) (b : ℝ → ℝ) (C₁ cw cstar β₀ : ℝ), 0 < k ∧ Tendsto b atTop (𝓝 0) ∧ 0 < cw ∧
      0 < cstar ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
          ∃ thin : Finset (Finset (InterfaceAtomOf M)) → Prop,
            InterfaceMarkedBudgetInput U hn M (enlarge U β M) thin k b C₁ β ∧
            ∀ (r : ℕ), (r : ℝ) ≤ cstar * (n : ℝ) →
              ∀ A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
                InterfaceMarkedWitnessInput U hn M (enlarge U β M)
                  (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M)) thin A
                  (r : ℝ)
                  (fun x => interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x
                    ⌈cw * historyRadius β * (r : ℝ)⌉₊
                    (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) C₁ β

/-- The reference error term is the sum of the indicators of the bad events (`referenceIndicator`
of the connecting-union estimate against `interfaceIndicator` of the statement). -/
theorem interfaceLocalityReferenceError_eq_sum {n Θ₁ Θ₂ : ℕ+} (Wfam : InterfaceWitnessFamily)
    (cw β : ℝ) (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    interfaceLocalityReferenceError Wfam cw β A r M =
      ∑ x ∈ A, referenceIndicator (interfaceWitnessEvent Wfam β n Θ₁ Θ₂ x
        ⌈cw * historyRadius β * r⌉₊ (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) :=
  Finset.sum_congr rfl fun x _ => by simp [interfaceIndicator, referenceIndicator]

/-- **The quenched clauses from the connection step.** PROVEN UNDER FURTHER ASSUMPTIONS: the
unconditional properties `hE` of the witness enlargement (clauses (i), (iv) and the
reference-face clause) and the two analytic inputs
`hin` of the connecting-union estimate (`InterfaceQuenchedAnalyticInputs`, NOT proved). The constants
are `C = max(C_TV, 2C_cov, 1, 2)` and `c = min(c_TV, c_cov)/16`, where `C_TV, c_TV` and `C_cov, c_cov` are
those of `interfaceEventTV_complete_restricted_le_of_budget_witness` and
`interfaceCompleteCovariance_le_of_budget_witness`; the radius is the ball radius, `c_w` and `c_*` are
those of the inputs. -/
theorem interfaceQuenchedLocality_of_budget_witness {Wfam : InterfaceSixClassFamily}
    {enlarge : InterfaceSixClassEnlargement} (hE : InterfaceEnlargementPropsAll enlarge)
    (hin : InterfaceQuenchedAnalyticInputs Wfam enlarge) :
    InterfaceQuenchedLocalityStatement Wfam enlarge := by
  intro C₀ U K hK
  obtain ⟨k, b, C₁, cw, cs, β₁, hk, hb, hcw, hcs, hβ₁, hinβ⟩ := hin U K hK
  obtain ⟨C₁', c₁, hC₁, hc₁, htv⟩ :=
    interfaceEventTV_complete_restricted_le_of_budget_witness (enlarge := enlarge)
      U k hk b hb C₁
  obtain ⟨C₂, c₂, hC₂, hc₂, hcov⟩ :=
    interfaceCompleteCovariance_le_of_budget_witness (enlarge := enlarge)
      U k hk b hb C₁
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp (htv.and hcov)
  let Cf : ℝ := max (max C₁' (2 * C₂)) 2
  let cf : ℝ := min c₁ c₂ / 16
  have hCf2 : 2 ≤ Cf := le_max_right _ _
  have hCf1 : C₁' ≤ Cf := (le_max_left _ _).trans (le_max_left _ _)
  have hCf3 : 2 * C₂ ≤ Cf := (le_max_right _ _).trans (le_max_left _ _)
  have hCfpos : 0 < Cf := lt_of_lt_of_le two_pos hCf2
  have hcfpos : 0 < cf := div_pos (lt_min hc₁ hc₂) (by norm_num)
  refine ⟨Cf, cf, cw, cs, max β₁ β₂, hCfpos, hcfpos, hcw, hcs, lt_max_of_lt_left hβ₁, ?_⟩
  intro β hβ
  have hββ₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hββ₂ : β₂ ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨n₀, hn₀⟩ := hinβ β hββ₁
  obtain ⟨htvβ, hcovβ⟩ := hβ₂ β hββ₂
  refine ⟨n₀, ?_⟩
  intro n Θ₁ Θ₂ hn hKs hn3 r hr A
  have hSpec : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) (enlarge U β M) := fun M => hE U β M
  have hn₀' : n₀ ≤ (n : ℕ) := hn
  have hβ0 : 0 ≤ β := (lt_of_lt_of_le hβ₁ hββ₁).le
  have hx : 0 ≤ β ^ (3 / 10 : ℝ) * r :=
    mul_nonneg (Real.rpow_nonneg hβ0 _) (Nat.cast_nonneg _)
  have hexp : ∀ c' : ℝ, cf ≤ c' / 16 →
      Real.exp (-(c' / 16) * β ^ (3 / 10 : ℝ) * r) ≤ Real.exp (-cf * Real.rpow β (3 / 10) * r) := by
    intro c' hc'
    apply Real.exp_le_exp.mpr
    show -(c' / 16) * β ^ (3 / 10 : ℝ) * r ≤ -cf * β ^ (3 / 10 : ℝ) * r
    nlinarith [mul_le_mul_of_nonneg_right hc' hx]
  have hcf1 : cf ≤ c₁ / 16 := by
    show min c₁ c₂ / 16 ≤ c₁ / 16
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hcf2 : cf ≤ c₂ / 16 := by
    show min c₁ c₂ / 16 ≤ c₂ / 16
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have herr0 : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      0 ≤ interfaceLocalityReferenceError (Wfam U) cw β A r M := fun M =>
    interfaceLocalityReferenceError_nonneg (Wfam U) cw β A r M
  have hAc : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · -- clause (1): total variation
    intro M o hA
    obtain ⟨thin, hbud, hwit⟩ := hn₀ n Θ₁ Θ₂ hn₀' hKs hn3 M
    have key := htvβ hn3 M thin A o (r : ℝ)
      (fun x => interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * (r : ℝ)⌉₊
        (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) hA (hSpec M) hbud (hwit r hr A)
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [interfaceLocalityReferenceError_eq_sum]
    have h1 : C₁' * A.card * Real.exp (-(c₁ / 16) * β ^ (3 / 10 : ℝ) * r) ≤
        Cf * A.card * Real.exp (-cf * Real.rpow β (3 / 10) * r) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hCf1 hAc) (hexp c₁ hcf1) (Real.exp_nonneg _)
        (mul_nonneg hCfpos.le hAc)
    have h2 : (1 : ℝ) * ∑ x ∈ A, referenceIndicator
        (interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * (r : ℝ)⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) ≤
        Cf * ∑ x ∈ A, referenceIndicator
        (interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * (r : ℝ)⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) := by
      refine mul_le_mul (by linarith) le_rfl (Finset.sum_nonneg fun x _ => ?_) hCfpos.le
      unfold referenceIndicator
      split_ifs <;> norm_num
    linarith
  · -- clause (2): covariance
    intro M A' hsep F G u v hu hv hF hG
    obtain ⟨thin, hbud, hwit⟩ := hn₀ n Θ₁ Θ₂ hn₀' hKs hn3 M
    have key := hcovβ hn3 M thin A A' (r : ℝ)
      (fun x => interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * (r : ℝ)⌉₊
        (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) F G u v hu hv hF hG hsep (hSpec M) hbud
      (hwit r hr A)
    refine key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hu) hv)
    rw [interfaceLocalityReferenceError_eq_sum]
    have h1 : 2 * C₂ * A.card * Real.exp (-(c₂ / 16) * β ^ (3 / 10 : ℝ) * r) ≤
        Cf * A.card * Real.exp (-cf * Real.rpow β (3 / 10) * r) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hCf3 hAc) (hexp c₂ hcf2) (Real.exp_nonneg _)
        (mul_nonneg hCfpos.le hAc)
    have h2 : 2 * ∑ x ∈ A, referenceIndicator
        (interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * (r : ℝ)⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) ≤
        Cf * ∑ x ∈ A, referenceIndicator
        (interfaceWitnessEvent (Wfam U) β n Θ₁ Θ₂ x ⌈cw * historyRadius β * (r : ℝ)⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))) :=
      mul_le_mul hCf2 le_rfl (Finset.sum_nonneg fun x _ => by
        unfold referenceIndicator
        split_ifs <;> norm_num) hCfpos.le
    linarith

end

end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfaceQuenchedLocalityStatement` and `interfaceQuenchedLocality_of_budget_witness`

Source: Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]: `eq:interface-perturbed-conditional-locality`
(Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]) and the covariance sentence (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). The annealed display (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) is
`InterfaceConditionalLocalityStatement` (file `InterfaceConditionalLocality`).
`InterfaceQuenchedLocalityStatement Wfam enlarge` (a Prop, not a theorem): quantifier order `U`
(admissible perturbation, with `C₀`), compact positive slope range `K`, constants
`C, c, c_w, c_*, β₀ > 0`, `β ≥ β₀`, `n₀`, torus with `n ≥ n₀`, slopes in `K`, `3 ≤ n`, radius
`r ∈ ℕ` with `r ≤ c_* n`, finite `A`; clause (1): every `M`, `o` with `A ⊆ B(o, r/2)`: event TV of
`interfaceCompleteMeasure` and `interfaceRestrictedMeasure` (window `B(o, r)`) at most
`C|A| e^{-cβ^{3/10} r} + C Σ_{x∈A} 1_{B_x^U(⌈c_w R r⌉)}` (`R = historyRadius β`); clause (2): every `M`,
every `A'` at flat distance at least `r`, observables bounded by `u`, `v`: the conditional covariance is at
most the same bound times `u v`. The family `Wfam U` (`𝒲_n^U`) and the enlargement `enlarge U β M` appear
exactly where the source has them (§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) and are PARAMETERS: until the RG side 
supplies the concrete family and enlargement the Prop is a schema, and nothing may be
concluded from `∃ Wfam enlarge, ...`. No premise is added to the statement.
`InterfaceQuenchedAnalyticInputs Wfam enlarge`: the two analytic inputs of the connecting-union
estimate for the concrete groups and marks (budget `eq:interface-perturbed-marked-two-copy-budget`,
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; witness alternative, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], with the bad event `B_x^U(⌈c_w R r⌉)` and ball radius
`r`), with a free `thin` predicate chosen per tiling, existential constants `k, b, C₁, c_w, c_*, β₀` and
`n₀`. NOT proved: RG side; the budget reduces to `InterfaceRootedGroupActivityBound`
(`interfaceMarkedBudgetInput_of_rootBound`).
`interfaceQuenchedLocality_of_budget_witness` (PROVEN UNDER FURTHER ASSUMPTIONS: `hE`, `hin`): the
Prop for the same `Wfam`, `enlarge`. Constants: `C = max(C_TV, 2 C_cov, 2)`, `c = min(c_TV, c_cov)/16`; `c_w`,
`c_*`, `β₀ ∨ β_TV ∨ β_cov` and `n₀` from `hin`.
-/
