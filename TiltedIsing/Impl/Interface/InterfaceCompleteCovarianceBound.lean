-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedCovarianceLimits
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsAssembly
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionCountability

/-! # Quenched covariance of the complete perturbed interface history law

The covariance bound of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] and the
corresponding step of its proof (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]):
for two full copies, swap all components meeting `A` unless one also meets `A'`; off the connection
event `(F₁ - F₂)(G₁ - G₂)` changes sign with unchanged weight, so only the connection event
contributes to `cov(F, G) = ½ E[(F₁ - F₂)(G₁ - G₂)]`, whose union has diameter at least `r`, and the
same enumeration bounds it. This file assembles that step, the covariance analogue of
`interfaceEventTV_complete_restricted_le_of_budget_witness`:

* the means of bounded observables under `interfaceCompleteHistoryMeasure` are the ratios of
  history sums (`interfaceCompleteHistoryMeasure_integral`);
* the covariance `interfaceCompleteCovariance` is at most `2uv` times the eventual covariance
  connection mass of the finite cutoffs (`interfaceCompleteCovariance_le_of_covarianceMass`, from
  `interfaceMarkedLaws_covariance_le`);
* that mass is at most `C|A| exp(-(c/16) β^{3/10} r) + Σ_{x ∈ A} 1_{bad x}` by the connecting-union
  estimate (`interfaceMarkedCovarianceMass_le_of_connection`), uniformly in the cutoff;
* the seven geometric inputs are the proved fields of the connection bundle, and the two analytic
  inputs are the same named hypotheses as for the total variation step
  (`interfaceCompleteCovariance_le_of_budget_witness`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical symmDiff ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Means

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- **Means under the complete history law.** For `β` at least the threshold of `U` and bounded `ψ`,
the mean of `ψ` under `interfaceCompleteHistoryMeasure` is the ratio of the real history sums
`Σ w ψ / Σ w` with `w = exp(-β E(X) + U(I_X) - U(φ))`. -/
theorem interfaceCompleteHistoryMeasure_integral (hβ : U.threshold ≤ β)
    (hbudget : interfaceUnweightedHistorySum
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)) ≠ ∞)
    (ψ : InterfaceHistoryOf M → ℝ) (K : ℝ) (hψ : ∀ X, |ψ X| ≤ K) :
    ∫ X, ψ X ∂(interfaceCompleteHistoryMeasure U β hn M) =
      (∑' X : InterfaceHistoryOf M,
          interfaceHistoryRealWeight U hn M.1 M.2 β (fun _ => True) X * ψ X) /
        ∑' X : InterfaceHistoryOf M,
          interfaceHistoryRealWeight U hn M.1 M.2 β (fun _ => True) X := by
  classical
  haveI : DiscreteMeasurableSpace (InterfaceHistoryOf M) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hfin := interfaceCompleteWeight_tsum_ne_top U β hn M hβ hbudget (fun _ => True)
  have hw : ∀ X : InterfaceHistoryOf M,
      interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X ≠ ∞ := fun X =>
    ne_top_of_le_ne_top hfin (ENNReal.le_tsum X)
  have hwr : ∀ X : InterfaceHistoryOf M,
      (interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X).toReal =
        interfaceHistoryRealWeight U hn M.1 M.2 β (fun _ => True) X := fun X =>
    interfacePerturbedCompleteHistoryWeight_toReal U hn M.1 M.2 β _ X
  have hsum : Summable (fun X : InterfaceHistoryOf M =>
      interfaceHistoryRealWeight U hn M.1 M.2 β (fun _ => True) X) := by
    have := ENNReal.summable_toReal hfin
    simpa only [hwr] using this
  have hK : 0 ≤ K := by
    obtain ⟨X₀, -⟩ := interfaceHistory_exists_inWindow (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) (fun _ => ∅) (fun _ => True)
    exact (abs_nonneg _).trans (hψ X₀)
  haveI : Countable (InterfaceHistoryOf M) :=
    interfacePerturbedCompleteHistory_countable (hφ := sosPhysicalImageReference_monotone M)
  unfold interfaceCompleteHistoryMeasure
  rw [integral_smul_measure]
  have hint : ∫ X, ψ X ∂(Measure.sum fun X => interfacePerturbedCompleteHistoryWeight U β hn M.1
      M.2 (fun _ => True) X • Measure.dirac X) =
      ∑' X, interfaceHistoryRealWeight U hn M.1 M.2 β (fun _ => True) X * ψ X := by
    rw [integral_sum_dirac_eq_tsum hw]
    · refine tsum_congr fun X => ?_
      rw [hwr X, smul_eq_mul]
    · refine Summable.of_nonneg_of_le (fun X => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
        (fun X => ?_) (hsum.mul_left K)
      rw [hwr X, Real.norm_eq_abs, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hψ X)
        (interfaceHistoryRealWeight_pos U hn M.1 M.2 β _ X).le
  rw [hint, smul_eq_mul, ENNReal.toReal_inv, ENNReal.tsum_toReal_eq hw, div_eq_inv_mul]
  congr 3
  funext X
  exact hwr X

/-- **The covariance of the complete law is at most `2uv` times the covariance connection mass of the
finite cutoffs** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), at the level of `interfaceCompleteCovariance`. PROVEN UNDER
FURTHER ASSUMPTIONS: `hmass`, the eventual bound of the covariance connection mass of the finite
cutoffs (proved from the connecting-union estimate in
`interfaceMarkedCovarianceMass_le_of_connection` under the connection bundle), `hbudget`
(discharged for large `β` by `interfaceUnweightedShiftedSum_ne_top`) and `hcover` (part (i) of
`InterfaceWitnessEnlargementSpec`). -/
theorem interfaceCompleteCovariance_le_of_covarianceMass (hβ : U.threshold ≤ β)
    (hbudget : interfaceUnweightedHistorySum
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      (β - U.normC * Real.exp (-U.normc * β))
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)) ≠ ∞)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enl B)
    (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (F G : InterfaceObservationOf M → ℝ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hF : ∀ S, |F S| ≤ u) (hG : ∀ S, |G S| ≤ v) (bound : ℝ)
    (hmass : ∀ᶠ j in (atTop : Filter (Finset (Finset (Finset (InterfaceAtomOf M))) ×
        Finset (U.family.Label (interfacePhysicalContactWorld U hn M.1)))),
      interfaceMarkedCovarianceMass U hn M.1 M.2 β enl (interfacePerturbedWindowVisible A)
        (interfacePerturbedWindowVisible A')
        ((j.1.filter (interfaceGenuineGroup enl)).filter (fun _ => True))
        (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1)
          (fun _ => True) j.2) ≤ bound) :
    |interfaceCompleteCovariance U β hn M enl A A' F G| ≤ (2 * u * v) * bound := by
  classical
  unfold interfaceCompleteCovariance
  dsimp only
  have hFX : ∀ X : InterfaceHistoryOf M,
      |F (interfacePerturbedCompleteObservation enl (interfacePerturbedWindowVisible A) X)| ≤ u :=
    fun X => hF _
  have hGX : ∀ X : InterfaceHistoryOf M,
      |G (interfacePerturbedCompleteObservation enl (interfacePerturbedWindowVisible A') X)| ≤ v :=
    fun X => hG _
  have hFGX : ∀ X : InterfaceHistoryOf M,
      |F (interfacePerturbedCompleteObservation enl (interfacePerturbedWindowVisible A) X) *
        G (interfacePerturbedCompleteObservation enl (interfacePerturbedWindowVisible A') X)| ≤
        u * v := fun X => by
    rw [abs_mul]
    exact mul_le_mul (hF _) (hG _) (abs_nonneg _) hu
  rw [interfaceCompleteHistoryMeasure_integral U β hn M hβ hbudget _ (u * v) hFGX,
    interfaceCompleteHistoryMeasure_integral U β hn M hβ hbudget _ u hFX,
    interfaceCompleteHistoryMeasure_integral U β hn M hβ hbudget _ v hGX]
  have hww : ∀ X : InterfaceHistoryOf M,
      interfaceHistoryRealWeight U hn M.1 M.2 β (fun _ => True) X =
        interfaceWindowWeight U hn M.1 M.2 β enl (fun _ => True) (fun _ => True) X := by
    intro X
    unfold interfaceWindowWeight
    simp
  simp only [hww]
  exact interfaceMarkedLaws_covariance_le U hn M.1 M.2 β hβ hbudget enl hcover
    (interfacePerturbedWindowVisible A) (interfacePerturbedWindowVisible A') F G u v hu hv hF hG
    bound hmass

end Means

section Connection

/-- **The covariance connection mass of every finite cutoff, from the connecting-union estimate**
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] with §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). PROVEN UNDER FURTHER ASSUMPTIONS (the connection bundle
`InterfaceMarkedConnectionInputs`, whose seven geometric fields are proved for the concrete window in
`interfaceMarkedConnectionInputs_of_budget_witness` and whose two analytic fields `budget`, `witness`
are named hypotheses): for `β` large, every cutoff (finite list of groups of the history carrier and
finite list of labels) has covariance connection mass at most
`C|A| exp(-(c/16) β^{3/10} R) + Σ_{x∈A} 1_{bad x}` for observation sets `A`, `A'` at flat distance at
least `R`, with `C, c` depending only on `U, k, b`. -/
theorem interfaceMarkedCovarianceMass_le_of_connection {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (k : ℝ) (hk : 0 < k) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (C₁ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (keep₂ : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
        (mfoot : U.family.Label (interfacePhysicalContactWorld U hn M.1) →
          Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
        (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (o : FlatDiagonalTorus n Θ₁ Θ₂) (R : ℝ)
        (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop),
      SosTriangleSetsSeparated A A' R →
      InterfaceMarkedConnectionInputs U hn M enl W keep₂ mfoot thin A o R bad k b C₁ β →
      ∀ (G : Finset (Finset (Finset (InterfaceAtomOf M))))
        (J : Finset (U.family.Label (interfacePhysicalContactWorld U hn M.1))),
        interfaceMarkedCovarianceMass U hn M.1 M.2 β enl (interfacePerturbedWindowVisible A)
          (interfacePerturbedWindowVisible A')
          ((G.filter (interfaceGenuineGroup enl)).filter (fun _ => True))
          (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1)
            (fun _ => True) J) ≤
          C * A.card * Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * R) +
            ∑ x ∈ A, referenceIndicator (bad x) := by
  obtain ⟨C, c, hC, hc, hgen⟩ := interfacePerturbedCovarianceMass_le_of_connection.{0} U k hk b hb C₁
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hgen] with β hβ
  intro n Θ₁ Θ₂ hn M enl W keep₂ mfoot thin A A' o R bad hsep hin G J
  obtain ⟨hgc, hmc, hcd, hogm, -, -, hchange, hbud, hwit⟩ := hin
  let G₁ := (G.filter (interfaceGenuineGroup enl)).filter (fun _ => True)
  let J₁ := interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M.1)
    (fun _ => True) J
  have hgen₁ : ∀ g ∈ G₁, interfaceGenuineGroup enl g := fun g hg' =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hg').1).2
  have hG₂ : G₁ ⊆ G₁ := subset_rfl
  have hJ₂ : J₁ ⊆ J₁ := subset_rfl
  haveI h₁ := interfacePerturbedMarkedState_finite U.family (interfacePhysicalContactWorld U hn M.1)
    (fun g g' : Finset (Finset (InterfaceAtomOf M)) =>
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g')) G₁ J₁
  letI : Fintype (InterfacePerturbedMarkedState U.family (interfacePhysicalContactWorld U hn M.1)
    (fun g g' : Finset (Finset (InterfaceAtomOf M)) =>
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g')) G₁ J₁) := Fintype.ofFinite _
  have hobsA : ∀ (T : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
      (g : Finset (Finset (InterfaceAtomOf M))),
      interfacePerturbedWindowVisible T (mixedFamilyPattern enl g) →
        ∃ y ∈ interfaceFaceFootprint (mixedFamilyPattern enl g), y ∈ T := by
    intro T g ⟨q, hq, t, ht, htA⟩
    exact ⟨t, mem_interfaceFaceFootprint.mpr ⟨q, hq, ht⟩, htA⟩
  have key := hβ n Θ₁ Θ₂ (interfacePhysicalContactWorld U hn M.1)
    (fun g g' : Finset (Finset (InterfaceAtomOf M)) =>
      Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl g'))
    (interfaceGroupContactChange' U hn M.1 M.2)
    (interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M))
    interfacePerturbedGroupEnergy
    (fun g => interfacePerturbedWindowVisible A (mixedFamilyPattern enl g))
    (fun g => interfacePerturbedWindowVisible A' (mixedFamilyPattern enl g))
    G₁ J₁ (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g)) mfoot thin A A' R bad hsep
    (fun g hg' => hgc g (hgen₁ g hg')) (fun x _ => hmc x)
    (fun g hg' h hh' => hcd g (hgen₁ g hg') h (hgen₁ h hh'))
    (fun g _ h _ hnc => interfaceFaceFootprint_overlap hnc)
    (fun g hg' x _ hp => hogm g (hgen₁ g hg') x hp)
    (fun g _ hv => hobsA A g hv) (fun g _ hv => hobsA A' g hv)
    (fun g hg' => hchange g (hgen₁ g hg'))
    (fun V hV => hbud G₁ G₁ J₁ J₁ hgen₁ hG₂ hJ₂ V hV)
    (fun x hx ξ hv hxU hU hd hQ => hwit G₁ G₁ J₁ J₁ hgen₁ hG₂ hJ₂ x hx ξ hv hxU hU hd hQ)
  exact key

end Connection

section Assembly

/-- **The covariance clause of the quenched conditional locality, with the geometric inputs
discharged** (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). PROVEN UNDER FURTHER ASSUMPTIONS: `hE` (the
unconditional properties of the witness enlargement), `hbud` (`InterfaceMarkedBudgetInput`)
and `hwit` (`InterfaceMarkedWitnessInput`, whose radius is the separation radius `R`). For `β` large and
every torus, tiling `M`, observation sets `A`, `A'` at flat distance at least `R` and observables
`F`, `G` of the complete groups seen from `A` and `A'` bounded by `u`, `v`: the covariance
`interfaceCompleteCovariance` is at most `(2C|A| exp(-(c/16) β^{3/10} R) + 2 Σ_{x∈A} 1_{bad x}) u v`.
The covariance counterpart of `interfaceEventTV_complete_restricted_le_of_budget_witness`. -/
theorem interfaceCompleteCovariance_le_of_budget_witness {C₀ : ℕ}
    (U : InterfacePerturbation C₀)
    {enlarge : InterfaceSixClassEnlargement}
    (k : ℝ) (hk : 0 < k) (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (C₁ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (thin : Finset (Finset (InterfaceAtomOf M)) → Prop)
        (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (R : ℝ)
        (bad : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → Prop)
        (F G : InterfaceObservationOf M → ℝ) (u v : ℝ),
      0 ≤ u → 0 ≤ v → (∀ S, |F S| ≤ u) → (∀ S, |G S| ≤ v) →
      SosTriangleSetsSeparated A A' R →
      InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) (enlarge U β M) →
      InterfaceMarkedBudgetInput U hn M (enlarge U β M) thin k b C₁ β →
      InterfaceMarkedWitnessInput U hn M (enlarge U β M)
        (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M)) thin A R bad C₁ β →
      |interfaceCompleteCovariance U β hn M (enlarge U β M) A A' F G| ≤
        (2 * C * A.card * Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * R) +
          2 * ∑ x ∈ A, referenceIndicator (bad x)) * u * v := by
  obtain ⟨C, c, hC, hc, hgen⟩ := interfaceMarkedCovarianceMass_le_of_connection U k hk b hb C₁
  obtain ⟨β₀, hβ₀⟩ := interfaceUnweightedShiftedSum_ne_top U
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hgen, eventually_ge_atTop β₀, eventually_ge_atTop U.threshold]
    with β hβ hβ₀' hβt
  intro n Θ₁ Θ₂ hn M thin A A' R bad F G u v hu hv hF hG hsep hE hbud hwit
  have hin := interfaceMarkedConnectionInputs_of_budget_witness U β hn M hE thin A 0 R bad k b C₁
    hbud hwit
  have hmass := interfaceCompleteCovariance_le_of_covarianceMass U β hn M hβt (hβ₀ β hβ₀')
    (enlarge U β M) hE.cover A A' F G u v hu hv hF hG
    (C * A.card * Real.exp (-(c / 16) * β ^ (3 / 10 : ℝ) * R) +
      ∑ x ∈ A, referenceIndicator (bad x))
    (Filter.Eventually.of_forall fun j =>
      hβ hn M (enlarge U β M) _ _ _ thin A A' 0 R bad hsep hin j.1 j.2)
  calc _ ≤ _ := hmass
    _ = _ := by ring

end Assembly

end

end TiltedIsing.Impl.Interface

/-!
## Statement — covariance of the complete history law (conditional helpers, NOT source results)

Source: Proposition 6.21 [`prop:interface-perturbed-conditional-locality`] (covariances of bounded
observables of the groups on sets at distance at least `r` have the TV bound times `C‖F‖‖G‖`), proof step
the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
* `interfaceCompleteHistoryMeasure_integral` (PROVEN, `β ≥ threshold`, `hbudget`): the mean of a bounded
  `ψ` under `interfaceCompleteHistoryMeasure` is `Σ w ψ / Σ w` with `w` the real relative weight.
* `interfaceCompleteCovariance_le_of_covarianceMass` (PROVEN UNDER `hmass`, `hbudget`, `hcover`):
  `|interfaceCompleteCovariance U β hn M enl A A' F G| ≤ 2uv · bound` if the covariance connection mass of
  the finite cutoffs is eventually at most `bound`.
* `interfaceMarkedCovarianceMass_le_of_connection` (PROVEN UNDER the connection bundle
  `InterfaceMarkedConnectionInputs`): for `β` large every finite cutoff has covariance connection mass at
  most `C|A| exp(-(c/16) β^{3/10} R) + Σ_{x∈A} 1_{bad x}` for `A`, `A'` at flat distance at least `R`;
  `C, c` depend only on `U, k, b` (C₁ fixed).
* `interfaceCompleteCovariance_le_of_budget_witness` (PROVEN UNDER FURTHER ASSUMPTIONS: `hE`, the
  unconditional properties `InterfaceEnlargementProps` of the enlargement, `hbud` = `InterfaceMarkedBudgetInput`, `hwit` =
  `InterfaceMarkedWitnessInput` with radius `R`): for `β` large, every torus, tiling `M`, `thin`, `A`, `A'`
  with `SosTriangleSetsSeparated A A' R`, and observables bounded by `u`, `v`, the covariance is at most
  `(2C|A| exp(-(c/16) β^{3/10} R) + 2 Σ_{x∈A} 1_{bad x}) u v`. Quantifier order: `U`, `enlarge`,
  `k > 0`, `b → 0`, `C₁`; then `C, c > 0` (depending on `U, k, b`); then `∀ᶠ β`; then everything
  else, then the two inputs. `bad` is a free predicate here; in the quenched statement it is
  `B_x^U(⌈c_w R r⌉)`. The ball center `o` of the connection bundle plays no role (its forbidden fields are
  unused); it is instantiated at `0`.
-/
