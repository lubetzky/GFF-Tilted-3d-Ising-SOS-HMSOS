-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeActualRealization
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeComparison

/-! # Kernel-law input for the diagonal joint limit

Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
* The restricted physical kernel is evaluated through the site-relative joint encoder.
* The observation window is `interfaceKernelLawRootedGood`, which is eventual in
  the radius for each finite set of sites.
* The slope lower bound is that of the standing compact positive-slope regime.
* The patch margin and the minimum comparison period are chosen for each radius
  after the inverse temperature and slope bound are fixed.
* The planar kernel and its finite-volume counterpart use the same admissible
  realizations. Their equality is almost sure for the actual joint law and
  eventual in the period, in the form consumed by
  `jointDiagonal_of_annealedLocality_of_kernelLaw`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable
noncomputable section

/-- A realization eligible for the common patch comparison, optionally at a
specified period. -/
def InterfaceKernelLawRegime {C₀ : ℕ} {U : InterfacePerturbation C₀}
    {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)} {r : ℕ}
    {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (c : ℝ) (n₀ : ℕ) (period : Option ℕ)
    (q : InterfaceKernelLawRealization U β margin A r b) : Prop :=
  n₀ ≤ (q.n : ℕ) ∧ c * (q.n : ℝ) ≤ q.a ∧ c * (q.n : ℝ) ≤ q.c ∧
    ∀ n, period = some n → (q.n : ℕ) = n

/-- Select a restricted physical law in the comparison regime. The empty
planar record extends the kernel to patches with no eligible realization. -/
def interfaceKernelLawRegimeKernel {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β c : ℝ) (margin n₀ : ℕ) (period : Option ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ) :
    Kernel (interfaceKernelLawPatch margin A r → InterfaceKernelLawV) (A → InterfaceKernelLawW) :=
  Kernel.ofFunOfCountable fun b =>
    if h : ∃ q : InterfaceKernelLawRealization U β margin A r b,
        InterfaceKernelLawRegime c n₀ period q
    then (interfaceKernelLawRealizationLaw h.choose).toMeasure
    else Measure.dirac (fun _ => some ∅)

/-- The selected kernel is Markov at every patch. -/
theorem interfaceKernelLawRegimeKernel_isMarkovKernel {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β c : ℝ) (margin n₀ : ℕ) (period : Option ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ) :
    IsMarkovKernel (interfaceKernelLawRegimeKernel U β c margin n₀ period A r) := by
  constructor
  intro b
  change IsProbabilityMeasure (if h : ∃ q : InterfaceKernelLawRealization U β margin A r b,
    InterfaceKernelLawRegime c n₀ period q then (interfaceKernelLawRealizationLaw h.choose).toMeasure
    else Measure.dirac (fun _ => some ∅))
  split_ifs <;> infer_instance

/-- Every output of the selected kernel has planar records almost surely. -/
theorem interfaceKernelLawRegimeKernel_planar {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β c : ℝ) (margin n₀ : ℕ) (period : Option ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ)
    (b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV) :
    ∀ᵐ s ∂(interfaceKernelLawRegimeKernel U β c margin n₀ period A r b),
      ∀ x : A, interfaceKernelLawPlanar (s x) := by
  change ∀ᵐ s ∂(if h : ∃ q : InterfaceKernelLawRealization U β margin A r b,
    InterfaceKernelLawRegime c n₀ period q then (interfaceKernelLawRealizationLaw h.choose).toMeasure
    else Measure.dirac (fun _ => some ∅)), ∀ x : A, interfaceKernelLawPlanar (s x)
  split_ifs with h
  · exact interfaceKernelLawRealizationLaw_planar h.choose
  · simp [interfaceKernelLawPlanar]

/-- For large periods the actual joint law samples eligible realizations of
its own base patch. -/
private theorem regime_realizable_eventually {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (c θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (N : ℕ → ℕ+),
      (∀ᶠ n in Filter.atTop, (N n : ℕ) = n) →
      (∀ᶠ n in Filter.atTop, c * (N n : ℝ) ≤ (Θ (N n)).1 ∧
        c * (N n : ℝ) ≤ (Θ (N n)).2) →
      ∀ (margin n₀ : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ), interfaceKernelLawGood A r →
      ∀ᶠ n in Filter.atTop,
        ∀ᵐ p ∂(interfaceJointLaw U β θ₁ θ₂ Θ (N n) : Measure InterfaceJointLimitConfiguration),
          ∃ q : InterfaceKernelLawRealization U β margin A r
            ((interfaceKernelLawPatch margin A r).restrict p.2),
            InterfaceKernelLawRegime c n₀ (some n) q := by
  obtain ⟨β₁, hs⟩ := interfacePerturbedKernelSummability U
  obtain ⟨β₂, hμ⟩ := interfaceJointLaw_coe_of_large_beta U
  refine ⟨max β₁ β₂, ?_⟩
  intro β hβ c θ₁ θ₂ Θ N hN hslopes margin n₀ A r hg
  let bound : ℕ := Int.toNat (2 * (⌈3 * (r : ℝ)⌉ + 5)) + 4
  filter_upwards [hN, hslopes, Filter.eventually_ge_atTop n₀,
    Filter.eventually_ge_atTop bound] with n hn hsl hn₀ hnB
  have hceil : ⌈3 * (r : ℝ)⌉ = 3 * (r : ℤ) := by
    exact_mod_cast (Int.ceil_intCast (3 * (r : ℤ)))
  have hsmall : 2 * (⌈3 * (r : ℝ)⌉ + 5) < (N n : ℤ) := by
    have ht := Int.toNat_of_nonneg (show 0 ≤ 2 * (⌈3 * (r : ℝ)⌉ + 5) by rw [hceil]; omega)
    dsimp [bound] at hnB
    omega
  have hn3 : 3 ≤ (N n : ℕ) := by dsimp [bound] at hnB; omega
  rw [hμ β ((le_max_right _ _).trans hβ) θ₁ θ₂ Θ (N n) hn3]
  let B : Set (interfaceKernelLawPatch margin A r → InterfaceKernelLawV) :=
    {b | ∃ q : InterfaceKernelLawRealization U β margin A r b,
      InterfaceKernelLawRegime c n₀ (some n) q}
  have hE : MeasurableSet {p : InterfaceJointLimitConfiguration |
      ∃ q : InterfaceKernelLawRealization U β margin A r
        ((interfaceKernelLawPatch margin A r).restrict p.2),
        InterfaceKernelLawRegime c n₀ (some n) q} :=
    (Set.to_countable B).measurableSet.preimage ((Finset.measurable_restrict _).comp measurable_snd)
  unfold interfaceJointMeasure
  rw [Measure.ae_sum_iff]
  intro M
  apply Measure.ae_smul_measure
  apply (ae_map_iff (measurable_interfaceJointEncode U β M).aemeasurable hE).mpr
  apply Filter.Eventually.of_forall
  intro X
  have hf := hs β ((le_max_left _ _).trans hβ) (hφ := sosPhysicalImageReference_monotone M) hn3 M.1 M.2
    (interfacePerturbedRetainClosedContactInWindow U hn3 M.1 M.2 (interfaceReferenceSurface M)
      (sosTriangleBall (N n) (Θ (N n)).1 (Θ (N n)).2 (flatTorusProjection _ _ _ 0) r))
    (interfacePerturbedWindowFaces (interfaceReferenceSurface M)
      (sosTriangleBall (N n) (Θ (N n)).1 (Θ (N n)).2 (flatTorusProjection _ _ _ 0) r))
    (fun q hq => by simpa [interfacePositiveBudgetReferencePatch] using (Finset.mem_filter.mp hq).1)
  refine ⟨⟨N n, (Θ (N n)).1, (Θ (N n)).2, hn3, M, ?_,
    interfaceKernelLaw_observation_bound_of_good A r hg, hsmall, hf⟩, ?_⟩
  · rfl
  · exact ⟨by rwa [hn], hsl.1, hsl.2, fun m hm => hn.trans (Option.some.inj hm)⟩

/-- The large-period restricted kernel agrees almost surely with the fixed
patch kernel for the actual diagonal joint law. Choose `B A r` with margin
`margin r`, `K A r` with period `none`, and `Kt n A r` with period `some n`.
Both kernels use the threshold `n₀ r`. -/
theorem interfaceKernelLaw_hlift_actualJointLaw {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∃ (n₀ margin : ℕ → ℕ), ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (N : ℕ → ℕ+),
      (∀ᶠ n in Filter.atTop, (N n : ℕ) = n) →
      (∀ᶠ n in Filter.atTop, c * (N n : ℝ) ≤ (Θ (N n)).1 ∧
        c * (N n : ℝ) ≤ (Θ (N n)).2) →
      ∀ A r, interfaceKernelLawRootedGood A r → ∀ᶠ n in Filter.atTop,
        ∀ᵐ p ∂(interfaceJointLaw U β θ₁ θ₂ Θ (N n) : Measure InterfaceJointLimitConfiguration),
          interfaceKernelLawRegimeKernel U β c (margin r) (n₀ r) (some n) A r
            ((interfaceKernelLawPatch (margin r) A r).restrict p.2) =
          interfaceKernelLawRegimeKernel U β c (margin r) (n₀ r) none A r
            ((interfaceKernelLawPatch (margin r) A r).restrict p.2) := by
  obtain ⟨β₁, hcompare⟩ := interfaceKernelLawRealizationLaw_eq_of_margin U
  obtain ⟨β₂, hrealize⟩ := regime_realizable_eventually U
  refine ⟨max β₁ β₂, ?_⟩
  intro β hβ c hc hc1
  choose n₀ margin hmatch using hcompare β ((le_max_left _ _).trans hβ) c hc hc1
  refine ⟨n₀, margin, ?_⟩
  intro θ₁ θ₂ Θ N hN hslopes A r hg
  filter_upwards [hrealize β ((le_max_right _ _).trans hβ) c θ₁ θ₂ Θ N hN hslopes
    (margin r) (n₀ r) A r hg.1] with n hn
  filter_upwards [hn] with p hp
  have hplanar : ∃ q : InterfaceKernelLawRealization U β (margin r) A r
      ((interfaceKernelLawPatch (margin r) A r).restrict p.2),
      InterfaceKernelLawRegime c (n₀ r) none q :=
    ⟨hp.choose, hp.choose_spec.1, hp.choose_spec.2.1, hp.choose_spec.2.2.1,
      by intro m hm; cases hm⟩
  let b := (interfaceKernelLawPatch (margin r) A r).restrict p.2
  change (if h : ∃ q : InterfaceKernelLawRealization U β (margin r) A r b, InterfaceKernelLawRegime c (n₀ r) (some n) q
    then (interfaceKernelLawRealizationLaw h.choose).toMeasure else Measure.dirac (fun _ => some ∅)) =
    (if h : ∃ q : InterfaceKernelLawRealization U β (margin r) A r b, InterfaceKernelLawRegime c (n₀ r) none q
    then (interfaceKernelLawRealizationLaw h.choose).toMeasure else Measure.dirac (fun _ => some ∅))
  rw [dite_eq_left hp, dite_eq_left hplanar]
  congr 1
  exact hmatch r hp.choose hplanar.choose hp.choose_spec.1 hplanar.choose_spec.1
    hp.choose_spec.2.1 hp.choose_spec.2.2.1 hplanar.choose_spec.2.1 hplanar.choose_spec.2.2.1
    le_rfl hg

end
end TiltedIsing.Impl.Interface
