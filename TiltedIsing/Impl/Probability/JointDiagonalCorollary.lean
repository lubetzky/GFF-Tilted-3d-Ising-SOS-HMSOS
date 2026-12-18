-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimitErgodic

import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # The joint diagonal limit on `ℤ²` from the annealed joint-limit lemma

Corollary 6.14 [`cor:history-joint-diagonal`] and its proof, at depth three, as applied in the proof of
Theorem 6.3 [`thm:interface-gff-complete`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]); the depth-two
application in the proof of Theorem 6.2 [`thm:sos-gff-complete`] is analogous. The carrier is the
product `(ℤ² → W) × (ℤ² → V)` of surface data `W` and base data `V`, both countable discrete,
with the product (cylinder) sigma-algebra. Translation is by `ℤ²`, acting by site shifts.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped symmDiff
namespace TiltedIsing.Impl
universe v

/-- The translation group `ℤ²`, written multiplicatively as `jointLimitTranslation` requires. -/
abbrev JointDiagonalShift := Multiplicative (ℤ × ℤ)

/-- The site action `g • x = x - g`, so that `jointLimitTranslation g` reads a configuration at
`x + g`, as `interfaceJointLimitShift` does. -/
scoped instance jointDiagonalSiteAction : MulAction JointDiagonalShift (ℤ × ℤ) where
  smul g x := x - g.toAdd
  one_smul x := by
    change x - (1 : JointDiagonalShift).toAdd = x
    simp
  mul_smul g h x := by
    change x - (g * h).toAdd = x - h.toAdd - g.toAdd
    rw [toAdd_mul]
    abel

instance : Countable JointDiagonalShift := inferInstanceAs (Countable (ℤ × ℤ))

instance : Infinite JointDiagonalShift := inferInstanceAs (Infinite (ℤ × ℤ))

/-- The joint carrier: surface data `W` and base data `V` at every site of `ℤ²`. -/
abbrev JointDiagonalConfig (V W : Type v) := ((ℤ × ℤ) → W) × ((ℤ × ℤ) → V)

section Events

variable {V W : Type v} [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

private theorem real_diff_le_symmDiff' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    |μ.real E - μ.real F| ≤ μ.real (symmDiff E F) := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := E) hF
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := F) hE
  rw [measureReal_symmDiff_eq (μ := μ) hE hF, ← h₁, ← h₂, Set.inter_comm F E, abs_le]
  have ha : 0 ≤ μ.real (E \ F) := measureReal_nonneg
  have hb : 0 ≤ μ.real (F \ E) := measureReal_nonneg
  constructor <;> linarith

private theorem exists_event_cylinder' {ι κ : Type*} [Countable ι] [Countable κ]
    (μ : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure μ]
    {E : Set ((κ → W) × (ι → V))} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Finset κ) (C : Finset ι) (S : Set ((A → W) × (C → V))),
      μ.real (symmDiff E (jointLimitProjection A C ⁻¹' S)) < δ := by
  have hdense : μ.MeasureDense
      (jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W)) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
      jointLimitCylinderEvents_isSetAlgebra jointLimitCylinderEvents_generate.symm
  obtain ⟨F, ⟨A, C, S, rfl⟩, h⟩ := hdense.approx E hE (by finiteness) δ hδ
  refine ⟨A, C, S, ?_⟩
  change μ.real (symmDiff E {p | jointLimitProjection A C p ∈ S}) < δ
  simpa only [Measure.real, ENNReal.toReal_ofReal hδ.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h

/-- Cylinder mixing extends to all measurable events of the product sigma-algebra. The
approximation of an event by a finite-window cylinder is uniform in the separation because the
action preserves the law. Source: the proof of Lemma 6.7 [`lem:joint-limit`] ("by approximation");
the proof is that of `hmsosJointLimit_eventMixing_of_cylinderMixing`, restated here for
an arbitrary group action so that no HMSOS module is imported. -/
theorem jointLimit_eventMixing_of_cylinderMixing {G ι κ : Type*} [Group G] [MulAction G ι]
    [MulAction G κ] [Countable ι] [Countable κ]
    (μ : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure μ]
    (hstat : ∀ g : G, MeasurePreserving (jointLimitTranslation g) μ μ)
    (hmix : JointLimitMixing (G := G) μ)
    (E F : Set ((κ → W) × (ι → V))) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Tendsto (fun g : G => μ.real (E ∩ jointLimitTranslation g ⁻¹' F)) cofinite
      (𝓝 (μ.real E * μ.real F)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨A, C, S, hES⟩ := exists_event_cylinder' μ hE hδ
  obtain ⟨B, D, T, hFT⟩ := exists_event_cylinder' μ hF hδ
  let E' := jointLimitProjection A C ⁻¹' S
  let F' := jointLimitProjection B D ⁻¹' T
  have hE' : MeasurableSet E' :=
    MeasurableSet.of_discrete.preimage (jointLimitProjection_measurable A C)
  have hF' : MeasurableSet F' :=
    MeasurableSet.of_discrete.preimage (jointLimitProjection_measurable B D)
  have cov (g : G) :
      jointLimitCovariance μ (jointLimitEventIndicator A C S).eval
          ((jointLimitEventIndicator B D T).eval ∘
            jointLimitTranslation (V := V) (W := W) g) =
        μ.real (E' ∩ jointLimitTranslation g ⁻¹' F') - μ.real E' * μ.real F' := by
    let τ : ((κ → W) × (ι → V)) → ((κ → W) × (ι → V)) := jointLimitTranslation g
    have hpre : MeasurableSet (τ ⁻¹' F') := (hstat g).measurable hF'
    have hp : μ.real (τ ⁻¹' F') = μ.real F' := by
      rw [← map_measureReal_apply (hstat g).measurable hF', (hstat g).map_eq]
    unfold jointLimitCovariance
    simp only [jointLimitEventIndicator_eval, Function.comp_apply]
    change (∫ x, E'.indicator (fun _ => (1 : ℝ)) x *
      (τ ⁻¹' F').indicator (fun _ => (1 : ℝ)) x ∂μ) -
      (∫ x, E'.indicator (fun _ => (1 : ℝ)) x ∂μ) *
        (∫ x, (τ ⁻¹' F').indicator (fun _ => (1 : ℝ)) x ∂μ) = _
    have he (x : (κ → W) × (ι → V)) : E'.indicator (fun _ => (1 : ℝ)) x *
        (τ ⁻¹' F').indicator (fun _ => (1 : ℝ)) x =
        (E' ∩ τ ⁻¹' F').indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ E' <;> by_cases hy : x ∈ τ ⁻¹' F' <;> simp [hx, hy]
    simp_rw [he]
    have hI (A : Set ((κ → W) × (ι → V))) (hA : MeasurableSet A) :
        (∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real A :=
      integral_indicator_one hA
    rw [hI _ (hE'.inter hpre), hI _ hE', hI _ hpre, hp]
  have ht := (Metric.tendsto_nhds.1
    (hmix (jointLimitEventIndicator A C S) (jointLimitEventIndicator B D T))) δ hδ
  filter_upwards [ht] with g hg
  rw [cov, Real.dist_eq, sub_zero] at hg
  let τ : ((κ → W) × (ι → V)) → ((κ → W) × (ι → V)) := jointLimitTranslation g
  have hFs : μ.real (symmDiff (τ ⁻¹' F) (τ ⁻¹' F')) < δ := by
    rw [← Set.preimage_symmDiff, ← map_measureReal_apply (hstat g).measurable (hF.symmDiff hF'),
      (hstat g).map_eq]
    exact hFT
  have hsub : symmDiff (E ∩ τ ⁻¹' F) (E' ∩ τ ⁻¹' F') ⊆
      symmDiff E E' ∪ symmDiff (τ ⁻¹' F) (τ ⁻¹' F') := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at *
    tauto
  have hi : |μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')| ≤ 2 * δ :=
    (real_diff_le_symmDiff' μ (hE.inter ((hstat g).measurable hF))
      (hE'.inter ((hstat g).measurable hF'))).trans
      ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith)))
  have hbound (U : Set ((κ → W) × (ι → V))) : |μ.real U| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := μ)]
    exact measureReal_mono (Set.subset_univ _)
  have hj : |μ.real E' * μ.real F' - μ.real E * μ.real F| ≤ 2 * δ := calc
    _ = |μ.real E' * (μ.real F' - μ.real F) + (μ.real E' - μ.real E) * μ.real F| := by
      congr 1
      ring
    _ ≤ |μ.real E'| * |μ.real F' - μ.real F| + |μ.real E' - μ.real E| * |μ.real F| := by
      simpa only [abs_mul] using abs_add_le (μ.real E' * (μ.real F' - μ.real F))
        ((μ.real E' - μ.real E) * μ.real F)
    _ ≤ 1 * δ + δ * 1 := by
      apply add_le_add
      · exact mul_le_mul (hbound E') (by rw [abs_sub_comm]; exact
          (real_diff_le_symmDiff' μ hF hF').trans hFT.le) (abs_nonneg _) zero_le_one
      · exact mul_le_mul (by rw [abs_sub_comm]; exact
          (real_diff_le_symmDiff' μ hE hE').trans hES.le) (hbound F) (abs_nonneg _) hδ.le
    _ = 2 * δ := by ring
  rw [Real.dist_eq]
  calc
    _ = |(μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')) +
        (μ.real (E' ∩ τ ⁻¹' F') - μ.real E' * μ.real F') +
        (μ.real E' * μ.real F' - μ.real E * μ.real F)| := by
      congr 1
      ring
    _ ≤ (|μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')| +
        |μ.real (E' ∩ τ ⁻¹' F') - μ.real E' * μ.real F'|) +
        |μ.real E' * μ.real F' - μ.real E * μ.real F| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by dsimp [δ] at *; linarith

end Events

section Windows

variable {ι κ V W : Type*} [Countable ι] [Countable κ] [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

/-- Local convergence gives convergence of the probability of every finite-window event, not only
of atoms. Source: the total-variation convergence of finite-window marginals,
the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_event_tendsto
    (P : ℕ → Measure ((κ → W) × (ι → V))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hl : jointLimitLocally P Q) (A : Finset κ) (C : Finset ι) (S : Set ((A → W) × (C → V))) :
    Tendsto (fun n => (P n).real (jointLimitProjection A C ⁻¹' S)) atTop
      (𝓝 (Q.real (jointLimitProjection A C ⁻¹' S))) := by
  classical
  have hI (R : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure R] :
      (∫ p, S.indicator (fun _ => (1 : ℝ)) (jointLimitProjection A C p) ∂R) =
        R.real (jointLimitProjection A C ⁻¹' S) := by
    have he : (fun p => S.indicator (fun _ => (1 : ℝ)) (jointLimitProjection A C p)) =
        (jointLimitProjection A C ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
      ext p
      simp [Set.indicator]
    rw [he]
    exact integral_indicator_one
      (MeasurableSet.of_discrete.preimage (jointLimitProjection_measurable A C))
  have h := jointLimit_windowIntegral_tendsto P Q hl A C
    (S.indicator (fun _ => (1 : ℝ))) (c := 1) zero_le_one (fun a => by
      by_cases ha : a ∈ S <;> simp [ha])
  simpa only [hI] using h

omit [Countable ι] [Countable V] [DiscreteMeasurableSpace V] in
/-- The mean of a bounded surface-window observable under the conditional law, averaged over the
coupling, is its mean under the coupling. Disintegration, not a hypothesis. -/
theorem jointLimit_condMean_integral
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P] (A : Finset κ)
    (f : (A → W) → ℝ) {c : ℝ} (hf : ∀ a, |f a| ≤ c) :
    ∫ p, (∫ s, f s ∂jointLimitConditional P A p.2) ∂P =
      ∫ p, f (A.restrict p.1) ∂P := by
  classical
  have hmf : Measurable f := measurable_of_countable f
  let L := jointLimitConditional P A
  have hint : Integrable (fun q : (ι → V) × (A → W) => f q.2)
      ((P.map Prod.snd) ⊗ₘ L) := by
    apply Integrable.mono' (integrable_const c) (hmf.comp measurable_snd).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun q => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hf q.2)
  have h1 := Measure.integral_compProd hint
  rw [jointLimitConditional_compProd] at h1
  have hmeas : Measurable (fun p : (κ → W) × (ι → V) => (p.2, A.restrict p.1)) :=
    measurable_snd.prodMk ((Finset.measurable_restrict A).comp measurable_fst)
  have hm2 : AEStronglyMeasurable (fun q : (ι → V) × (A → W) => f q.2)
      (P.map (fun p : (κ → W) × (ι → V) => (p.2, A.restrict p.1))) :=
    (hmf.comp measurable_snd).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun b : ι → V => ∫ s, f s ∂L b) (P.map Prod.snd) :=
    (hmf.stronglyMeasurable.integral_kernel (κ := L)).aestronglyMeasurable
  rw [integral_map hmeas.aemeasurable hm2, integral_map measurable_snd.aemeasurable hm3] at h1
  exact h1.symm

end Windows

section Separation

/-- Translates of one finite set of sites that are not at distance at least `r` from another form
a finite set of translations. -/
theorem jointDiagonal_separation_finite (A B : Finset (ℤ × ℤ)) (r : ℝ) :
    {g : JointDiagonalShift | ¬ ∀ a ∈ A, ∀ b ∈ B, r ≤ ‖a - (b + g.toAdd)‖}.Finite := by
  classical
  have hball (a b : ℤ × ℤ) :
      {g : JointDiagonalShift | ‖a - (b + g.toAdd)‖ < r}.Finite := by
    have hfin : (Metric.ball (0 : ℤ × ℤ) r).Finite :=
      ((isCompact_closedBall (0 : ℤ × ℤ) r).finite_of_discrete).subset Metric.ball_subset_closedBall
    have hinj : Function.Injective (fun g : JointDiagonalShift => a - (b + g.toAdd)) := by
      intro g g' h
      simp only [sub_right_inj, add_right_inj] at h
      exact Multiplicative.toAdd.injective h
    refine (hfin.preimage hinj.injOn).subset ?_
    intro g hg
    simpa [Metric.mem_ball, dist_zero_right] using hg
  have hsub : {g : JointDiagonalShift | ¬ ∀ a ∈ A, ∀ b ∈ B, r ≤ ‖a - (b + g.toAdd)‖} ⊆
      ⋃ a ∈ A, ⋃ b ∈ B, {g : JointDiagonalShift | ‖a - (b + g.toAdd)‖ < r} := by
    intro g hg
    simp only [not_forall, not_le] at hg
    obtain ⟨a, ha, b, hb, h⟩ := hg
    simp only [Set.mem_iUnion]
    exact ⟨a, ha, b, hb, h⟩
  exact (Set.Finite.biUnion A.finite_toSet fun a _ =>
    Set.Finite.biUnion B.finite_toSet fun b _ => hball a b).subset hsub

end Separation

section Mixing

variable {V W : Type v} [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

/-- Eventual smallness of the annealed conditional covariance of two bounded surface cylinders
whose windows are at distance at least `r`, with an error `ε r → 0`, gives the covariance
hypothesis of `lem:joint-limit` (`JointLimitConditionalMixing`). Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointDiagonal_conditionalMixing_of_covarianceDecay
    (D : JointLimitHypotheses (ℤ × ℤ) (ℤ × ℤ) V W)
    (Cc : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hcov : ∀ (f h : JointLimitCylinder (ℤ × ℤ) W) (r : ℕ) (g : JointDiagonalShift),
      (∀ a ∈ f.window, ∀ b ∈ h.window, (r : ℝ) ≤ ‖a - (b + g.toAdd)‖) →
      ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
        letI := D.probability n
        jointLimitConditionalCovariance (D.P n) f h g ≤
          Cc * f.bound * h.bound * f.window.card * ε r + η) :
    JointLimitConditionalMixing (G := JointDiagonalShift) D := by
  intro f h η hη
  set c : ℝ := Cc * f.bound * h.bound * f.window.card with hc
  have hsmall : ∀ᶠ r in atTop, |ε r| < η / (2 * (|c| + 1)) := by
    have hpos : 0 < η / (2 * (|c| + 1)) := by positivity
    have := (tendsto_order.1 hε)
    filter_upwards [(this.1 (-(η / (2 * (|c| + 1)))) (by linarith)),
      (this.2 (η / (2 * (|c| + 1))) hpos)] with r h1 h2
    exact abs_lt.2 ⟨h1, h2⟩
  obtain ⟨r, hr⟩ := hsmall.exists
  have hcr : |c * ε r| < η / 2 := by
    rw [abs_mul]
    have h1 : |c| * |ε r| ≤ |c| * (η / (2 * (|c| + 1))) :=
      mul_le_mul_of_nonneg_left hr.le (abs_nonneg _)
    have h2 : |c| * (η / (2 * (|c| + 1))) < η / 2 := by
      have hc1 : 0 < |c| + 1 := by positivity
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg c]
    exact h1.trans_lt h2
  have hfin := jointDiagonal_separation_finite f.window h.window r
  filter_upwards [Filter.eventually_cofinite.2 hfin] with g hg
  have hsep : ∀ a ∈ f.window, ∀ b ∈ h.window, (r : ℝ) ≤ ‖a - (b + g.toAdd)‖ := hg
  filter_upwards [hcov f h r g hsep (η / 2) (by positivity)] with n hn
  refine hn.trans ?_
  have := (le_abs_self (c * ε r)).trans_lt hcr
  linarith [this]

end Mixing

section Planar

variable {V W : Type v} [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

/-- If every restricted kernel is supported on `planar` surface values, so is the unique local
limit: the expected conditional total variation bounds the mass of non-`planar` values in each
window by `delta A r → 0`. This is the exhaustion by restricted kernels in
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
theorem jointDiagonal_planar_ae
    (D : JointLimitHypotheses (ℤ × ℤ) (ℤ × ℤ) V W) (planar : W → Prop)
    (hKplanar : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ) (b : D.B A r → V),
      ∀ᵐ s ∂(D.K A r b), ∀ x : A, planar (s x))
    (Q : Measure (JointDiagonalConfig V W)) [IsProbabilityMeasure Q]
    (hQ : jointLimitLocally D.P Q) :
    ∀ᵐ p ∂Q, ∀ x, planar (p.1 x) := by
  classical
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  rw [ae_all_iff]
  intro x
  rw [ae_iff]
  let A : Finset (ℤ × ℤ) := {x}
  let hx : x ∈ A := Finset.mem_singleton_self x
  let S₁ : Set (A → W) := {s | ¬ planar (s ⟨x, hx⟩)}
  let f : (A → W) → ℝ := S₁.indicator (fun _ => (1 : ℝ))
  let E : Set (JointDiagonalConfig V W) :=
    jointLimitProjection A (∅ : Finset (ℤ × ℤ)) ⁻¹' {t | t.1 ∈ S₁}
  have hEq : E = {p : JointDiagonalConfig V W | ¬ planar (p.1 x)} := rfl
  have hf : ∀ a, |f a| ≤ 1 := fun a => by
    by_cases ha : a ∈ S₁ <;> simp [f, ha]
  have hEmeas : MeasurableSet E :=
    MeasurableSet.of_discrete.preimage (jointLimitProjection_measurable _ _)
  have hPE (n : ℕ) : (D.P n).real E = ∫ p, f (A.restrict p.1) ∂(D.P n) := by
    have he : (fun p : JointDiagonalConfig V W => f (A.restrict p.1)) =
        E.indicator (fun _ => (1 : ℝ)) := by
      ext p
      by_cases hp : planar (p.1 x) <;>
        simp [f, E, S₁, Set.indicator, jointLimitProjection, hp]
    rw [he]
    exact (integral_indicator_one hEmeas).symm
  have hbound (r : ℕ) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, (D.P n).real E ≤ D.delta A r + η := by
    filter_upwards [D.conditionalMean_approximation A r f zero_le_one hf η hη] with n hn
    let : IsMarkovKernel (D.K A r) := D.markov A r
    have hK0 (b : D.B A r → V) : ∫ s, f s ∂D.K A r b = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hKplanar A r b] with s hs
      have hs' : planar (s ⟨x, hx⟩) := hs ⟨x, hx⟩
      simp [f, S₁, hs']
    have hnn (p : JointDiagonalConfig V W) :
        0 ≤ ∫ s, f s ∂jointLimitConditional (D.P n) A p.2 :=
      integral_nonneg (fun s => by by_cases hs : s ∈ S₁ <;> simp [f, hs])
    have habs : (fun p : JointDiagonalConfig V W =>
        |(∫ s, f s ∂jointLimitConditional (D.P n) A p.2) -
          ∫ s, f s ∂D.K A r ((D.B A r).restrict p.2)|) =
        fun p => ∫ s, f s ∂jointLimitConditional (D.P n) A p.2 := by
      ext p
      rw [hK0, sub_zero, abs_of_nonneg (hnn p)]
    simp only [habs] at hn
    rw [hPE n, ← jointLimit_condMean_integral (D.P n) A f hf]
    linarith
  have hlim := jointLimit_event_tendsto D.P Q hQ A (∅ : Finset (ℤ × ℤ)) {t | t.1 ∈ S₁}
  have hle (r : ℕ) : Q.real E ≤ D.delta A r := by
    refine le_of_forall_pos_le_add (fun η hη => ?_)
    exact le_of_tendsto hlim (hbound r η hη)
  have hzero : Q.real E ≤ 0 :=
    ge_of_tendsto' (D.delta_zero A) hle
  have hQ0 : Q E = 0 := by
    have := measureReal_nonneg (μ := Q) (s := E)
    exact (measureReal_eq_zero_iff).1 (le_antisymm hzero this)
  exact hQ0

end Planar

section Statement

variable {V W : Type v} [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

/-- The base cylinder event "the base datum at the origin lies in `F`" (for the horizontal face,
`F` is the set of base data with orientation `2`). -/
def jointDiagonalFace (F : Set V) : Set (JointDiagonalConfig V W) := {p | p.2 0 ∈ F}

/-- Stationarity of `Q` under all translations of `ℤ²` and mixing for all measurable events of the
product sigma-algebra, with separation the cofinite filter on `ℤ²`. -/
def JointDiagonalStationaryMixing (Q : Measure (JointDiagonalConfig V W)) : Prop :=
  (∀ g : JointDiagonalShift,
      MeasurePreserving (jointLimitTranslation (V := V) (W := W) g) Q Q) ∧
    ∀ E F : Set (JointDiagonalConfig V W), MeasurableSet E → MeasurableSet F →
      Tendsto (fun g : JointDiagonalShift =>
          Q.real (E ∩ jointLimitTranslation (V := V) (W := W) g ⁻¹' F)) cofinite
        (𝓝 (Q.real E * Q.real F))

/-- Conditioning on the base event `{p | p.2 0 ∈ F}`: its limiting probability is positive and the
conditional probability of every finite-window event converges to that under `Q`. -/
def JointDiagonalHorizontalConditioning (P : ℕ → Measure (JointDiagonalConfig V W))
    (Q : Measure (JointDiagonalConfig V W)) (F : Set V) : Prop :=
  0 < Q.real (jointDiagonalFace F) ∧
    Tendsto (fun n => (P n).real (jointDiagonalFace F)) atTop
      (𝓝 (Q.real (jointDiagonalFace F))) ∧
    ∀ (A C : Finset (ℤ × ℤ)) (S : Set ((A → W) × (C → V))),
      Tendsto (fun n => (P n).real (jointDiagonalFace F ∩ jointLimitProjection A C ⁻¹' S) /
          (P n).real (jointDiagonalFace F)) atTop
        (𝓝 (Q.real (jointDiagonalFace F ∩ jointLimitProjection A C ⁻¹' S) /
          Q.real (jointDiagonalFace F)))

/-- Convergence in total variation of every finite-window marginal, on the full countable window
carrier, and tightness of the window laws: one finite set of window values carries mass at least
`1 - ε` under every `P n`. This is the tightness of the countable data (in the source, of the
third-stage transition heights) supplied by `lem:joint-limit`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
def JointDiagonalCountableDataLimit (P : ℕ → Measure (JointDiagonalConfig V W))
    (Q : Measure (JointDiagonalConfig V W)) : Prop :=
  ∀ (A C : Finset (ℤ × ℤ)),
    Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (P n) A C)
      (jointLimitWindowLaw Q A C)) atTop (𝓝 0) ∧
    ∀ ε > 0, ∃ F : Finset ((A → W) × (C → V)), ∀ n,
      1 - ε ≤ (jointLimitWindowLaw (P n) A C).real (F : Set ((A → W) × (C → V)))

/-- The statement of the joint diagonal limit for a sequence `P` of couplings of base and surface
data on `ℤ²`: there is a unique local limit; it is stationary and mixing, every surface datum is
`planar` almost surely, and conditioning on the base event `F` preserves convergence. -/
def JointDiagonalLimitStatement (P : ℕ → Measure (JointDiagonalConfig V W))
    (planar : W → Prop) (F : Set V) : Prop :=
  ∃ Q : Measure (JointDiagonalConfig V W), IsProbabilityMeasure Q ∧ jointLimitLocally P Q ∧
    JointDiagonalCountableDataLimit P Q ∧
    JointDiagonalStationaryMixing Q ∧ JointDiagonalHorizontalConditioning P Q F ∧
    (∀ᵐ p ∂Q, ∀ x, planar (p.1 x)) ∧
    ∀ Q' : Measure (JointDiagonalConfig V W), IsProbabilityMeasure Q' →
      jointLimitLocally P Q' → Q' = Q

omit [Countable V] [Countable W] [MeasurableSpace V] [MeasurableSpace W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] in
/-- Intersecting a finite-window event with the face event is again a finite-window event, in the
window enlarged by the origin. -/
theorem jointDiagonalFace_inter_cylinder (F : Set V) (A C : Finset (ℤ × ℤ))
    (S : Set ((A → W) × (C → V))) :
    ∃ S' : Set ((A → W) × ((insert (0 : ℤ × ℤ) C : Finset (ℤ × ℤ)) → V)),
      jointDiagonalFace F ∩ jointLimitProjection A C ⁻¹' S =
        jointLimitProjection A (insert (0 : ℤ × ℤ) C) ⁻¹' S' := by
  refine ⟨{t | ((t.1, fun c : C => t.2 ⟨c.1, Finset.mem_insert_of_mem c.2⟩) ∈ S) ∧
    t.2 ⟨0, Finset.mem_insert_self 0 C⟩ ∈ F}, ?_⟩
  ext p
  exact and_comm

end Statement

section Main

variable {V W : Type v} [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

/-- The application of `lem:joint-limit` to couplings of base and surface data on `ℤ²`
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], in the form of Corollary 6.14 [`cor:history-joint-diagonal`]).

Hypotheses, in the order of the source proof: stationarity of the finite-volume couplings
(`hstat`); local convergence of the base to a mixing limit `ν` (`hbaseConv`, `hbaseMix`);
restricted kernels `K A r`, probability laws on surface data depending on the base window
`B A r`, defined for `Good A r` (`A` lies in the half ball `B(o, r/2)`, which holds for all large
`r` by `hgood`), with the annealed error bound `Ca * |A| * ε r` (`hann`) and supported on `planar`
values (`hKplanar`); the same decay for conditional covariances of cylinders whose windows are at
distance at least `r` (`hcov`); and the limiting probability `ρ > 0` of the base event `F`
(`hface`). Conclusion: `JointDiagonalLimitStatement P planar F`. -/
theorem jointDiagonal_of_annealedLocality
    (P : ℕ → Measure (JointDiagonalConfig V W)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (hstat : ∀ (n : ℕ) (g : JointDiagonalShift),
      (P n).map (jointLimitTranslation (V := V) (W := W) g) = P n)
    (ν : Measure ((ℤ × ℤ) → V)) [hν : IsProbabilityMeasure ν]
    (hbaseConv : ∀ (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → V),
      Tendsto (fun n => P n {p | ∀ i ∈ C, p.2 i = η i}) atTop
        (𝓝 (ν {φ | ∀ i ∈ C, φ i = η i})))
    (hbaseMix : JointLimitBaseMixing (G := JointDiagonalShift) ν)
    (Good : Finset (ℤ × ℤ) → ℕ → Prop) (hgood : ∀ A, ∀ᶠ r in atTop, Good A r)
    (B : Finset (ℤ × ℤ) → ℕ → Finset (ℤ × ℤ))
    (K : (A : Finset (ℤ × ℤ)) → (r : ℕ) → Kernel (B A r → V) (A → W))
    [hK : ∀ A r, IsMarkovKernel (K A r)]
    (Ca Cc : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hann : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), Good A r → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∫ p, jointLimitTV (jointLimitConditional (P n) A p.2)
        (K A r ((B A r).restrict p.2)) ∂P n ≤ Ca * A.card * ε r + η)
    (hcov : ∀ (f h : JointLimitCylinder (ℤ × ℤ) W) (r : ℕ) (g : JointDiagonalShift),
      (∀ a ∈ f.window, ∀ b ∈ h.window, (r : ℝ) ≤ ‖a - (b + g.toAdd)‖) →
      ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
        jointLimitConditionalCovariance (P n) f h g ≤
          Cc * f.bound * h.bound * f.window.card * ε r + η)
    (planar : W → Prop)
    (hKplanar : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), Good A r → ∀ (b : B A r → V),
      ∀ᵐ s ∂(K A r b), ∀ x : A, planar (s x))
    (F : Set V) (ρ : ℝ) (hρ : 0 < ρ)
    (hface : Tendsto (fun n => (P n).real (jointDiagonalFace F)) atTop (𝓝 ρ)) :
    JointDiagonalLimitStatement P planar F := by
  classical
  choose R hR using fun A => eventually_atTop.1 (hgood A)
  let D : JointLimitHypotheses (ℤ × ℤ) (ℤ × ℤ) V W :=
    { P := P
      probability := hP
      baseLimit := ν
      baseProbability := hν
      baseConverges := hbaseConv
      B := fun A r => B A (r + R A)
      K := fun A r => K A (r + R A)
      markov := fun A r => hK A (r + R A)
      delta := fun A r => Ca * A.card * ε (r + R A)
      delta_zero := fun A => by
        simpa using (hε.comp (tendsto_add_atTop_nat (R A))).const_mul (Ca * A.card)
      annealed := fun A r η hη =>
        hann A (r + R A) (hR A _ (Nat.le_add_left _ _)) η hη }
  have hcond : JointLimitConditionalMixing (G := JointDiagonalShift) D :=
    jointDiagonal_conditionalMixing_of_covarianceDecay D Cc ε hε hcov
  obtain ⟨-, ⟨Q, ⟨hQprob, hQloc⟩, hQuniq⟩, hrest⟩ := jointLimit.{0} D
  have hQloc' : jointLimitLocally P Q := hQloc
  obtain ⟨hQdata, hQstat, hQmix⟩ := hrest Q hQprob hQloc
  let := hQprob
  have hstat' : ∀ (n : ℕ) (g : JointDiagonalShift),
      (D.P n).map (jointLimitTranslation (V := V) (W := W) g) = D.P n := hstat
  have hsm : ∀ g : JointDiagonalShift,
      MeasurePreserving (jointLimitTranslation (V := V) (W := W) g) Q Q := fun g =>
    ⟨jointLimitReindex_measurable _ _, hQstat JointDiagonalShift hstat' g⟩
  have hmix : JointLimitMixing (G := JointDiagonalShift) Q :=
    hQmix JointDiagonalShift hstat' hbaseMix hcond
  have hfaceE : jointDiagonalFace (W := W) F =
      jointLimitProjection (∅ : Finset (ℤ × ℤ)) ({0} : Finset (ℤ × ℤ)) ⁻¹'
        {t | t.2 ⟨0, Finset.mem_singleton_self 0⟩ ∈ F} := rfl
  have hfaceT : Tendsto (fun n => (P n).real (jointDiagonalFace F)) atTop
      (𝓝 (Q.real (jointDiagonalFace F))) := by
    rw [hfaceE]
    exact jointLimit_event_tendsto P Q hQloc' _ _ _
  have hQface : Q.real (jointDiagonalFace F) = ρ := tendsto_nhds_unique hfaceT hface
  refine ⟨Q, hQprob, hQloc', hQdata, ⟨hsm, fun E F' hE hF' =>
    jointLimit_eventMixing_of_cylinderMixing Q hsm hmix E F' hE hF'⟩,
    ⟨hQface ▸ hρ, hfaceT, ?_⟩,
    jointDiagonal_planar_ae D planar
      (fun A r b => hKplanar A (r + R A) (hR A _ (Nat.le_add_left _ _)) b) Q hQloc, ?_⟩
  · intro A C S
    obtain ⟨S', hS'⟩ := jointDiagonalFace_inter_cylinder (W := W) F A C S
    rw [hS']
    exact (jointLimit_event_tendsto P Q hQloc' A (insert (0 : ℤ × ℤ) C) S').div hfaceT
      (hQface ▸ hρ.ne')
  · intro Q' hQ'prob hQ'loc
    exact hQuniq Q' ⟨hQ'prob, hQ'loc⟩

/-- The same conclusion with the kernel hypothesis split as in the source proof: the annealed
bound `hann'` compares the finite-volume conditional law with the finite-volume restricted kernels
`Kt n A r` (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]), and the kernel law
`hlift` identifies, for large `n`, the finite-volume kernel with the planar kernel `K A r` almost
surely (`#kernel-law`: anchored lifting, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem jointDiagonal_of_annealedLocality_of_kernelLaw
    (P : ℕ → Measure (JointDiagonalConfig V W)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (hstat : ∀ (n : ℕ) (g : JointDiagonalShift),
      (P n).map (jointLimitTranslation (V := V) (W := W) g) = P n)
    (ν : Measure ((ℤ × ℤ) → V)) [hν : IsProbabilityMeasure ν]
    (hbaseConv : ∀ (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → V),
      Tendsto (fun n => P n {p | ∀ i ∈ C, p.2 i = η i}) atTop
        (𝓝 (ν {φ | ∀ i ∈ C, φ i = η i})))
    (hbaseMix : JointLimitBaseMixing (G := JointDiagonalShift) ν)
    (Good : Finset (ℤ × ℤ) → ℕ → Prop) (hgood : ∀ A, ∀ᶠ r in atTop, Good A r)
    (B : Finset (ℤ × ℤ) → ℕ → Finset (ℤ × ℤ))
    (K : (A : Finset (ℤ × ℤ)) → (r : ℕ) → Kernel (B A r → V) (A → W))
    [hK : ∀ A r, IsMarkovKernel (K A r)]
    (Kt : ℕ → (A : Finset (ℤ × ℤ)) → (r : ℕ) → Kernel (B A r → V) (A → W))
    (Ca Cc : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hann' : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), Good A r → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∫ p, jointLimitTV (jointLimitConditional (P n) A p.2)
        (Kt n A r ((B A r).restrict p.2)) ∂P n ≤ Ca * A.card * ε r + η)
    (hlift : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), Good A r → ∀ᶠ n in atTop,
      ∀ᵐ p ∂P n, Kt n A r ((B A r).restrict p.2) = K A r ((B A r).restrict p.2))
    (hcov : ∀ (f h : JointLimitCylinder (ℤ × ℤ) W) (r : ℕ) (g : JointDiagonalShift),
      (∀ a ∈ f.window, ∀ b ∈ h.window, (r : ℝ) ≤ ‖a - (b + g.toAdd)‖) →
      ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
        jointLimitConditionalCovariance (P n) f h g ≤
          Cc * f.bound * h.bound * f.window.card * ε r + η)
    (planar : W → Prop)
    (hKplanar : ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), Good A r → ∀ (b : B A r → V),
      ∀ᵐ s ∂(K A r b), ∀ x : A, planar (s x))
    (F : Set V) (ρ : ℝ) (hρ : 0 < ρ)
    (hface : Tendsto (fun n => (P n).real (jointDiagonalFace F)) atTop (𝓝 ρ)) :
    JointDiagonalLimitStatement P planar F := by
  refine jointDiagonal_of_annealedLocality P hstat ν hbaseConv hbaseMix Good hgood B K Ca Cc ε hε
    ?_ hcov planar hKplanar F ρ hρ hface
  intro A r hAr η hη
  filter_upwards [hann' A r hAr η hη, hlift A r hAr] with n h1 h2
  have he : (fun p : JointDiagonalConfig V W => jointLimitTV (jointLimitConditional (P n) A p.2)
      (K A r ((B A r).restrict p.2))) =ᵐ[P n] (fun p => jointLimitTV
        (jointLimitConditional (P n) A p.2) (Kt n A r ((B A r).restrict p.2))) := by
    filter_upwards [h2] with p hp
    rw [hp]
  rw [integral_congr_ae he]
  exact h1

end Main

/-!
## Statement — `jointDiagonal_of_annealedLocality` and `_of_kernelLaw`

Source: the proof of Corollary 6.14 [`cor:history-joint-diagonal`], applying `lem:joint-limit`
(Lemma 6.7 [`lem:joint-limit`], as `jointLimit`, `jointLimit_windowwise`). The paper runs this argument at
depth one (HMSOS), depth two (SOS) and depth three (Interface, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).

Conclusion type: `JointDiagonalLimitStatement P planar F`, i.e. there is a probability measure `Q`
on `(ℤ² → W) × (ℤ² → V)` (product sigma-algebra) with (i) `jointLimitLocally P Q`, (ii) stationarity
under all of `ℤ²` and mixing against every measurable event (cofinite separation), (iii) horizontal
conditioning: `Q(face) > 0`, `P_n(face) → Q(face)`, and the conditional probability of every
finite-window event converges, (iii') total-variation convergence and tightness of every
finite-window marginal (the countable data), (iv) `Q`-a.e. every surface datum satisfies `planar`, and (v)
uniqueness: every probability `Q'` with `jointLimitLocally P Q'` equals `Q`.

Quantifier order: the sequence `P`, the base limit `ν`, the exhausting predicate `Good`, kernels
`K`, `Kt`, the constants `Ca Cc` and the rate `ε` are fixed first; the annealed estimates are then
`∀ A r (Good A r) η > 0, ∀ᶠ n`, the covariance estimate `∀ f h r g (separated) η > 0, ∀ᶠ n`.
Constants: `Ca`, `Cc` are the source's `C` (any real numbers); `ε r` is the source's
`e^{-cβ^{3/10} r} + e^{-cRr}`, which only enters through `ε r → 0`; `β` and the perturbation are
fixed before `P`, so no dependence on them is hidden.

Premises (each is a named hypothesis, none is a source-statement premise; they are the inputs the
source proof cites) and where they come from:
* `hstat`, `hface` — `prop:physical-interface-law` (finite-volume stationarity; face probability
  `n²/N₀ → ρ₃ > 0`). Not proved in this form.
* `hbaseConv`, `hbaseMix` — Theorem 5.1 [`thm:coefficient-rg`] (mixing tiling limit). Not proved.
* `hann'`, `hcov` — `prop:interface-perturbed-conditional-locality` with
  eq. (6.29) [`eq:sos-annealed-locality`]. The torus-side kernel and its normalization are proved
  (`interfacePerturbedRestrictedKernel_of_positive_budget`, conditional on the positive-budget
  statement); the locality estimate itself is not proved in this form.
* `hlift`, `hKplanar` — `#kernel-law` (anchored lifting, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). Not proved.
Everything else — the Cauchy estimate, completeness in total variation on the countable data,
Kolmogorov extension, transfer of stationarity and mixing, mixing against all measurable events,
the horizontal-face conditioning, and the exhaustion giving planarity — is proved here or in the
`jointLimit`.

Not proved here: that the actual finite-volume interface/group laws form such a sequence `P`
(an encoder from the physical histories into the carrier, with `none` recording groups that are
not finite planar), and each premise above.

Compiled dependency queries: the `#print` lines above.
-/

end TiltedIsing.Impl
end
