-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimitCore
public import TiltedIsing.Impl.Probability.JointLimitCovariance

/-!
# Mixing of the annealed joint limit

The separation filter is `Filter.cofinite` on the translation group. On ℤ² this means
leaving every finite box, equivalently that the distance from the origin tends to infinity.
The observables used below are products of bounded base and surface cylinder functions,
the generating class used in the proof of Lemma 6.7 [`lem:joint-limit`].
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace TiltedIsing.Impl

/-- A bounded real cylinder function on a configuration space. The carrier and the entire
finite-window function are retained, including all countably many window values.
Source: Lemma 6.7 [`lem:joint-limit`]; the proof of Lemma 6.7 [`lem:joint-limit`]. -/
structure JointLimitCylinder (I Y : Type*) where
  window : Finset I
  value : (window → Y) → ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : ∀ s, |value s| ≤ bound

namespace JointLimitCylinder
variable {I Y : Type*}
/-- Evaluate the cylinder on a full configuration. -/
def eval (f : JointLimitCylinder I Y) (s : I → Y) : ℝ := f.value (f.window.restrict s)
theorem eval_bound (f : JointLimitCylinder I Y) (s : I → Y) : |f.eval s| ≤ f.bound :=
  f.bounded _
theorem measurable_eval [MeasurableSpace Y] [Countable Y] [DiscreteMeasurableSpace Y]
    (f : JointLimitCylinder I Y) : Measurable f.eval :=
  (measurable_of_countable f.value).comp (Finset.measurable_restrict _)
/-- Product of two bounded cylinders, on the union of their windows. -/
def mul (f h : JointLimitCylinder I Y) : JointLimitCylinder I Y := by
  classical
  exact {
    window := f.window ∪ h.window
    value := fun s => f.value (fun i => s ⟨i, Finset.mem_union_left _ i.property⟩) *
      h.value (fun i => s ⟨i, Finset.mem_union_right _ i.property⟩)
    bound := f.bound * h.bound
    bound_nonneg := mul_nonneg f.bound_nonneg h.bound_nonneg
    bounded := fun s => by
      rw [abs_mul]
      exact mul_le_mul (f.bounded _) (h.bounded _) (abs_nonneg _) f.bound_nonneg }
@[simp] theorem mul_eval (f h : JointLimitCylinder I Y) (s : I → Y) :
    (f.mul h).eval s = f.eval s * h.eval s := rfl
/-- Reindex a cylinder by a site map. -/
def reindex (f : JointLimitCylinder I Y) (u : I → I) : JointLimitCylinder I Y := by
  classical
  exact {
    window := f.window.image u
    value := fun s => f.value (fun i => s ⟨u i, Finset.mem_image.mpr ⟨i, i.property, rfl⟩⟩)
    bound := f.bound
    bound_nonneg := f.bound_nonneg
    bounded := fun s => f.bounded _ }
@[simp] theorem reindex_eval (f : JointLimitCylinder I Y) (u : I → I) (s : I → Y) :
    (f.reindex u).eval s = f.eval (s ∘ u) := rfl
end JointLimitCylinder

/-- The regular conditional law of the entire surface given the entire base. Countable
products of countable discrete spaces are standard Borel, so `condDistrib` applies.
Source: Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitSurfaceConditional {ι κ V W : Type*} [Countable κ] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P] :
    Kernel (ι → V) (κ → W) := by
  letI : Nonempty ((κ → W) × (ι → V)) := nonempty_of_isProbabilityMeasure P
  letI : Nonempty (κ → W) := ⟨(Classical.choice (inferInstance :
    Nonempty ((κ → W) × (ι → V)))).1⟩
  exact condDistrib Prod.fst Prod.snd P

instance jointLimitSurfaceConditional_markov {ι κ V W : Type*} [Countable κ] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P] :
    IsMarkovKernel (jointLimitSurfaceConditional P) := by
  unfold jointLimitSurfaceConditional
  infer_instance

private theorem surfaceConditional_mean {ι κ V W : Type*} [Countable κ] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (f : JointLimitCylinder κ W) :
    (fun p => ∫ s, f.eval s ∂jointLimitSurfaceConditional P p.2) =ᵐ[P]
      (fun p => ∫ s, f.value s ∂jointLimitConditional P f.window p.2) := by
  let : Nonempty ((κ → W) × (ι → V)) := nonempty_of_isProbabilityMeasure P
  let : Nonempty (κ → W) := ⟨(Classical.choice (inferInstance :
    Nonempty ((κ → W) × (ι → V)))).1⟩
  let : Nonempty (f.window → W) := ⟨f.window.restrict (Classical.choice
    (inferInstance : Nonempty (κ → W)))⟩
  have h := condDistrib_comp (μ := P) (X := Prod.snd) (Y := Prod.fst)
    measurable_snd.aemeasurable measurable_fst.aemeasurable
    (Finset.measurable_restrict f.window)
  have hh := ae_of_ae_map measurable_snd.aemeasurable h
  filter_upwards [hh] with p hp
  change (∫ s, f.eval s ∂condDistrib Prod.fst Prod.snd P p.2) =
    ∫ s, f.value s ∂condDistrib (f.window.restrict ∘ Prod.fst) Prod.snd P p.2
  rw [hp, Kernel.map_apply _ (Finset.measurable_restrict _)]
  exact (integral_map_of_stronglyMeasurable (Finset.measurable_restrict _)
    (measurable_of_countable f.value).stronglyMeasurable).symm

/-- Expected absolute conditional covariance, using a regular conditional law, with
translation acting on the second surface observable. Source: Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitConditionalCovariance {G ι κ V W : Type*} [Group G]
    [MulAction G κ] [Countable κ] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (f h : JointLimitCylinder κ W) (g : G) : ℝ :=
  ∫ p, |jointLimitCovariance (jointLimitSurfaceConditional P p.2) f.eval
    (fun s => h.eval (s ∘ fun i => g⁻¹ • i))| ∂P

/-- The source's iterated conditional covariance limit. Because the integrals are
nonnegative and bounded, this iterated eventual formulation is equivalent to
`lim_{g → cofinite} limsup_{n → ∞} E |cov(F,G ∘ τ_g | φ_n)| = 0`.
There is no uniformity in `n` or in the observable windows added to the hypothesis.
Source: Lemma 6.7 [`lem:joint-limit`]. -/
def JointLimitConditionalMixing {G ι κ V W : Type*} [Group G]
    [MulAction G κ] [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) : Prop :=
  ∀ (f h : JointLimitCylinder κ W) (ε : ℝ), 0 < ε →
    ∀ᶠ g : G in cofinite, ∀ᶠ n in atTop,
      letI := D.probability n
      jointLimitConditionalCovariance (D.P n) f h g ≤ ε

/-- Mixing of the base on bounded cylinder functions, with separation tending to the
cofinite filter. Source: Lemma 6.7 [`lem:joint-limit`]. -/
def JointLimitBaseMixing {G ι V : Type*} [Group G] [MulAction G ι]
    [MeasurableSpace V] (ν : Measure (ι → V)) : Prop :=
  ∀ f h : JointLimitCylinder ι V,
    Tendsto (fun g : G => jointLimitCovariance ν f.eval
      (fun s => h.eval (s ∘ fun i => g⁻¹ • i))) cofinite (𝓝 0)

/-- Joint mixing tested on the generating products of bounded base and surface cylinder
functions, precisely the determining class in the proof of Lemma 6.7 [`lem:joint-limit`]. In particular this
includes indicator functions of cylinder rectangles, a generating π-system.
Separation means leaving every finite set of translations. -/
def JointLimitProductMixing {G ι κ V W : Type*} [Group G] [MulAction G ι] [MulAction G κ]
    [MeasurableSpace V] [MeasurableSpace W]
    (Q : Measure ((κ → W) × (ι → V))) : Prop :=
  ∀ (a b : JointLimitCylinder ι V) (f h : JointLimitCylinder κ W),
    Tendsto (fun g : G => jointLimitCovariance Q
      (fun p => a.eval p.2 * f.eval p.1)
      (fun p => b.eval (p.2 ∘ fun i => g⁻¹ • i) *
        h.eval (p.1 ∘ fun i => g⁻¹ • i))) cofinite (𝓝 0)

section Tools
variable {ι κ V W : Type*} [Countable ι] [Countable κ] [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

/-- The finite-base kernel expectation is a bounded base cylinder. -/
def JointLimitHypotheses.kernelMean (D : JointLimitHypotheses ι κ V W)
    (f : JointLimitCylinder κ W) (r : ℕ) : JointLimitCylinder ι V := by
  letI := D.markov f.window r
  exact {
    window := D.B f.window r
    value := fun s => ∫ t, f.value t ∂D.K f.window r s
    bound := f.bound
    bound_nonneg := f.bound_nonneg
    bounded := fun s => jointLimit_integral_bound _ _ _ f.bounded }

omit [Countable ι] [Countable κ] in
/-- Local convergence gives convergence of expectations of bounded product cylinders. -/
theorem jointLimit_productIntegral_tendsto
    (P : ℕ → Measure ((κ → W) × (ι → V))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hl : jointLimitLocally P Q) (a : JointLimitCylinder ι V) (f : JointLimitCylinder κ W) :
    Tendsto (fun n => ∫ p, a.eval p.2 * f.eval p.1 ∂P n) atTop
      (𝓝 (∫ p, a.eval p.2 * f.eval p.1 ∂Q)) := by
  exact jointLimit_windowIntegral_tendsto P Q hl f.window a.window
    (fun s => a.value s.2 * f.value s.1) (mul_nonneg a.bound_nonneg f.bound_nonneg)
    (fun s => by
      rw [abs_mul]
      exact mul_le_mul (a.bounded _) (f.bounded _) (abs_nonneg _) a.bound_nonneg)

omit [Countable ι] [Countable κ] in
/-- Local convergence also gives convergence of covariances of product cylinders. -/
theorem jointLimit_productCovariance_tendsto
    (P : ℕ → Measure ((κ → W) × (ι → V))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hl : jointLimitLocally P Q) (a b : JointLimitCylinder ι V)
    (f h : JointLimitCylinder κ W) :
    Tendsto (fun n => jointLimitCovariance (P n) (fun p => a.eval p.2 * f.eval p.1)
      (fun p => b.eval p.2 * h.eval p.1)) atTop
      (𝓝 (jointLimitCovariance Q (fun p => a.eval p.2 * f.eval p.1)
        (fun p => b.eval p.2 * h.eval p.1))) := by
  have hprod := jointLimit_productIntegral_tendsto P Q hl (a.mul b) (f.mul h)
  have hprod' : Tendsto (fun n => ∫ p, (a.eval p.2*f.eval p.1)*(b.eval p.2*h.eval p.1) ∂P n)
      atTop (𝓝 (∫ p, (a.eval p.2*f.eval p.1)*(b.eval p.2*h.eval p.1) ∂Q)) := by
    simpa only [JointLimitCylinder.mul_eval, mul_assoc, mul_left_comm, mul_comm] using hprod
  exact hprod'.sub ((jointLimit_productIntegral_tendsto P Q hl a f).mul
    (jointLimit_productIntegral_tendsto P Q hl b h))

/-- Base cylinder covariance converges from the assumed local base convergence. -/
theorem JointLimitHypotheses.baseCovariance_tendsto (D : JointLimitHypotheses ι κ V W)
    (a b : JointLimitCylinder ι V) :
    Tendsto (fun n => jointLimitCovariance (D.P n) (fun p => a.eval p.2)
      (fun p => b.eval p.2)) atTop
      (𝓝 (jointLimitCovariance D.baseLimit a.eval b.eval)) := by
  have ht (f : JointLimitCylinder ι V) :=
    D.baseIntegral_tendsto f.window f.value f.bound_nonneg f.bounded
  exact (ht (a.mul b)).sub ((ht a).mul (ht b))

/-- The annealed mean approximation for the full conditional law is derived from the
finite-window annealed TV hypothesis. -/
theorem JointLimitHypotheses.surfaceMean_approximation (D : JointLimitHypotheses ι κ V W)
    (f : JointLimitCylinder κ W) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      letI := D.probability n
      (∫ p, |(∫ s, f.eval s ∂jointLimitSurfaceConditional (D.P n) p.2) -
        (D.kernelMean f r).eval p.2| ∂D.P n) ≤ f.bound * (D.delta f.window r + ε) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  filter_upwards [D.conditionalMean_approximation f.window r f.value
    f.bound_nonneg f.bounded ε hε] with n hn
  have heq := surfaceConditional_mean (D.P n) f
  have hi : (∫ p, |(∫ s, f.eval s ∂jointLimitSurfaceConditional (D.P n) p.2) -
      (D.kernelMean f r).eval p.2| ∂D.P n) =
      ∫ p, |(∫ s, f.value s ∂jointLimitConditional (D.P n) f.window p.2) -
        (D.kernelMean f r).eval p.2| ∂D.P n := by
    apply integral_congr_ae
    filter_upwards [heq] with p hp
    rw [hp]
  exact hi ▸ hn

/-- Base translation is an invertible measurable reindexing. -/
def jointLimitBaseTranslation {G : Type*} [Group G] [MulAction G ι] (g : G) :
    (ι → V) ≃ᵐ (ι → V) where
  toFun s := s ∘ fun i => g⁻¹ • i
  invFun s := s ∘ fun i => g • i
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp
  measurable_toFun := Measurable.of_eval (fun i => measurable_pi_apply _)
  measurable_invFun := Measurable.of_eval (fun i => measurable_pi_apply _)

omit [Countable ι] [Countable V] [DiscreteMeasurableSpace V] in
private theorem surfaceConditional_mean_translated {G : Type*} [Group G]
    [MulAction G ι] [MulAction G κ]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (h : JointLimitCylinder κ W) (g : G)
    (hstat : P.map (jointLimitTranslation g) = P) :
    (fun p => ∫ s, h.eval (s ∘ fun i => g⁻¹ • i) ∂jointLimitSurfaceConditional P p.2) =ᵐ[P]
      (fun p => ∫ s, h.value s ∂jointLimitConditional P h.window
        (jointLimitBaseTranslation g p.2)) := by
  let : Nonempty ((κ → W) × (ι → V)) := nonempty_of_isProbabilityMeasure P
  let : Nonempty (κ → W) := ⟨(Classical.choice (inferInstance :
    Nonempty ((κ → W) × (ι → V)))).1⟩
  let : Nonempty (h.window → W) := ⟨h.window.restrict (Classical.choice
    (inferInstance : Nonempty (κ → W)))⟩
  let u : (κ → W) → (h.window → W) :=
    fun s => h.window.restrict (s ∘ fun i => g⁻¹ • i)
  have hu : Measurable u := (Finset.measurable_restrict _).comp
    (Measurable.of_eval (fun i => measurable_pi_apply _))
  have hm := ae_of_ae_map measurable_snd.aemeasurable
    (condDistrib_comp (μ := P) (X := Prod.snd) (Y := Prod.fst)
      measurable_snd.aemeasurable measurable_fst.aemeasurable hu)
  have hs := jointLimit_condDistrib_stationary P Prod.snd
    (fun p => h.window.restrict p.1) measurable_snd
    ((Finset.measurable_restrict _).comp measurable_fst)
    (jointLimitTranslation g) (jointLimitReindex_measurable _ _) hstat
    (jointLimitBaseTranslation g) rfl
  filter_upwards [hm, hs] with p hp hps
  have he : (∫ s, h.eval (s ∘ fun i => g⁻¹ • i) ∂jointLimitSurfaceConditional P p.2) =
      ∫ s, h.value s ∂condDistrib (u ∘ Prod.fst) Prod.snd P p.2 := by
    rw [hp, Kernel.map_apply _ hu]
    exact (integral_map_of_stronglyMeasurable hu
      (measurable_of_countable h.value).stronglyMeasurable).symm
  exact he.trans (congrArg (fun μ => ∫ s, h.value s ∂μ) hps)

/-- Stationarity gives the same mean error for every translation of a fixed cylinder. -/
theorem JointLimitHypotheses.surfaceMean_translatedApproximation {G : Type*} [Group G]
    [MulAction G ι] [MulAction G κ] (D : JointLimitHypotheses ι κ V W)
    (hstat : ∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation g) = D.P n)
    (h : JointLimitCylinder κ W) (g : G) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      letI := D.probability n
      (∫ p, |(∫ s, h.eval (s ∘ fun i => g⁻¹ • i)
          ∂jointLimitSurfaceConditional (D.P n) p.2) -
        (D.kernelMean h r).eval (p.2 ∘ fun i => g⁻¹ • i)| ∂D.P n) ≤
          h.bound * (D.delta h.window r + ε) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  filter_upwards [D.conditionalMean_translatedApproximation h.window r h.value
    h.bound_nonneg h.bounded (jointLimitTranslation g) (jointLimitReindex_measurable _ _)
    (jointLimitBaseTranslation g) (fun _ => rfl) (fun n => hstat n g) ε hε] with n hn
  have heq := surfaceConditional_mean_translated (D.P n) h g (hstat n g)
  have hi : (∫ p, |(∫ s, h.eval (s ∘ fun i => g⁻¹ • i)
          ∂jointLimitSurfaceConditional (D.P n) p.2) -
        (D.kernelMean h r).eval (p.2 ∘ fun i => g⁻¹ • i)| ∂D.P n) =
      ∫ p, |(∫ s, h.value s ∂jointLimitConditional (D.P n) h.window
        (jointLimitBaseTranslation g p.2)) -
        (D.kernelMean h r).eval (p.2 ∘ fun i => g⁻¹ • i)| ∂D.P n := by
    apply integral_congr_ae
    filter_upwards [heq] with p hp
    rw [hp]
  exact hi ▸ hn

/-- Fixed-radius covariance replacement, derived from the conditional covariance and
annealed TV hypotheses. The error constants do not depend on translation. -/
theorem JointLimitHypotheses.covariance_replacement {G : Type*} [Group G]
    [MulAction G ι] [MulAction G κ] (D : JointLimitHypotheses ι κ V W)
    (hstat : ∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation g) = D.P n)
    (a b : JointLimitCylinder ι V) (f h : JointLimitCylinder κ W)
    (g : G) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      letI := D.probability n
      |jointLimitCovariance (D.P n) (fun p => a.eval p.2*f.eval p.1)
        (fun p => b.eval (p.2 ∘ fun i => g⁻¹ • i)*h.eval (p.1 ∘ fun i => g⁻¹ • i)) -
        jointLimitCovariance (D.P n)
          (fun p => (a.mul (D.kernelMean f r)).eval p.2)
          (fun p => (b.mul (D.kernelMean h r)).eval (p.2 ∘ fun i => g⁻¹ • i))| ≤
        a.bound*b.bound*jointLimitConditionalCovariance (D.P n) f h g +
          (2*a.bound*b.bound*f.bound*h.bound)*
            (D.delta f.window r+D.delta h.window r+2*ε) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  filter_upwards [D.surfaceMean_approximation f r ε hε,
    D.surfaceMean_translatedApproximation hstat h g r ε hε] with n hfn hhn
  let K := jointLimitSurfaceConditional (D.P n)
  let bg := b.reindex (fun i => g⁻¹ • i)
  let hg := h.reindex (fun i => g⁻¹ • i)
  let k := D.kernelMean f r
  let l := (D.kernelMean h r).reindex (fun i => g⁻¹ • i)
  have hm (v : JointLimitCylinder κ W) : Measurable (fun p => ∫ s, v.eval s ∂K p) :=
    (v.measurable_eval.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hmap (v : JointLimitCylinder κ W) (w : JointLimitCylinder ι V) :
      (∫ p, |(∫ s, v.eval s ∂K p)-w.eval p| ∂(D.P n).map Prod.snd) =
        ∫ p, |(∫ s, v.eval s ∂K p.2)-w.eval p.2| ∂D.P n :=
    integral_map_of_stronglyMeasurable measurable_snd
      (continuous_abs.measurable.comp ((hm v).sub w.measurable_eval)).stronglyMeasurable
  have hef : (∫ p, |(∫ s, f.eval s ∂K p)-k.eval p| ∂(D.P n).map Prod.snd) ≤
      f.bound*(D.delta f.window r+ε) := by rw [hmap]; exact hfn
  have heh : (∫ p, |(∫ s, hg.eval s ∂K p)-l.eval p| ∂(D.P n).map Prod.snd) ≤
      h.bound*(D.delta h.window r+ε) := by rw [hmap]; exact hhn
  have he := jointLimit_disintegrated_replacement ((D.P n).map Prod.snd) K
    a.eval bg.eval f.eval hg.eval k.eval l.eval
    a.measurable_eval bg.measurable_eval f.measurable_eval hg.measurable_eval
    k.measurable_eval l.measurable_eval
    a.bound_nonneg b.bound_nonneg f.bound_nonneg h.bound_nonneg
    a.eval_bound bg.eval_bound f.eval_bound hg.eval_bound k.eval_bound l.eval_bound hef heh
  have hdis : ((D.P n).map Prod.snd) ⊗ₘ K = (D.P n).map Prod.swap := by
    let : Nonempty ((κ → W) × (ι → V)) := nonempty_of_isProbabilityMeasure (D.P n)
    let : Nonempty (κ → W) := ⟨(Classical.choice (inferInstance :
      Nonempty ((κ → W) × (ι → V)))).1⟩
    exact compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hcm : Measurable (fun p => |jointLimitCovariance (K p) f.eval hg.eval|) := by
    apply continuous_abs.measurable.comp
    exact ((f.measurable_eval.mul hg.measurable_eval).stronglyMeasurable.integral_kernel
      (κ := K)).measurable.sub ((hm f).mul (hm hg))
  rw [hdis, jointLimit_covariance_map _ Prod.swap measurable_swap
    (fun p => a.eval p.1*f.eval p.2) (fun p => bg.eval p.1*hg.eval p.2)
    ((a.measurable_eval.comp measurable_fst).mul (f.measurable_eval.comp measurable_snd))
    ((bg.measurable_eval.comp measurable_fst).mul (hg.measurable_eval.comp measurable_snd)),
    jointLimit_covariance_map _ Prod.snd measurable_snd
      (fun p => a.eval p*k.eval p) (fun p => bg.eval p*l.eval p)
      (a.measurable_eval.mul k.measurable_eval) (bg.measurable_eval.mul l.measurable_eval),
    integral_map_of_stronglyMeasurable measurable_snd hcm.stronglyMeasurable] at he
  convert he using 1
  · rfl
  · change a.bound*b.bound*jointLimitConditionalCovariance (D.P n) f h g + _ =
      a.bound*b.bound*jointLimitConditionalCovariance (D.P n) f h g + _
    ring

end Tools

end TiltedIsing.Impl
end
