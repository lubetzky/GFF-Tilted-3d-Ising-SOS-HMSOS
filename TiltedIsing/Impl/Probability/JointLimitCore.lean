-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Windowwise limits of countable discrete laws

The total-variation argument for Lemma 6.7 [`lem:joint-limit`]. On a countable
discrete space, a law is represented by its nonnegative summable mass function, and the total
variation distance is the `L¹` distance of those mass functions.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Topology lp

universe u v

namespace TiltedIsing.Impl

/-- Total variation on a countable discrete space, in the full `ℓ¹` convention (range
`[0, 2]` for probability measures). This is the convention used for the annealed hypothesis in
Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitTV {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  ∑' a, |μ.real {a} - ν.real {a}|

/-- The restriction of a surface/base configuration to windows `A` and `C`, as in
the proof of Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitProjection {ι κ V W : Type*} (A : Finset κ) (C : Finset ι)
    (p : (κ → W) × (ι → V)) : (A → W) × (C → V) :=
  (A.restrict p.1, C.restrict p.2)

/-- The actual joint-window marginal of a coupling; see the proof of Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitWindowLaw {ι κ V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) (A : Finset κ) (C : Finset ι) :
    Measure ((A → W) × (C → V)) :=
  P.map (jointLimitProjection A C)

theorem jointLimitProjection_measurable {ι κ V W : Type*}
    [MeasurableSpace V] [MeasurableSpace W] (A : Finset κ) (C : Finset ι) :
    Measurable (jointLimitProjection (V := V) (W := W) A C) := by
  exact ((Finset.measurable_restrict A).comp measurable_fst).prodMk
    ((Finset.measurable_restrict C).comp measurable_snd)

instance jointLimitWindowLaw_probability {ι κ V W : Type*}
    [MeasurableSpace V] [MeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (A : Finset κ) (C : Finset ι) : IsProbabilityMeasure (jointLimitWindowLaw P A C) := by
  unfold jointLimitWindowLaw
  infer_instance

/-- A regular conditional distribution of the surface window given the entire base
configuration. The nonempty target instance is derived from the probability coupling, rather
than assumed separately. Source: Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitConditional {ι κ V W : Type*} [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P] (A : Finset κ) :
    Kernel (ι → V) (A → W) := by
  letI : Nonempty ((κ → W) × (ι → V)) := nonempty_of_isProbabilityMeasure P
  letI : Nonempty (A → W) := ⟨A.restrict (Classical.choice (inferInstance : Nonempty ((κ → W) × (ι → V)))).1⟩
  exact condDistrib (fun p => A.restrict p.1) Prod.snd P

instance jointLimitConditional_isMarkov {ι κ V W : Type*} [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P] (A : Finset κ) :
    IsMarkovKernel (jointLimitConditional P A) := by
  unfold jointLimitConditional
  infer_instance

/-- The conditional surface law disintegrates the actual coupling. It is derived from
`condDistrib`, rather than included among the hypotheses. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimitConditional_compProd {ι κ V W : Type*} [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P] (A : Finset κ) :
    (P.map Prod.snd) ⊗ₘ jointLimitConditional P A =
      P.map (fun p => (p.2, A.restrict p.1)) := by
  let : Nonempty ((κ → W) × (ι → V)) := nonempty_of_isProbabilityMeasure P
  let : Nonempty (A → W) :=
    ⟨A.restrict (Classical.choice (inferInstance : Nonempty ((κ → W) × (ι → V)))).1⟩
  unfold jointLimitConditional
  exact compProd_map_condDistrib measurable_snd.aemeasurable
    (((Finset.measurable_restrict A).comp measurable_fst).aemeasurable)

/-- The concrete hypotheses of `lem:joint-limit`, with no derived approximation estimates
or continuity assumptions. Local base convergence has exactly the cylinder-probability form
of `ConvergesLocally`. The eventual upper bound is the bounded real limsup formulation of the
source's annealed conditional-TV hypothesis. Source: Lemma 6.7 [`lem:joint-limit`]. -/
structure JointLimitHypotheses (ι κ V W : Type*) [Countable ι] [Countable κ]
    [Countable V] [Countable W] [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] where
  P : ℕ → Measure ((κ → W) × (ι → V))
  probability : ∀ n, IsProbabilityMeasure (P n)
  baseLimit : Measure (ι → V)
  baseProbability : IsProbabilityMeasure baseLimit
  baseConverges : ∀ (C : Finset ι) (η : ι → V),
    Tendsto (fun n => P n {p | ∀ i ∈ C, p.2 i = η i}) atTop
      (𝓝 (baseLimit {φ | ∀ i ∈ C, φ i = η i}))
  B : Finset κ → ℕ → Finset ι
  K : (A : Finset κ) → (r : ℕ) → Kernel (B A r → V) (A → W)
  markov : ∀ A r, IsMarkovKernel (K A r)
  delta : Finset κ → ℕ → ℝ
  delta_zero : ∀ A, Tendsto (delta A) atTop (𝓝 0)
  annealed : ∀ A r ε, 0 < ε → ∀ᶠ n in atTop,
    letI := probability n
    (∫ p, jointLimitTV (jointLimitConditional (P n) A p.2)
      (K A r ((B A r).restrict p.2)) ∂P n) ≤ delta A r + ε

private theorem jointLimit_mass_hasSum {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    HasSum (fun a => μ.real {a}) 1 := by
  have h := ENNReal.hasSum_toReal μ.toPMF.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq (fun a => μ.toPMF.apply_ne_top a), μ.toPMF.tsum_coe] at h
  simpa [Measure.real, Measure.toPMF_apply] using h

private def countableDiscreteLawSet (α : Type*) : Set ℓ¹(α, ℝ) :=
  {f | (∀ a, 0 ≤ f a) ∧ ∑' a, f a = 1}

private theorem countableDiscreteLawSet_isClosed (α : Type*) :
    IsClosed (countableDiscreteLawSet α) := by
  have hpos : IsClosed {f : ℓ¹(α, ℝ) | ∀ a, 0 ≤ f a} :=
    by
      simpa only [Set.ofPred_forall] using
        (isClosed_iInter fun a : α => isClosed_le (continuous_const (y := (0 : ℝ)))
          (lp.lipschitzWith_one_eval (E := fun _ : α => ℝ) 1 a).continuous)
  exact hpos.inter (isClosed_eq (lp.tsumCLM ℝ α ℝ).continuous continuous_const)

private abbrev CountableDiscreteLaw (α : Type*) :=
  {f : ℓ¹(α, ℝ) // f ∈ countableDiscreteLawSet α}

private instance countableDiscreteLaw_complete (α : Type*) :
    CompleteSpace (CountableDiscreteLaw α) := by
  let : IsClosed (countableDiscreteLawSet α) := countableDiscreteLawSet_isClosed α
  exact IsClosed.completeSpace_coe

private def countableDiscreteLawOfMeasure {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ] : CountableDiscreteLaw α := by
  refine ⟨⟨fun a => μ.real {a}, ?_⟩, ?_⟩
  · apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (measureReal_nonneg : 0 ≤ μ.real {_})] using
      (jointLimit_mass_hasSum μ).summable
  · exact ⟨fun _ => measureReal_nonneg, (jointLimit_mass_hasSum μ).tsum_eq⟩

private def CountableDiscreteLaw.toPMF {α : Type*} (f : CountableDiscreteLaw α) : PMF α := by
  refine ⟨fun a => ENNReal.ofReal (f.val a), ENNReal.summable.hasSum_iff.mpr ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg f.property.1 f.val.2.summable_of_one,
    f.property.2, ENNReal.ofReal_one]

private theorem CountableDiscreteLaw.real_toMeasure {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : CountableDiscreteLaw α) (a : α) : f.toPMF.toMeasure.real {a} = f.val a := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  exact ENNReal.toReal_ofReal (f.property.1 a)

private theorem countableDiscreteLaw_dist {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dist (countableDiscreteLawOfMeasure μ) (countableDiscreteLawOfMeasure ν) =
      jointLimitTV μ ν := by
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(countableDiscreteLawOfMeasure μ).val -
    (countableDiscreteLawOfMeasure ν).val‖ = _
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, lp.coeFn_sub,
    Pi.sub_apply, Real.norm_eq_abs]
  rfl

private theorem jointLimitTV_summable {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Summable (fun a => |μ.real {a} - ν.real {a}|) :=
  ((jointLimit_mass_hasSum μ).summable.sub (jointLimit_mass_hasSum ν).summable).abs

private theorem jointLimitTV_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ jointLimitTV μ ν := tsum_nonneg (fun _ => abs_nonneg _)

private theorem jointLimitTV_le_two {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jointLimitTV μ ν ≤ 2 := by
  calc
    jointLimitTV μ ν ≤ ∑' a, (μ.real {a} + ν.real {a}) :=
      (jointLimitTV_summable μ ν).tsum_le_tsum (fun a => by
        have hμ : 0 ≤ μ.real {a} := measureReal_nonneg
        have hν : 0 ≤ ν.real {a} := measureReal_nonneg
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
        ((jointLimit_mass_hasSum μ).summable.add (jointLimit_mass_hasSum ν).summable)
    _ = 2 := by
      rw [(jointLimit_mass_hasSum μ).summable.tsum_add
        (jointLimit_mass_hasSum ν).summable,
        (jointLimit_mass_hasSum μ).tsum_eq, (jointLimit_mass_hasSum ν).tsum_eq]
      norm_num

private theorem jointLimitTV_ofReal {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (jointLimitTV μ ν) = ∑' a, ‖μ.real {a} - ν.real {a}‖ₑ := by
  rw [jointLimitTV, ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
    (jointLimitTV_summable μ ν)]
  simp only [← Real.norm_eq_abs, ofReal_norm]

private theorem jointLimitTV_kernel_measurable {α β : Type*} [Countable β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (K L : Kernel α β) [IsMarkovKernel K] [IsMarkovKernel L] :
    Measurable (fun a => jointLimitTV (K a) (L a)) := by
  have hm : Measurable (fun a => ∑' b, ‖(K a).real {b} - (L a).real {b}‖ₑ) :=
    Measurable.tsum (fun b =>
      ((K.measurable_coe (measurableSet_singleton b)).ennreal_toReal.sub
        (L.measurable_coe (measurableSet_singleton b)).ennreal_toReal).enorm)
  have heq : (fun a => jointLimitTV (K a) (L a)) =
      (fun a => (∑' b, ‖(K a).real {b} - (L a).real {b}‖ₑ).toReal) := by
    funext a
    rw [← jointLimitTV_ofReal, ENNReal.toReal_ofReal (jointLimitTV_nonneg _ _)]
  rw [heq]
  exact hm.ennreal_toReal

private theorem jointLimitTV_kernel_integrable {α β : Type*} [Countable β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) [IsFiniteMeasure μ]
    (K L : Kernel α β) [IsMarkovKernel K] [IsMarkovKernel L] :
    Integrable (fun a => jointLimitTV (K a) (L a)) μ := by
  apply Integrable.mono' (integrable_const (2 : ℝ))
    (jointLimitTV_kernel_measurable K L).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (jointLimitTV_nonneg _ _)]
  exact jointLimitTV_le_two _ _

private theorem jointLimit_kernel_atom_integrable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) [IsFiniteMeasure μ] (K : Kernel α β) [IsMarkovKernel K] (b : β) :
    Integrable (fun a => (K a).real {b}) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (K.measurable_coe (measurableSet_singleton b)).ennreal_toReal.aestronglyMeasurable
  filter_upwards with a
  change ‖(K a).real {b}‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem jointLimit_kernel_atom {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) [IsProbabilityMeasure μ] (K : Kernel α β) [IsMarkovKernel K] (b : β) :
    (K ∘ₘ μ).real {b} = ∫ a, (K a).real {b} ∂μ := by
  rw [Measure.real, Measure.bind_apply (measurableSet_singleton b) K.aemeasurable]
  exact (integral_toReal (K.measurable_coe (measurableSet_singleton b)).aemeasurable
    (Filter.Eventually.of_forall (fun a => measure_lt_top (K a) {b}))).symm

/-- Averaging two conditional laws over the same base measure contracts their expected
countable total variation. This is a helper for the joint-law replacement estimate in
the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimitTV_comp_le_integral {α β : Type*} [Countable β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (K L : Kernel α β) [IsMarkovKernel K] [IsMarkovKernel L] :
    jointLimitTV (K ∘ₘ μ) (L ∘ₘ μ) ≤ ∫ a, jointLimitTV (K a) (L a) ∂μ := by
  apply (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg (fun _ => jointLimitTV_nonneg _ _))).mp
  rw [jointLimitTV_ofReal,
    ofReal_integral_eq_lintegral_ofReal (jointLimitTV_kernel_integrable μ K L)
      (Filter.Eventually.of_forall (fun _ => jointLimitTV_nonneg _ _))]
  simp_rw [jointLimitTV_ofReal, jointLimit_kernel_atom,
    ← integral_sub (jointLimit_kernel_atom_integrable μ K _)
      (jointLimit_kernel_atom_integrable μ L _)]
  calc
    ∑' b, ‖∫ a, (K a).real {b} - (L a).real {b} ∂μ‖ₑ ≤
        ∑' b, ∫⁻ a, ‖(K a).real {b} - (L a).real {b}‖ₑ ∂μ :=
      ENNReal.tsum_le_tsum (fun _ => enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ a, ∑' b, ‖(K a).real {b} - (L a).real {b}‖ₑ ∂μ := by
      exact (lintegral_tsum (fun b =>
        ((K.measurable_coe (measurableSet_singleton b)).ennreal_toReal.sub
          (L.measurable_coe (measurableSet_singleton b)).ennreal_toReal).enorm.aemeasurable)).symm

/-- Contraction under a fixed Markov kernel on countable discrete spaces. This is derived
from the atom formula, with no continuity premise. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimitTV_kernel_contraction {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : Kernel α β) [IsMarkovKernel K] :
    jointLimitTV (K ∘ₘ μ) (K ∘ₘ ν) ≤ jointLimitTV μ ν := by
  have hs (ρ : Measure α) [IsProbabilityMeasure ρ] (b : β) :
      Summable (fun a => ρ.real {a} * (K a).real {b}) :=
    (jointLimit_mass_hasSum ρ).summable.of_nonneg_of_le
      (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ => mul_le_of_le_one_right measureReal_nonneg measureReal_le_one)
  have hd (b : β) : (K ∘ₘ μ).real {b} - (K ∘ₘ ν).real {b} =
      ∑' a, (μ.real {a} - ν.real {a}) * (K a).real {b} := by
    rw [jointLimit_kernel_atom, jointLimit_kernel_atom,
      integral_countable (jointLimit_kernel_atom_integrable μ K b),
      integral_countable (jointLimit_kernel_atom_integrable ν K b)]
    simp only [smul_eq_mul]
    rw [← (hs μ b).tsum_sub (hs ν b)]
    apply tsum_congr
    intro a
    ring
  have hmass a : ∑' b, ENNReal.ofReal ((K a).real {b}) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg)
      (jointLimit_mass_hasSum (K a)).summable,
      (jointLimit_mass_hasSum (K a)).tsum_eq, ENNReal.ofReal_one]
  apply (ENNReal.ofReal_le_ofReal_iff (jointLimitTV_nonneg μ ν)).mp
  rw [jointLimitTV_ofReal, jointLimitTV_ofReal]
  simp_rw [hd]
  calc
    ∑' b, ‖∑' a, (μ.real {a} - ν.real {a}) * (K a).real {b}‖ₑ ≤
        ∑' b, ∑' a, ‖(μ.real {a} - ν.real {a}) * (K a).real {b}‖ₑ :=
      ENNReal.tsum_le_tsum (fun _ => enorm_tsum_le_tsum_enorm)
    _ = ∑' a, ‖μ.real {a} - ν.real {a}‖ₑ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro a
      simp_rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (measureReal_nonneg : 0 ≤ (K a).real {_})]
      rw [ENNReal.tsum_mul_left, hmass, mul_one]

private theorem jointLimitTV_prod_deterministic {α β γ : Type*} [Countable β] [Countable γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (K L : Kernel α β) [IsMarkovKernel K] [IsMarkovKernel L]
    (q : α → γ) (hq : Measurable q) (a : α) :
    jointLimitTV ((K ×ₖ Kernel.deterministic q hq) a)
      ((L ×ₖ Kernel.deterministic q hq) a) = jointLimitTV (K a) (L a) := by
  classical
  have hatom (J : Kernel α β) [IsMarkovKernel J] (s : β) (t : γ) :
      ((J ×ₖ Kernel.deterministic q hq) a).real {(s, t)} =
        if t = q a then (J a).real {s} else 0 := by
    rw [Measure.real, ← Set.singleton_prod_singleton, Kernel.prod_apply_prod]
    by_cases ht : t = q a
    · subst t
      simp [Kernel.deterministic_apply, Measure.real]
    · simp [Kernel.deterministic_apply, ht, Ne.symm ht]
  unfold jointLimitTV
  rw [(jointLimitTV_summable ((K ×ₖ Kernel.deterministic q hq) a)
    ((L ×ₖ Kernel.deterministic q hq) a)).tsum_prod]
  apply tsum_congr
  intro s
  simp_rw [hatom]
  rw [tsum_eq_single (q a)]
  · simp
  · intro b hb
    simp [hb]

private theorem jointLimit_prod_comp {α β γ : Type*} [Countable β] [Countable γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Kernel α β) [IsMarkovKernel K] (q : α → γ) (hq : Measurable q) :
    (K ×ₖ Kernel.deterministic q hq) ∘ₘ μ =
      (μ ⊗ₘ K).map (fun p => (p.2, q p.1)) := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨s, t⟩
  rw [Measure.bind_apply (measurableSet_singleton (s, t)) (Kernel.aemeasurable _),
    Measure.map_apply (show Measurable (fun p : α × β => (p.2, q p.1)) from
      measurable_snd.prodMk (hq.comp measurable_fst))
      (measurableSet_singleton (s, t)),
    Measure.compProd_apply (s := (fun p : α × β => (p.2, q p.1)) ⁻¹' {(s, t)})
      ((show Measurable (fun p : α × β => (p.2, q p.1)) from
        measurable_snd.prodMk (hq.comp measurable_fst)) (measurableSet_singleton (s, t)))]
  apply lintegral_congr
  intro a
  rw [← Set.singleton_prod_singleton, Kernel.prod_apply_prod]
  by_cases ht : t = q a
  · subst t
    have hs : Prod.mk a ⁻¹' ((fun p : α × β => (p.2, q p.1)) ⁻¹' ({s} ×ˢ {q a})) = {s} := by
      ext b
      simp
    rw [hs]
    simp [Kernel.deterministic_apply]
  · have hempty : Prod.mk a ⁻¹' ((fun p : α × β => (p.2, q p.1)) ⁻¹' ({s} ×ˢ {t})) = ∅ := by
      ext b
      simp [Ne.symm ht]
    have hempty' : Prod.mk a ⁻¹' ((fun p : α × β => (p.2, q p.1)) ⁻¹' {(s, t)}) = ∅ := by
      simpa only [Set.singleton_prod_singleton] using hempty
    simp [Kernel.deterministic_apply, Ne.symm ht, hempty']

/-- The expected conditional-TV bound implies the joint-window replacement bound.
The estimate is a theorem about disintegration of the concrete coupling, rather than a field
of its hypotheses. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_windowReplacement {ι κ V W : Type*} [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (A : Finset κ) (C B : Finset ι) (K : Kernel (B → V) (A → W)) [IsMarkovKernel K] :
    jointLimitTV (jointLimitWindowLaw P A C)
      (((K.comap (B.restrict : (ι → V) → (B → V)) (Finset.measurable_restrict B)) ×ₖ
        Kernel.deterministic (C.restrict : (ι → V) → (C → V)) (Finset.measurable_restrict C)) ∘ₘ P.map Prod.snd) ≤
      ∫ p, jointLimitTV (jointLimitConditional P A p.2) (K (B.restrict p.2)) ∂P := by
  let L := jointLimitConditional P A
  let J := K.comap (B.restrict : (ι → V) → (B → V)) (Finset.measurable_restrict B)
  have heq : jointLimitWindowLaw P A C =
      (L ×ₖ Kernel.deterministic (C.restrict : (ι → V) → (C → V)) (Finset.measurable_restrict C)) ∘ₘ
        P.map Prod.snd := by
    rw [jointLimit_prod_comp, jointLimitConditional_compProd,
      Measure.map_map (show Measurable (fun p : (ι → V) × (A → W) => (p.2, C.restrict p.1)) from
        measurable_snd.prodMk ((Finset.measurable_restrict C).comp measurable_fst))
        (show Measurable (fun p : (κ → W) × (ι → V) => (p.2, A.restrict p.1)) from
        measurable_snd.prodMk ((Finset.measurable_restrict A).comp measurable_fst))]
    rfl
  rw [heq]
  have ht := jointLimitTV_comp_le_integral (P.map Prod.snd)
    (L ×ₖ Kernel.deterministic (C.restrict : (ι → V) → (C → V)) (Finset.measurable_restrict C))
    (J ×ₖ Kernel.deterministic (C.restrict : (ι → V) → (C → V)) (Finset.measurable_restrict C))
  simp_rw [jointLimitTV_prod_deterministic] at ht
  have hm : Measurable (fun φ => jointLimitTV (L φ) (J φ)) :=
    jointLimitTV_kernel_measurable L J
  rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable] at ht
  exact ht

/-- Scheffé's lemma on a countable discrete space: convergence of every atom to the atoms
of a probability measure implies total-variation convergence. This is the base-window step
in the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimitTV_tendsto_of_atoms {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) (ν : Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν]
    (h : ∀ a, Tendsto (fun n => μ n {a}) atTop (𝓝 (ν {a}))) :
    Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0) := by
  have hp n := jointLimit_mass_hasSum (μ n)
  have hq := jointLimit_mass_hasSum ν
  have hreal a : Tendsto (fun n => (μ n).real {a}) atTop (𝓝 (ν.real {a})) :=
    (ENNReal.continuousAt_toReal (measure_ne_top ν {a})).tendsto.comp (h a)
  have hmin n : Summable (fun a => min ((μ n).real {a}) (ν.real {a})) :=
    hq.summable.of_nonneg_of_le (fun _ => le_min (by positivity) (by positivity))
      (fun _ => min_le_right _ _)
  have ht : Tendsto (fun n => ∑' a, min ((μ n).real {a}) (ν.real {a})) atTop (𝓝 1) := by
    have hm := tendsto_tsum_of_dominated_convergence
      (f := fun n a => min ((μ n).real {a}) (ν.real {a}))
      (g := fun a => ν.real {a}) (bound := fun a => ν.real {a}) hq.summable
      (fun a => by simpa using (hreal a).min (tendsto_const_nhds (x := ν.real {a})))
      (Filter.Eventually.of_forall (fun n a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
        exact min_le_right _ _))
    simpa [hq.tsum_eq] using hm
  have heq n : jointLimitTV (μ n) ν =
      2 - 2 * ∑' a, min ((μ n).real {a}) (ν.real {a}) := by
    unfold jointLimitTV
    have habs a : |(μ n).real {a} - ν.real {a}| =
        (μ n).real {a} + ν.real {a} - 2 * min ((μ n).real {a}) (ν.real {a}) := by
      rcases le_total ((μ n).real {a}) (ν.real {a}) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    simp_rw [habs]
    rw [((hp n).summable.add hq.summable).tsum_sub ((hmin n).mul_left 2),
      (hp n).summable.tsum_add hq.summable, tsum_mul_left,
      (hp n).tsum_eq, hq.tsum_eq]
    norm_num
  simp_rw [heq]
  convert tendsto_const_nhds.sub (tendsto_const_nhds.mul ht) using 1; norm_num

/-- Local convergence of the base cylinders gives total-variation convergence of every
finite base-window marginal. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem JointLimitHypotheses.baseWindow_tendsto {ι κ V W : Type*}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) (C : Finset ι) :
    Tendsto (fun n => jointLimitTV
      ((D.P n).map (fun p => C.restrict p.2))
      (D.baseLimit.map C.restrict)) atTop (𝓝 0) := by
  classical
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  let : IsProbabilityMeasure D.baseLimit := D.baseProbability
  apply jointLimitTV_tendsto_of_atoms
  intro s
  let φ₀ : ι → V := Classical.choice (nonempty_of_isProbabilityMeasure D.baseLimit)
  let η : ι → V := fun i => if hi : i ∈ C then s ⟨i, hi⟩ else φ₀ i
  have hη (i : C) : η i = s i := by simp [η, i.property]
  have heq (φ : ι → V) : C.restrict φ = s ↔ ∀ i ∈ C, φ i = η i := by
    constructor
    · intro h i hi
      have h' := congrFun h ⟨i, hi⟩
      simpa [hη ⟨i, hi⟩] using h'
    · intro h
      funext i
      exact (h i i.property).trans (hη i)
  have hbase : (C.restrict : (ι → V) → (C → V)) ⁻¹' {s} = {φ : ι → V | ∀ i ∈ C, φ i = η i} := by
    ext φ
    exact heq φ
  have hpair : (fun p : (κ → W) × (ι → V) => C.restrict p.2) ⁻¹' {s} =
      {p | ∀ i ∈ C, p.2 i = η i} := by
    ext p
    exact heq p.2
  have hm n : (D.P n).map (fun p => C.restrict p.2) {s} =
      D.P n {p | ∀ i ∈ C, p.2 i = η i} := by
    rw [Measure.map_apply (show Measurable (fun p : (κ → W) × (ι → V) => C.restrict p.2) from
      (Finset.measurable_restrict C).comp measurable_snd)
      (measurableSet_singleton s), hpair]
  have hl : D.baseLimit.map C.restrict {s} =
      D.baseLimit {φ | ∀ i ∈ C, φ i = η i} := by
    rw [Measure.map_apply (Finset.measurable_restrict C) (measurableSet_singleton s), hbase]
  simpa only [hm, hl] using D.baseConverges C η

private theorem jointLimitTV_triangle {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν ξ : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] : jointLimitTV μ ξ ≤ jointLimitTV μ ν + jointLimitTV ν ξ := by
  simpa only [countableDiscreteLaw_dist] using
    dist_triangle (countableDiscreteLawOfMeasure μ) (countableDiscreteLawOfMeasure ν)
      (countableDiscreteLawOfMeasure ξ)

private theorem jointLimitTV_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    jointLimitTV μ ν = jointLimitTV ν μ := by
  unfold jointLimitTV
  apply tsum_congr
  intro a
  exact abs_sub_comm _ _

namespace JointLimitHypotheses

variable {ι κ V W : Type*} [Countable ι] [Countable κ] [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

local instance : DecidableEq ι := Classical.decEq ι

private def finiteReplacementKernel (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r : ℕ) :
    Kernel (↥(D.B A r ∪ C) → V) ((A → W) × (C → V)) :=
  ((D.K A r).comap (Finset.restrict₂ (π := fun _ : ι => V) (Finset.subset_union_left (s₁ := D.B A r) (s₂ := C)))
    (Finset.measurable_restrict₂ _)) ×ₖ
  Kernel.deterministic (Finset.restrict₂ (π := fun _ : ι => V) (Finset.subset_union_right (s₁ := D.B A r) (s₂ := C)))
    (Finset.measurable_restrict₂ _)

private instance finiteReplacementKernel_markov (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r : ℕ) :
    IsMarkovKernel (D.finiteReplacementKernel A C r) := by
  let := D.markov A r
  unfold finiteReplacementKernel
  infer_instance

private def replacement (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r n : ℕ) : Measure ((A → W) × (C → V)) :=
  D.finiteReplacementKernel A C r ∘ₘ
    (D.P n).map (fun p => (D.B A r ∪ C).restrict p.2)

private def replacementLimit (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r : ℕ) : Measure ((A → W) × (C → V)) :=
  D.finiteReplacementKernel A C r ∘ₘ D.baseLimit.map (D.B A r ∪ C).restrict

private instance replacement_probability (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r n : ℕ) :
    IsProbabilityMeasure (D.replacement A C r n) := by
  let := D.probability n
  unfold replacement
  infer_instance

private instance replacementLimit_probability (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r : ℕ) :
    IsProbabilityMeasure (D.replacementLimit A C r) := by
  let := D.baseProbability
  unfold replacementLimit
  infer_instance

private theorem replacement_eq (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r n : ℕ) :
    D.replacement A C r n =
      (((D.K A r).comap ((D.B A r).restrict : (ι → V) → (D.B A r → V))
        (Finset.measurable_restrict _)) ×ₖ
        Kernel.deterministic (C.restrict : (ι → V) → (C → V))
          (Finset.measurable_restrict C)) ∘ₘ (D.P n).map Prod.snd := by
  let := D.markov A r
  let T := D.B A r ∪ C
  have hmap : (D.P n).map (fun p => T.restrict p.2) =
      ((D.P n).map Prod.snd).map T.restrict := by
    rw [Measure.map_map (Finset.measurable_restrict T) measurable_snd]
    rfl
  unfold replacement
  rw [hmap, ← Measure.deterministic_comp_eq_map (Finset.measurable_restrict T),
    Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
  congr 1
  ext1 φ
  simp only [Kernel.comap_apply, finiteReplacementKernel, Kernel.prod_apply,
    Kernel.deterministic_apply]
  rfl

private theorem replacement_tendsto (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r : ℕ) :
    Tendsto (fun n => jointLimitTV (D.replacement A C r n)
      (D.replacementLimit A C r)) atTop (𝓝 0) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  let : IsProbabilityMeasure D.baseLimit := D.baseProbability
  apply squeeze_zero (fun _ => jointLimitTV_nonneg _ _)
    (fun n => jointLimitTV_kernel_contraction _ _ (D.finiteReplacementKernel A C r))
  exact D.baseWindow_tendsto (D.B A r ∪ C)

private theorem replacement_error (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      jointLimitTV (jointLimitWindowLaw (D.P n) A C) (D.replacement A C r n) ≤
        D.delta A r + ε := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  let := D.markov A r
  filter_upwards [D.annealed A r ε hε] with n hn
  rw [D.replacement_eq]
  exact (jointLimit_windowReplacement (D.P n) A C (D.B A r) (D.K A r)).trans hn

/-- The two-index Cauchy estimate for actual joint-window laws, derived from the annealed
conditional-TV hypothesis. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem window_cauchy_estimate (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      jointLimitTV (jointLimitWindowLaw (D.P p.1) A C)
        (jointLimitWindowLaw (D.P p.2) A C) ≤ 2 * D.delta A r + ε := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  have herr := D.replacement_error A C r (ε / 4) (by linarith)
  have happ : ∀ᶠ n in atTop,
      jointLimitTV (D.replacement A C r n) (D.replacementLimit A C r) < ε / 8 :=
    (D.replacement_tendsto A C r).eventually (Iio_mem_nhds (by linarith))
  have htail := herr.and happ
  filter_upwards [htail.prod_mk htail] with p hp
  have hmid : jointLimitTV (D.replacement A C r p.1) (D.replacement A C r p.2) < ε / 4 := by
    have htri := jointLimitTV_triangle (D.replacement A C r p.1)
      (D.replacementLimit A C r) (D.replacement A C r p.2)
    rw [jointLimitTV_comm (D.replacementLimit A C r)] at htri
    linarith [hp.1.2, hp.2.2]
  have ht₁ := jointLimitTV_triangle (jointLimitWindowLaw (D.P p.1) A C)
    (D.replacement A C r p.1) (jointLimitWindowLaw (D.P p.2) A C)
  have ht₂ := jointLimitTV_triangle (D.replacement A C r p.1)
    (D.replacement A C r p.2) (jointLimitWindowLaw (D.P p.2) A C)
  have hr := hp.2.1
  rw [jointLimitTV_comm (jointLimitWindowLaw (D.P p.2) A C)] at hr
  linarith [hp.1.1]

private theorem window_tvCauchy (D : JointLimitHypotheses ι κ V W)
    (A : Finset κ) (C : Finset ι) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀,
      jointLimitTV (jointLimitWindowLaw (D.P n) A C) (jointLimitWindowLaw (D.P m) A C) < ε := by
  intro ε hε
  obtain ⟨r, hr⟩ := ((D.delta_zero A).eventually
    (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 8))).exists
  have ht := D.window_cauchy_estimate A C r (ε / 2) (by linarith)
  rcases Filter.eventually_prod_iff.mp ht with ⟨U, hU, V, hV, hUV⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hU
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hV
  refine ⟨max n₀ m₀, ?_⟩
  intro n hn m hm
  have hb := hUV (hn₀ n (le_trans (le_max_left _ _) hn))
    (hm₀ m (le_trans (le_max_right _ _) hm))
  linarith

end JointLimitHypotheses

private theorem jointLimit_finite_mass {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset α, 1 - ε ≤ μ.real (F : Set α) := by
  have ht := jointLimit_mass_hasSum μ
  obtain ⟨F, hF⟩ := (ht.eventually (Ioi_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))).exists
  exact ⟨F, by simpa only [sum_measureReal_singleton] using hF.le⟩

/-- On a countable discrete carrier, convergence of atoms to a probability law gives
uniform tightness of the entire sequence, including every initial term. Source: the proof of Lemma 6.7 [`lem:joint-limit`], and the finite-set formulation. -/
theorem jointLimit_tight_of_atoms {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) (ν : Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν]
    (h : ∀ a, Tendsto (fun n => μ n {a}) atTop (𝓝 (ν {a})))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset α, ∀ n, 1 - ε ≤ (μ n).real (F : Set α) := by
  classical
  obtain ⟨F₀, hF₀⟩ := jointLimit_finite_mass ν (ε / 2) (by linarith)
  have hs : Tendsto (fun n => ∑ a ∈ F₀, (μ n).real {a}) atTop
      (𝓝 (ν.real (F₀ : Set α))) := by
    have ht := tendsto_finsetSum F₀ (fun a _ =>
      (ENNReal.continuousAt_toReal (measure_ne_top ν {a})).tendsto.comp (h a))
    change Tendsto (fun n => ∑ a ∈ F₀, (μ n).real {a}) atTop
      (𝓝 (∑ a ∈ F₀, ν.real {a})) at ht
    simpa only [sum_measureReal_singleton] using ht
  have hevent : ∀ᶠ n in atTop, 1 - ε ≤ (μ n).real (F₀ : Set α) := by
    have ht := hs.eventually (Ioi_mem_nhds (by linarith : 1 - ε < ν.real (F₀ : Set α)))
    filter_upwards [ht] with n hn
    simpa only [sum_measureReal_singleton] using hn.le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hevent
  choose F hF using fun n => jointLimit_finite_mass (μ n) ε hε
  refine ⟨F₀ ∪ (Finset.range n₀).biUnion F, ?_⟩
  intro n
  by_cases hn : n₀ ≤ n
  · exact (hn₀ n hn).trans (measureReal_mono (by
      exact_mod_cast Finset.subset_union_left))
  · exact (hF n).trans (measureReal_mono (by
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inr ⟨n, Nat.lt_of_not_ge hn, ha⟩))

private theorem jointLimit_atom_le_tv {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : α) :
    |μ.real {a} - ν.real {a}| ≤ jointLimitTV μ ν := by
  have hs := ((jointLimit_mass_hasSum μ).summable.sub
    (jointLimit_mass_hasSum ν).summable).abs
  exact hs.le_tsum a (fun _ _ => abs_nonneg _)

private theorem jointLimit_real_atoms_of_tv {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) (ν : Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν]
    (h : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0)) (a : α) :
    Tendsto (fun n => (μ n).real {a}) atTop (𝓝 (ν.real {a})) := by
  apply (tendsto_iff_dist_tendsto_zero).mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ h
  intro n
  simpa only [Real.dist_eq] using jointLimit_atom_le_tv (μ n) ν a

/-- Total-variation convergence to a probability law gives uniform finite-set tightness
on the full countable carrier, as required in the proof of Lemma 6.7 [`lem:joint-limit`].
This helper includes the initial finitely many laws in its conclusion. -/
theorem jointLimit_tight_of_tv {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) (ν : Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν]
    (h : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset α, ∀ n, 1 - ε ≤ (μ n).real (F : Set α) := by
  apply jointLimit_tight_of_atoms μ ν _ ε hε
  intro a
  exact (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (μ n) {a})
    (measure_ne_top ν {a})).mp (jointLimit_real_atoms_of_tv μ ν h a)

/-- A countable discrete probability law is uniquely determined by a sequence converging
to it in total variation. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_unique_of_tv {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) (ν ν' : Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0))
    (h' : Tendsto (fun n => jointLimitTV (μ n) ν') atTop (𝓝 0)) : ν = ν' := by
  apply Measure.ext_of_measureReal_singleton
  intro a
  exact tendsto_nhds_unique (jointLimit_real_atoms_of_tv μ ν h a)
    (jointLimit_real_atoms_of_tv μ ν' h' a)

/-- Completeness of countable discrete probability measures in total variation, with the
probability normalization retained. This is a helper for the proof of Lemma 6.7 [`lem:joint-limit`]; its Cauchy premise must be derived from the concrete annealed hypothesis
before applying it to the source lemma. -/
private theorem jointLimit_probabilityLimit_of_tvCauchy {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    (hc : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, jointLimitTV (μ n) (μ m) < ε) :
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧
      Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0) := by
  have hc' : CauchySeq (fun n => countableDiscreteLawOfMeasure (μ n)) := by
    rw [Metric.cauchySeq_iff]
    simpa only [countableDiscreteLaw_dist] using hc
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc'
  refine ⟨f.toPMF.toMeasure, inferInstance, ?_⟩
  have heq : countableDiscreteLawOfMeasure f.toPMF.toMeasure = f := by
    apply Subtype.ext
    apply lp.ext
    funext a
    exact f.real_toMeasure a
  have ht := (tendsto_iff_dist_tendsto_zero).mp hf
  rw [← heq] at ht
  simpa only [countableDiscreteLaw_dist] using ht
/-- Each concrete joint window has a unique probability limit in total variation, and
the full countable window carrier is uniformly tight. This helper does not by itself assemble the
infinite coupling. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem JointLimitHypotheses.window_probabilityLimit {ι κ V W : Type*}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) (A : Finset κ) (C : Finset ι) :
    ∃ ν : Measure ((A → W) × (C → V)), IsProbabilityMeasure ν ∧
      Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (D.P n) A C) ν) atTop (𝓝 0) ∧
      (∀ ν' : Measure ((A → W) × (C → V)), IsProbabilityMeasure ν' →
        Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (D.P n) A C) ν') atTop (𝓝 0) →
          ν' = ν) ∧
      (∀ ε > 0, ∃ F : Finset ((A → W) × (C → V)), ∀ n,
        1 - ε ≤ (jointLimitWindowLaw (D.P n) A C).real (F : Set ((A → W) × (C → V)))) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  obtain ⟨ν, hν, ht⟩ := jointLimit_probabilityLimit_of_tvCauchy
    (fun n => jointLimitWindowLaw (D.P n) A C) (D.window_tvCauchy A C)
  let := hν
  refine ⟨ν, hν, ht, ?_, ?_⟩
  · intro ν' hν' ht'
    let := hν'
    exact jointLimit_unique_of_tv _ _ _ ht' ht
  · exact jointLimit_tight_of_tv _ _ ht

private theorem jointLimit_coordinate_tight {Ω S Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (w : Ω → S) (hw : Measurable w) (f : S → Z)
    (htight : ∀ ε > 0, ∃ F : Finset S, ∀ n, 1 - ε ≤ ((P n).map w).real (F : Set S))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ F : Finset Z, ∀ n, P n {p | f (w p) ∉ F} ≤ ε := by
  classical
  obtain ⟨F, hF⟩ := htight (ε : ℝ) hε
  refine ⟨F.image f, ?_⟩
  intro n
  have hb : ((P n).map w) (F : Set S)ᶜ ≤ ε := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
    have heq := probReal_add_probReal_compl (μ := (P n).map w) F.measurableSet
    change ((P n).map w).real (F : Set S)ᶜ ≤ (ε : ℝ)
    linarith [hF n]
  rw [Measure.map_apply hw F.measurableSet.compl] at hb
  refine (measure_mono ?_).trans hb
  intro p hp
  change w p ∉ F
  intro hmem
  exact hp (Finset.mem_image.mpr ⟨w p, hmem, rfl⟩)

private theorem jointLimit_product_subseq {I : Type*} [Countable I] {Y : I → Type*}
    [∀ i, Countable (Y i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, DiscreteMeasurableSpace (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, DiscreteTopology (Y i)]
    (R : ℕ → ProbabilityMeasure (∀ i, Y i))
    (hcoord : ∀ i (ε : ℝ≥0), 0 < ε → ∃ F : Finset (Y i), ∀ n,
      (R n : Measure (∀ i, Y i)) {x | x i ∉ F} ≤ ε) :
    ∃ Q : ProbabilityMeasure (∀ i, Y i), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (R ∘ φ) atTop (𝓝 Q) := by
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure (∀ i, Y i)) : Measure (∀ i, Y i)) |
      μ ∈ Set.range R} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' I
    choose F hF using fun i => hcoord i (δ i) (hδ i)
    let K : Set (∀ i, Y i) := {x | ∀ i, x i ∈ F i}
    refine ⟨K, isCompact_pi_infinite (fun i => (F i).finite_toSet.isCompact), ?_⟩
    rintro μ ⟨ν, ⟨n, rfl⟩, rfl⟩
    have hK : Kᶜ = ⋃ i, {x | x i ∉ F i} := by
      ext x
      simp [K]
    rw [hK]
    exact (measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum (fun i => hF i n)).trans hsum.le)
  have hcompact := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨Q, -, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨Q, φ, hφ, hlim⟩

private abbrev JointLimitValues {ι κ : Type*} (V W : Type v) : κ ⊕ ι → Type _ :=
  fun i => match i with
    | Sum.inl _ => W
    | Sum.inr _ => V

private instance jointLimitValues_countable {ι κ : Type*} {V W : Type v} [Countable V] [Countable W]
    (i : κ ⊕ ι) : Countable (JointLimitValues V W i) := by
  cases i <;> infer_instance

private instance jointLimitValues_measurableSpace {ι κ : Type*} {V W : Type v}
    [MeasurableSpace V] [MeasurableSpace W] (i : κ ⊕ ι) :
    MeasurableSpace (JointLimitValues V W i) := by
  cases i <;> infer_instance

private instance jointLimitValues_discreteMeasurable {ι κ : Type*} {V W : Type v}
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] (i : κ ⊕ ι) :
    DiscreteMeasurableSpace (JointLimitValues V W i) := by
  cases i <;> infer_instance

private instance jointLimitValues_topologicalSpace {ι κ : Type*} {V W : Type v}
    [TopologicalSpace V] [TopologicalSpace W] (i : κ ⊕ ι) :
    TopologicalSpace (JointLimitValues V W i) := by
  cases i <;> infer_instance

private instance jointLimitValues_discreteTopology {ι κ : Type*} {V W : Type v}
    [TopologicalSpace V] [TopologicalSpace W]
    [DiscreteTopology V] [DiscreteTopology W] (i : κ ⊕ ι) :
    DiscreteTopology (JointLimitValues V W i) := by
  cases i <;> infer_instance

private def jointLimitEquiv {ι κ : Type*} {V W : Type v} [MeasurableSpace V] [MeasurableSpace W] :
    ((κ → W) × (ι → V)) ≃ᵐ (∀ i : κ ⊕ ι, JointLimitValues V W i) :=
  (MeasurableEquiv.sumPiEquivProdPi (JointLimitValues (ι := ι) (κ := κ) V W)).symm

private def jointLimitRestrictPair {ι κ : Type*} {V W : Type v} (I : Finset (κ ⊕ ι))
    (p : (I.toLeft → W) × (I.toRight → V)) : ∀ i : I, JointLimitValues V W i.val :=
  fun i => match i with
    | ⟨Sum.inl j, hj⟩ => p.1 ⟨j, Finset.mem_toLeft.mpr hj⟩
    | ⟨Sum.inr j, hj⟩ => p.2 ⟨j, Finset.mem_toRight.mpr hj⟩

private theorem jointLimit_finite_marginal {ι κ : Type*} {V W : Type v}
    [Countable V] [Countable W] [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (Q : Measure ((κ → W) × (ι → V))) (I : Finset (κ ⊕ ι)) :
    (Q.map jointLimitEquiv).map I.restrict =
      (jointLimitWindowLaw Q I.toLeft I.toRight).map (jointLimitRestrictPair I) := by
  rw [Measure.map_map (Finset.measurable_restrict I) jointLimitEquiv.measurable]
  unfold jointLimitWindowLaw
  rw [Measure.map_map (measurable_of_countable _) (jointLimitProjection_measurable _ _)]
  congr 1
  funext p i
  rcases i with ⟨i, hi⟩
  cases i <;> rfl

/-- Equality of all finite joint-window marginals determines the entire coupling. The proof
uses Mathlib's generating-cylinder π-system uniqueness theorem (`IsProjectiveLimit.unique`).
Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_ext_of_windows {ι κ : Type*} {V W : Type v}
    [Countable V] [Countable W] [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (Q Q' : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (h : ∀ (A : Finset κ) (C : Finset ι), jointLimitWindowLaw Q A C = jointLimitWindowLaw Q' A C) :
    Q = Q' := by
  have hm : Q.map jointLimitEquiv = Q'.map jointLimitEquiv := by
    apply IsProjectiveLimit.unique (P := fun I => (Q.map jointLimitEquiv).map I.restrict)
      (fun _ => rfl)
    intro I
    change (Q'.map jointLimitEquiv).map I.restrict = (Q.map jointLimitEquiv).map I.restrict
    simp only [jointLimit_finite_marginal, h]
  have hm' := congrArg (fun μ => μ.map jointLimitEquiv.symm) hm
  simpa only [MeasurableEquiv.map_symm_map] using hm'

private theorem JointLimitHypotheses.exists_joint_tv {ι κ : Type*} {V W : Type v}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) :
    ∃ Q : Measure ((κ → W) × (ι → V)), IsProbabilityMeasure Q ∧
      ∀ (A : Finset κ) (C : Finset ι),
        Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (D.P n) A C)
          (jointLimitWindowLaw Q A C)) atTop (𝓝 0) := by
  classical
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  let : TopologicalSpace V := ⊥
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let : DiscreteTopology W := ⟨rfl⟩
  let R : ℕ → ProbabilityMeasure (∀ i : κ ⊕ ι, JointLimitValues V W i) :=
    fun n => ⟨(D.P n).map jointLimitEquiv, inferInstance⟩
  have hcoord : ∀ i (ε : ℝ≥0), 0 < ε → ∃ F : Finset (JointLimitValues V W i), ∀ n,
      (R n : Measure (∀ i : κ ⊕ ι, JointLimitValues V W i)) {x | x i ∉ F} ≤ ε := by
    rintro (a | c) ε hε
    · obtain ⟨ν, hν, ht, hu, hf⟩ := D.window_probabilityLimit {a} ∅
      obtain ⟨F, hF⟩ := jointLimit_coordinate_tight D.P (jointLimitProjection {a} ∅)
        (jointLimitProjection_measurable _ _) (fun s => s.1 ⟨a, by simp⟩) hf ε hε
      refine ⟨F, ?_⟩
      intro n
      change ((D.P n).map jointLimitEquiv) {x | x (Sum.inl a) ∉ F} ≤ ε
      rw [Measure.map_apply jointLimitEquiv.measurable (by measurability)]
      exact hF n
    · obtain ⟨ν, hν, ht, hu, hf⟩ := D.window_probabilityLimit ∅ {c}
      obtain ⟨F, hF⟩ := jointLimit_coordinate_tight D.P (jointLimitProjection ∅ {c})
        (jointLimitProjection_measurable _ _) (fun s => s.2 ⟨c, by simp⟩) hf ε hε
      refine ⟨F, ?_⟩
      intro n
      change ((D.P n).map jointLimitEquiv) {x | x (Sum.inr c) ∉ F} ≤ ε
      rw [Measure.map_apply jointLimitEquiv.measurable (by measurability)]
      exact hF n
  obtain ⟨q, φ, hφ, hq⟩ := jointLimit_product_subseq R hcoord
  let Q : Measure ((κ → W) × (ι → V)) := (q : Measure _).map jointLimitEquiv.symm
  refine ⟨Q, inferInstance, ?_⟩
  intro A C
  let g : (∀ i : κ ⊕ ι, JointLimitValues V W i) → (A → W) × (C → V) :=
    fun y => jointLimitProjection A C (jointLimitEquiv.symm y)
  have hg : Continuous g := by
    change Continuous (fun y : (∀ i : κ ⊕ ι, JointLimitValues V W i) =>
      ((fun a : A => y (Sum.inl a.val)),
      (fun c : C => y (Sum.inr c.val))))
    exact (continuous_pi (fun _ => continuous_apply _)).prodMk
      (continuous_pi (fun _ => continuous_apply _))
  have hseq n : jointLimitWindowLaw (D.P n) A C = (R n : Measure _).map g := by
    change (D.P n).map (jointLimitProjection A C) = ((D.P n).map jointLimitEquiv).map g
    rw [Measure.map_map hg.measurable jointLimitEquiv.measurable]
    congr 1
  have hlim : jointLimitWindowLaw Q A C = (q : Measure _).map g := by
    unfold jointLimitWindowLaw Q
    rw [Measure.map_map (jointLimitProjection_measurable _ _) jointLimitEquiv.symm.measurable]
    rfl
  have hatoms s : Tendsto (fun n => jointLimitWindowLaw (D.P (φ n)) A C {s}) atTop
      (𝓝 (jointLimitWindowLaw Q A C {s})) := by
    simp_rw [hseq, hlim, Measure.map_apply hg.measurable (measurableSet_singleton s)]
    simpa only [Function.comp_apply, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      ENNReal.tendsto_coe.mpr
        (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hq
          ((isClopen_discrete {s}).preimage hg))
  obtain ⟨ν, hν, ht, hu, hf⟩ := D.window_probabilityLimit A C
  let := hν
  have heq : jointLimitWindowLaw Q A C = ν := by
    apply Measure.ext_of_singleton
    intro s
    have hs := (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _)
      (measure_ne_top ν {s})).mp (jointLimit_real_atoms_of_tv _ ν ht s)
    exact tendsto_nhds_unique (hatoms s) (hs.comp hφ.tendsto_atTop)
  rw [heq]
  exact ht

/-- Precomposition on surface and base configurations. Translation stationarity in
Lemma 6.7 [`lem:joint-limit`]; the proof of Lemma 6.7 [`lem:joint-limit`], uses the inverse group action
on sites in these two slots. -/
def jointLimitReindex {ι κ V W : Type*} (u : κ → κ) (v : ι → ι)
    (p : (κ → W) × (ι → V)) : (κ → W) × (ι → V) :=
  (p.1 ∘ u, p.2 ∘ v)

theorem jointLimitReindex_measurable {ι κ V W : Type*}
    [MeasurableSpace V] [MeasurableSpace W] (u : κ → κ) (v : ι → ι) :
    Measurable (jointLimitReindex (V := V) (W := W) u v) := by
  exact (Measurable.of_eval (fun i => (measurable_pi_apply (u i)).comp measurable_fst)).prodMk
    (Measurable.of_eval (fun i => (measurable_pi_apply (v i)).comp measurable_snd))

/-- The translation of a configuration by a group element, acting by precomposition with
its inverse on both site families. Source: Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitTranslation {G ι κ V W : Type*} [Group G] [MulAction G ι] [MulAction G κ]
    (g : G) : ((κ → W) × (ι → V)) → ((κ → W) × (ι → V)) :=
  jointLimitReindex (fun i => g⁻¹ • i) (fun i => g⁻¹ • i)

private theorem jointLimit_invariant_of_tv {ι κ : Type*} {V W : Type v}
    [Countable V] [Countable W] [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (P : ℕ → Measure ((κ → W) × (ι → V))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hlim : ∀ A C, Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (P n) A C)
      (jointLimitWindowLaw Q A C)) atTop (𝓝 0))
    (u : κ → κ) (v : ι → ι) (hstat : ∀ n, (P n).map (jointLimitReindex u v) = P n) :
    Q.map (jointLimitReindex u v) = Q := by
  classical
  apply jointLimit_ext_of_windows
  intro A C
  let H : ((A.image u → W) × (C.image v → V)) → ((A → W) × (C → V)) :=
    fun s => ((fun i => s.1 ⟨u i, Finset.mem_image.mpr ⟨i, i.property, rfl⟩⟩),
      (fun i => s.2 ⟨v i, Finset.mem_image.mpr ⟨i, i.property, rfl⟩⟩))
  have hH : Measurable H := measurable_of_countable _
  have hlaw (R : Measure ((κ → W) × (ι → V))) :
      jointLimitWindowLaw (R.map (jointLimitReindex u v)) A C =
        (jointLimitWindowLaw R (A.image u) (C.image v)).map H := by
    unfold jointLimitWindowLaw
    rw [Measure.map_map (jointLimitProjection_measurable _ _)
      (jointLimitReindex_measurable u v),
      Measure.map_map hH (jointLimitProjection_measurable _ _)]
    rfl
  have hseq n : jointLimitWindowLaw (P n) A C =
      (jointLimitWindowLaw (P n) (A.image u) (C.image v)).map H := by
    rw [← hlaw, hstat]
  have htv : Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (P n) A C)
      (jointLimitWindowLaw (Q.map (jointLimitReindex u v)) A C)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => jointLimitTV_nonneg _ _) _ (hlim (A.image u) (C.image v))
    intro n
    rw [hseq, hlaw]
    have hc := jointLimitTV_kernel_contraction
      (jointLimitWindowLaw (P n) (A.image u) (C.image v))
      (jointLimitWindowLaw Q (A.image u) (C.image v)) (Kernel.deterministic H hH)
    simpa only [Measure.deterministic_comp_eq_map] using hc
  exact jointLimit_unique_of_tv _ _ _ htv (hlim A C)

/-- Local convergence of a concrete coupling, expressed by every atom of every finite
surface/base window. These are precisely the countable discrete cylinder probabilities,
as in `ConvergesLocally`; see Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitLocally {ι κ V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    (P : ℕ → Measure ((κ → W) × (ι → V))) (Q : Measure ((κ → W) × (ι → V))) : Prop :=
  ∀ (A : Finset κ) (C : Finset ι) (s : (A → W) × (C → V)),
    Tendsto (fun n => jointLimitWindowLaw (P n) A C {s}) atTop
      (𝓝 (jointLimitWindowLaw Q A C {s}))

private theorem jointLimitLocally_of_tv {ι κ V W : Type*}
    [Countable V] [Countable W] [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (P : ℕ → Measure ((κ → W) × (ι → V))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (h : ∀ A C, Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (P n) A C)
      (jointLimitWindowLaw Q A C)) atTop (𝓝 0)) : jointLimitLocally P Q := by
  intro A C s
  exact (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _)
    (measure_ne_top _ _)).mp (jointLimit_real_atoms_of_tv _ _ (h A C) s)

theorem jointLimitTV_of_locally {ι κ V W : Type*}
    [Countable V] [Countable W] [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (P : ℕ → Measure ((κ → W) × (ι → V))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (h : jointLimitLocally P Q) (A : Finset κ) (C : Finset ι) :
    Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (P n) A C)
      (jointLimitWindowLaw Q A C)) atTop (𝓝 0) :=
  jointLimitTV_tendsto_of_atoms _ _ (h A C)

/-- **`lem:joint-limit#windowwise-limit`.** The concrete annealed conditional-kernel
hypothesis gives the two-index total-variation Cauchy estimate and a unique probability
coupling with the prescribed local limit. Its finite-window laws are thus consistent
marginals of one measure. Stationarity under a group acting on both site families passes
from every finite-volume coupling to that limit.

Source: Lemma 6.7 [`lem:joint-limit`]. Existence is obtained
by countable-product tightness and Prokhorov compactness; uniqueness uses the generating
cylinder π-system through `IsProjectiveLimit.unique`. The mixing clause is not asserted. -/
theorem jointLimit_windowwise {ι κ : Type*} {V W : Type v}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) :
    (∀ (A : Finset κ) (C : Finset ι) (r : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
        jointLimitTV (jointLimitWindowLaw (D.P p.1) A C)
          (jointLimitWindowLaw (D.P p.2) A C) ≤ 2 * D.delta A r + ε) ∧
    (∃! Q : Measure ((κ → W) × (ι → V)),
      IsProbabilityMeasure Q ∧ jointLimitLocally D.P Q) ∧
    (∀ Q : Measure ((κ → W) × (ι → V)), IsProbabilityMeasure Q → jointLimitLocally D.P Q →
      ∀ (G : Type u) [Group G] [MulAction G ι] [MulAction G κ],
        (∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation (V := V) (W := W) g) = D.P n) →
          ∀ g : G, Q.map (jointLimitTranslation g) = Q) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  refine ⟨D.window_cauchy_estimate, ?_, ?_⟩
  · obtain ⟨Q, hQ, ht⟩ := D.exists_joint_tv
    let := hQ
    refine ⟨Q, ⟨hQ, jointLimitLocally_of_tv _ _ ht⟩, ?_⟩
    intro Q' hQ'
    let := hQ'.1
    apply jointLimit_ext_of_windows
    intro A C
    exact jointLimit_unique_of_tv _ _ _ (jointLimitTV_of_locally _ _ hQ'.2 A C) (ht A C)
  · intro Q hQ hl G instGroup instBase instSurface hstat g
    let := hQ
    exact jointLimit_invariant_of_tv D.P Q (jointLimitTV_of_locally _ _ hl)
      (fun i => g⁻¹ • i) (fun i => g⁻¹ • i) (fun n => hstat n g)

/-- **`lem:joint-limit#countable-data-limit`.** The same concrete hypotheses give a unique
local probability coupling. Every finite-window marginal converges to the marginal of this
coupling in total variation, on the full countable window carrier. A single finite set of
window values carries mass at least `1 - ε` under every finite-volume law, including all
initial terms. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_countableData {ι κ : Type*} {V W : Type v}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) :
    (∃! Q : Measure ((κ → W) × (ι → V)),
      IsProbabilityMeasure Q ∧ jointLimitLocally D.P Q) ∧
    (∀ Q : Measure ((κ → W) × (ι → V)), IsProbabilityMeasure Q → jointLimitLocally D.P Q →
      ∀ (A : Finset κ) (C : Finset ι),
        Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (D.P n) A C)
          (jointLimitWindowLaw Q A C)) atTop (𝓝 0) ∧
        ∀ ε > 0, ∃ F : Finset ((A → W) × (C → V)), ∀ n,
          1 - ε ≤ (jointLimitWindowLaw (D.P n) A C).real (F : Set ((A → W) × (C → V)))) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  refine ⟨(jointLimit_windowwise.{0} D).2.1, ?_⟩
  intro Q hQ hl A C
  let := hQ
  have ht := jointLimitTV_of_locally _ _ hl A C
  exact ⟨ht, jointLimit_tight_of_tv _ _ ht⟩

/-- Bounded observables are Lipschitz in the full `ℓ¹` convention for total variation.
This supplies the conditional-mean replacement used in the proof of Lemma 6.7 [`lem:joint-limit`] of
the paper. -/
theorem jointLimit_integral_sub_le_tv {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) {c : ℝ} (_hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c) :
    |(∫ a, f a ∂μ) - ∫ a, f a ∂ν| ≤ c * jointLimitTV μ ν := by
  have hi (ρ : Measure α) [IsProbabilityMeasure ρ] : Integrable f ρ := by
    apply Integrable.mono' (integrable_const c) (measurable_of_countable f).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun a => by simpa only [Real.norm_eq_abs] using hf a)
  have hs (ρ : Measure α) [IsProbabilityMeasure ρ] :
      Summable (fun a => ρ.real {a} * f a) := by
    apply ((jointLimit_mass_hasSum ρ).summable.mul_right c).of_norm_bounded
    intro a
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf a) measureReal_nonneg
  have hsd : Summable (fun a => (μ.real {a} - ν.real {a}) * f a) := by
    simpa only [sub_mul] using (hs μ).sub (hs ν)
  rw [integral_countable (hi μ), integral_countable (hi ν)]
  simp only [smul_eq_mul]
  rw [← (hs μ).tsum_sub (hs ν)]
  calc
    |(∑' (a : α), (μ.real {a} * f a - ν.real {a} * f a))| =
        |(∑' a, (μ.real {a} - ν.real {a}) * f a)| := by simp only [sub_mul]
    _ ≤ ∑' a, |(μ.real {a} - ν.real {a}) * f a| := by
      have hn : Summable (fun a => ‖(μ.real {a} - ν.real {a}) * f a‖) := by
        simpa only [Real.norm_eq_abs] using hsd.abs
      exact norm_tsum_le_tsum_norm hn
    _ ≤ ∑' a, c * |μ.real {a} - ν.real {a}| := by
      apply hsd.abs.tsum_le_tsum _ ((jointLimitTV_summable μ ν).mul_left c)
      intro a
      rw [abs_mul, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)
    _ = c * jointLimitTV μ ν := tsum_mul_left

/-- The source's annealed conditional-TV assumption bounds the error in every bounded
surface conditional mean. This is derived, rather than added to `JointLimitHypotheses`.
Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem JointLimitHypotheses.conditionalMean_approximation {ι κ V W : Type*}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) (A : Finset κ) (r : ℕ)
    (f : (A → W) → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      letI := D.probability n
      (∫ p, |(∫ s, f s ∂jointLimitConditional (D.P n) A p.2) -
        ∫ s, f s ∂D.K A r ((D.B A r).restrict p.2)| ∂D.P n) ≤
        c * (D.delta A r + ε) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  let : IsMarkovKernel (D.K A r) := D.markov A r
  filter_upwards [D.annealed A r ε hε] with n hn
  let L := jointLimitConditional (D.P n) A
  let J := (D.K A r).comap ((D.B A r).restrict : (ι → V) → (D.B A r → V))
    (Finset.measurable_restrict _)
  have hmL : Measurable (fun p : (κ → W) × (ι → V) => ∫ s, f s ∂L p.2) :=
    ((measurable_of_countable f).stronglyMeasurable.integral_kernel (κ := L)).measurable.comp
      measurable_snd
  have hmJ : Measurable (fun p : (κ → W) × (ι → V) => ∫ s, f s ∂J p.2) :=
    ((measurable_of_countable f).stronglyMeasurable.integral_kernel (κ := J)).measurable.comp
      measurable_snd
  have hm : StronglyMeasurable (fun p : (κ → W) × (ι → V) =>
      |(∫ s, f s ∂L p.2) - ∫ s, f s ∂J p.2|) :=
    (continuous_abs.measurable.comp (hmL.sub hmJ)).stronglyMeasurable
  have ht : Integrable (fun p : (κ → W) × (ι → V) =>
      c * jointLimitTV (L p.2) (J p.2)) (D.P n) := by
    exact ((jointLimitTV_kernel_integrable ((D.P n).map Prod.snd) L J).comp_aemeasurable
      measurable_snd.aemeasurable).const_mul c
  have hb (p : (κ → W) × (ι → V)) :
      |(∫ s, f s ∂L p.2) - ∫ s, f s ∂J p.2| ≤
        c * jointLimitTV (L p.2) (J p.2) :=
    jointLimit_integral_sub_le_tv _ _ f hc hf
  have hi : Integrable (fun p : (κ → W) × (ι → V) =>
      |(∫ s, f s ∂L p.2) - ∫ s, f s ∂J p.2|) (D.P n) := by
    apply ht.mono' hm.aestronglyMeasurable
    filter_upwards with p
    simpa only [Real.norm_eq_abs, abs_abs] using hb p
  calc
    _ ≤ ∫ p, c * jointLimitTV (L p.2) (J p.2) ∂D.P n :=
      integral_mono hi ht hb
    _ = c * ∫ p, jointLimitTV (L p.2) (J p.2) ∂D.P n := integral_const_mul _ _
    _ ≤ c * (D.delta A r + ε) := mul_le_mul_of_nonneg_left hn hc

/-- Total-variation convergence implies convergence of all bounded expectations on a
countable discrete carrier. Source: the replacements in the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_integral_tendsto_of_tv {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (ht : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0))
    (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c) :
    Tendsto (fun n => ∫ a, f a ∂μ n) atTop (𝓝 (∫ a, f a ∂ν)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    jointLimit_integral_sub_le_tv (μ n) ν f hc hf)
  simpa only [mul_zero] using ht.const_mul c

/-- Every bounded joint cylinder expectation converges to that of the local limit.
Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_windowIntegral_tendsto {ι κ V W : Type*}
    [Countable V] [Countable W] [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (P : ℕ → Measure ((κ → W) × (ι → V))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hl : jointLimitLocally P Q) (A : Finset κ) (C : Finset ι)
    (f : ((A → W) × (C → V)) → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c) :
    Tendsto (fun n => ∫ p, f (jointLimitProjection A C p) ∂P n) atTop
      (𝓝 (∫ p, f (jointLimitProjection A C p) ∂Q)) := by
  have h := jointLimit_integral_tendsto_of_tv
    (fun n => jointLimitWindowLaw (P n) A C) (jointLimitWindowLaw Q A C)
    (jointLimitTV_of_locally P Q hl A C) f hc hf
  simpa only [jointLimitWindowLaw,
    integral_map_of_stronglyMeasurable (jointLimitProjection_measurable A C)
      (measurable_of_countable f).stronglyMeasurable] using h

/-- Bounded expectations of finite restrictions converge when their pushforward laws
converge in total variation. The two original spaces may be different, as for the base
marginals in the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_integral_comp_tendsto_of_tv {Ω Ω' α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (π : Ω → α) (π' : Ω' → α) (hπ : Measurable π) (hπ' : Measurable π')
    (ht : Tendsto (fun n => jointLimitTV ((μ n).map π) (ν.map π')) atTop (𝓝 0))
    (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c) :
    Tendsto (fun n => ∫ p, f (π p) ∂μ n) atTop (𝓝 (∫ p, f (π' p) ∂ν)) := by
  have h := jointLimit_integral_tendsto_of_tv
    (fun n => (μ n).map π) (ν.map π') ht f hc hf
  have heq (R : Measure Ω) : (∫ a, f a ∂R.map π) = ∫ p, f (π p) ∂R :=
    integral_map_of_stronglyMeasurable hπ (measurable_of_countable f).stronglyMeasurable
  have heq' : (∫ a, f a ∂ν.map π') = ∫ p, f (π' p) ∂ν :=
    integral_map_of_stronglyMeasurable hπ' (measurable_of_countable f).stronglyMeasurable
  simp only [heq, heq'] at h
  exact h

/-- Every bounded base cylinder expectation converges, including the kernel evaluations
used in the mixing proof. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem JointLimitHypotheses.baseIntegral_tendsto {ι κ V W : Type*}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) (C : Finset ι)
    (f : (C → V) → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c) :
    Tendsto (fun n => ∫ p, f (C.restrict p.2) ∂D.P n) atTop
      (𝓝 (∫ φ, f (C.restrict φ) ∂D.baseLimit)) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  let : IsProbabilityMeasure D.baseLimit := D.baseProbability
  exact jointLimit_integral_comp_tendsto_of_tv D.P D.baseLimit
    (fun p => C.restrict p.2) C.restrict
    ((Finset.measurable_restrict C).comp measurable_snd)
    (Finset.measurable_restrict C) (D.baseWindow_tendsto C) f hc hf

/-- Invertibly reparametrizing the conditioning variable leaves its conditional law
unchanged almost everywhere. This is the conditioning step in the stationarity argument
in the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_condDistrib_condition_equiv {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable β] [DiscreteMeasurableSpace β] [Nonempty β]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (e : α ≃ᵐ γ) :
    (fun p => condDistrib Y (e ∘ X) μ (e (X p))) =ᵐ[μ]
      (fun p => condDistrib Y X μ (X p)) := by
  have hm : (inferInstance : MeasurableSpace γ).comap (e ∘ X) =
      (inferInstance : MeasurableSpace α).comap X := by
    rw [← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
  have hatom (s : β) :
      (fun p => (condDistrib Y (e ∘ X) μ (e (X p))).real {s}) =ᵐ[μ]
        (fun p => (condDistrib Y X μ (X p)).real {s}) := by
    have he := condDistrib_ae_eq_condExp (e.measurable.comp hX) hY
      (measurableSet_singleton s) (μ := μ)
    rw [hm] at he
    exact he.trans (condDistrib_ae_eq_condExp hX hY (measurableSet_singleton s)).symm
  filter_upwards [ae_all_iff.mpr hatom] with p hp
  apply Measure.ext_of_singleton
  intro s
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hp s)

/-- Conditional laws transform covariantly under a stationary reindexing. The
reindexing of the conditioning variable is invertible, while the ambient map only
needs to preserve the probability law. This derives the uniformity in translation used
in the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_condDistrib_stationary {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] [DiscreteMeasurableSpace β] [Nonempty β]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (t : Ω → Ω) (ht : Measurable t) (hstat : μ.map t = μ)
    (e : α ≃ᵐ α) (he : X ∘ t = e ∘ X) :
    (fun p => condDistrib (Y ∘ t) X μ (X p)) =ᵐ[μ]
      (fun p => condDistrib Y X μ (e (X p))) := by
  have hmap := condDistrib_map (ν := μ) (f := t)
    (X := X) (Y := Y) hX.aemeasurable hY.aemeasurable ht.aemeasurable
  have hmap0 : condDistrib Y X μ =ᵐ[μ.map (X ∘ t)]
      condDistrib (Y ∘ t) (X ∘ t) μ := by
    simpa only [hstat] using hmap
  have hmap' := ae_of_ae_map (hX.comp ht).aemeasurable hmap0
  have hcond := jointLimit_condDistrib_condition_equiv μ X (Y ∘ t) hX (hY.comp ht) e
  rw [he] at hmap'
  exact hcond.symm.trans (Filter.EventuallyEq.symm hmap')

/-- Covariance of real observables, in its expectation-of-product form. All uses in
the joint-limit mixing argument are bounded, hence integrable. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
def jointLimitCovariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  (∫ p, f p * g p ∂μ) - (∫ p, f p ∂μ) * ∫ p, g p ∂μ

theorem jointLimit_bounded_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (c : ℝ) (hb : ∀ p, |f p| ≤ c) : Integrable f μ := by
  apply Integrable.mono' (integrable_const c) hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall hb

theorem jointLimit_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (c : ℝ) (hb : ∀ p, |f p| ≤ c) : |∫ p, f p ∂μ| ≤ c := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f)
      (Filter.Eventually.of_forall hb))

/-- The law of total covariance for a Markov disintegration. The conditional covariance
term and the covariance of conditional means are derived by Fubini and linearity.
Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_totalCovariance {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Kernel α β) [IsMarkovKernel K]
    (f g : β → ℝ) (hf : Measurable f) (hg : Measurable g)
    {c d : ℝ} (hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hfb : ∀ p, |f p| ≤ c) (hgb : ∀ p, |g p| ≤ d) :
    jointLimitCovariance (μ ⊗ₘ K) (fun p => f p.2) (fun p => g p.2) =
      (∫ a, jointLimitCovariance (K a) f g ∂μ) +
        jointLimitCovariance μ (fun a => ∫ p, f p ∂K a) (fun a => ∫ p, g p ∂K a) := by
  have hfgb (p : β) : |f p * g p| ≤ c * d := by
    rw [abs_mul]
    exact mul_le_mul (hfb p) (hgb p) (abs_nonneg _) hc
  have hm (h : β → ℝ) (hh : Measurable h) :
      Measurable (fun a => ∫ p, h p ∂K a) :=
    (hh.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hmf (a : α) : |∫ p, f p ∂K a| ≤ c := jointLimit_integral_bound _ f c hfb
  have hmg (a : α) : |∫ p, g p ∂K a| ≤ d := jointLimit_integral_bound _ g d hgb
  have hmfgi : Integrable (fun a => ∫ p, f p * g p ∂K a) μ :=
    jointLimit_bounded_integrable μ _ (hm _ (hf.mul hg)) (c * d)
      (fun a => jointLimit_integral_bound (K a) _ _ hfgb)
  have hmpi : Integrable (fun a => (∫ p, f p ∂K a) * ∫ p, g p ∂K a) μ := by
    apply jointLimit_bounded_integrable μ _ ((hm f hf).mul (hm g hg)) (c * d)
    intro a
    simp only [Pi.mul_apply]
    rw [abs_mul]
    exact mul_le_mul (hmf a) (hmg a) (abs_nonneg _) hc
  have htower (h : β → ℝ) (hh : Measurable h) (b : ℝ) (hb : ∀ p, |h p| ≤ b) :
      (∫ p, h p.2 ∂(μ ⊗ₘ K)) = ∫ a, ∫ p, h p ∂K a ∂μ := by
    exact Measure.integral_compProd
      (jointLimit_bounded_integrable (μ ⊗ₘ K) _ (hh.comp measurable_snd) b
        (fun p => hb p.2))
  unfold jointLimitCovariance
  rw [htower (fun p => f p * g p) (hf.mul hg) (c * d) hfgb,
    htower f hf c hfb, htower g hg d hgb, integral_sub hmfgi hmpi]
  ring

/-- Stationarity makes the conditional-mean approximation error uniform under
translation: the same `delta A r` works after the conditioning configuration is
reindexed. Together with `jointLimit_condDistrib_stationary`, the integrand is the
error for the translated surface observable. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem JointLimitHypotheses.conditionalMean_translatedApproximation {ι κ V W : Type*}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) (A : Finset κ) (r : ℕ)
    (f : (A → W) → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c)
    (t : ((κ → W) × (ι → V)) → ((κ → W) × (ι → V))) (ht : Measurable t)
    (e : (ι → V) ≃ᵐ (ι → V)) (he : ∀ p, (t p).2 = e p.2)
    (hstat : ∀ n, (D.P n).map t = D.P n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      letI := D.probability n
      (∫ p, |(∫ s, f s ∂jointLimitConditional (D.P n) A (e p.2)) -
        ∫ s, f s ∂D.K A r ((D.B A r).restrict (e p.2))| ∂D.P n) ≤
        c * (D.delta A r + ε) := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  let : IsMarkovKernel (D.K A r) := D.markov A r
  filter_upwards [D.conditionalMean_approximation A r f hc hf ε hε] with n hn
  let L := jointLimitConditional (D.P n) A
  let J := (D.K A r).comap ((D.B A r).restrict : (ι → V) → (D.B A r → V))
    (Finset.measurable_restrict _)
  let H : ((κ → W) × (ι → V)) → ℝ :=
    fun p => |(∫ s, f s ∂L p.2) - ∫ s, f s ∂J p.2|
  have hmL : Measurable (fun p : (κ → W) × (ι → V) => ∫ s, f s ∂L p.2) :=
    ((measurable_of_countable f).stronglyMeasurable.integral_kernel (κ := L)).measurable.comp
      measurable_snd
  have hmJ : Measurable (fun p : (κ → W) × (ι → V) => ∫ s, f s ∂J p.2) :=
    ((measurable_of_countable f).stronglyMeasurable.integral_kernel (κ := J)).measurable.comp
      measurable_snd
  have hH : StronglyMeasurable H :=
    (continuous_abs.measurable.comp (hmL.sub hmJ)).stronglyMeasurable
  have hmap := integral_map_of_stronglyMeasurable (μ := D.P n) ht hH
  rw [hstat n] at hmap
  have heq : (∫ p, |(∫ s, f s ∂L (e p.2)) -
      ∫ s, f s ∂J (e p.2)| ∂D.P n) = ∫ p, H p ∂D.P n := by
    rw [hmap]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by simp only [H, he])
  exact heq.le.trans hn

end TiltedIsing.Impl

end
