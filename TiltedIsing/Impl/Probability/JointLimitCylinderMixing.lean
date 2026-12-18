-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimitMixing

/-! Extension from product cylinders to all bounded joint cylinders, by finite truncation
on the full countable window. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace TiltedIsing.Impl

/-- An arbitrary bounded joint cylinder function, allowing any dependence between all
surface and base values in the two finite windows. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
structure JointLimitJointCylinder (ι κ V W : Type*) where
  surfaceWindow : Finset κ
  baseWindow : Finset ι
  value : ((surfaceWindow → W) × (baseWindow → V)) → ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : ∀ s, |value s| ≤ bound

namespace JointLimitJointCylinder
variable {ι κ V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
  [Countable V] [Countable W] [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
/-- Evaluation of a bounded joint cylinder. -/
def eval (f : JointLimitJointCylinder ι κ V W) (p : (κ → W) × (ι → V)) : ℝ :=
  f.value (jointLimitProjection f.surfaceWindow f.baseWindow p)
theorem measurable_eval (f : JointLimitJointCylinder ι κ V W) : Measurable f.eval :=
  (measurable_of_countable f.value).comp (jointLimitProjection_measurable _ _)
omit [MeasurableSpace V] [MeasurableSpace W] [Countable V] [Countable W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] in
theorem eval_bound (f : JointLimitJointCylinder ι κ V W) (p : (κ → W) × (ι → V)) :
    |f.eval p| ≤ f.bound := f.bounded _
/-- Truncate a cylinder to finitely many joint window values. -/
def truncate (f : JointLimitJointCylinder ι κ V W)
    (F : Finset ((f.surfaceWindow → W) × (f.baseWindow → V))) :
    JointLimitJointCylinder ι κ V W := by
  classical
  exact {
    surfaceWindow := f.surfaceWindow
    baseWindow := f.baseWindow
    value := fun s => if s ∈ F then f.value s else 0
    bound := f.bound
    bound_nonneg := f.bound_nonneg
    bounded := fun s => by split_ifs <;> simp_all [f.bounded, f.bound_nonneg] }

/-- The base factor of a single weighted joint-window atom. -/
def atomBase (f : JointLimitJointCylinder ι κ V W)
    (s : (f.surfaceWindow → W) × (f.baseWindow → V)) : JointLimitCylinder ι V := by
  classical
  exact {
    window := f.baseWindow
    value := fun t => if t = s.2 then f.value s else 0
    bound := f.bound
    bound_nonneg := f.bound_nonneg
    bounded := fun t => by split_ifs <;> simp_all [f.bounded, f.bound_nonneg] }
/-- The surface factor of a joint-window atom. -/
def atomSurface (f : JointLimitJointCylinder ι κ V W)
    (s : (f.surfaceWindow → W) × (f.baseWindow → V)) : JointLimitCylinder κ W := by
  classical
  exact {
    window := f.surfaceWindow
    value := fun t => if t = s.1 then 1 else 0
    bound := 1
    bound_nonneg := by norm_num
    bounded := fun t => by split_ifs <;> norm_num }

omit [MeasurableSpace V] [MeasurableSpace W] [Countable V] [Countable W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] in
private theorem atom_product (f : JointLimitJointCylinder ι κ V W)
    (s : (f.surfaceWindow → W) × (f.baseWindow → V)) (p : (κ → W) × (ι → V)) :
    (f.atomBase s).eval p.2 * (f.atomSurface s).eval p.1 =
      @ite ℝ (jointLimitProjection f.surfaceWindow f.baseWindow p = s)
        (Classical.propDecidable _) (f.value s) 0 := by
  classical
  simp only [atomBase, atomSurface, JointLimitCylinder.eval]
  split_ifs <;> simp_all [jointLimitProjection, Prod.ext_iff]

omit [MeasurableSpace V] [MeasurableSpace W] [Countable V] [Countable W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W] in
/-- Finite truncations are finite sums of product cylinders. -/
theorem truncate_eval (f : JointLimitJointCylinder ι κ V W)
    (F : Finset ((f.surfaceWindow → W) × (f.baseWindow → V))) (p : (κ → W) × (ι → V)) :
    (f.truncate F).eval p =
      ∑ s ∈ F, (f.atomBase s).eval p.2 * (f.atomSurface s).eval p.1 := by
  classical
  simp_rw [atom_product]
  simp [truncate, eval, eq_comm]

/-- A countable-window truncation approximates the cylinder in mean absolute error. -/
theorem exists_truncate (f : JointLimitJointCylinder ι κ V W)
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset ((f.surfaceWindow → W) × (f.baseWindow → V)),
      (∫ p, |f.eval p-(f.truncate F).eval p| ∂Q) ≤ ε := by
  classical
  let μ := jointLimitWindowLaw Q f.surfaceWindow f.baseWindow
  have hd : 0 < ε/(f.bound+1) := div_pos hε (by linarith [f.bound_nonneg])
  obtain ⟨F, hF⟩ := jointLimit_tight_of_atoms (fun _ : ℕ => μ) μ
    (fun _ => tendsto_const_nhds) _ hd
  refine ⟨F, ?_⟩
  have hm : Measurable (fun s => |f.value s-(f.truncate F).value s|) := measurable_of_countable _
  have heq : (∫ p, |f.eval p-(f.truncate F).eval p| ∂Q) =
      ∫ s, |f.value s-(f.truncate F).value s| ∂μ :=
    (integral_map_of_stronglyMeasurable (jointLimitProjection_measurable _ _)
      hm.stronglyMeasurable).symm
  rw [heq]
  have hi : Integrable (fun s => |f.value s-(f.truncate F).value s|) μ := by
    apply jointLimit_bounded_integrable μ _ hm f.bound
    intro s
    dsimp [truncate]
    split_ifs <;> simp_all [f.bounded, f.bound_nonneg]
  have hpoint s : |f.value s-(f.truncate F).value s| ≤
      (F : Set ((f.surfaceWindow → W) × (f.baseWindow → V)))ᶜ.indicator
        (fun _ => f.bound) s := by
    dsimp [truncate]
    by_cases hs : s ∈ F <;> simp [hs, f.bounded]
  calc
    _ ≤ ∫ s, (F : Set ((f.surfaceWindow → W) × (f.baseWindow → V)))ᶜ.indicator
        (fun _ => f.bound) s ∂μ := integral_mono hi
          ((integrable_const f.bound).indicator (Finset.measurableSet F).compl) hpoint
    _ = f.bound*(1-μ.real (F : Set ((f.surfaceWindow → W) × (f.baseWindow → V)))) := by
      rw [integral_indicator_const _ (Finset.measurableSet F).compl, smul_eq_mul, measureReal_compl (Finset.measurableSet F),
        probReal_univ, mul_comm]
    _ ≤ ε := by
      have hb : 0 ≤ f.bound := f.bound_nonneg
      have hb1 : 0 < f.bound+1 := by linarith
      have hh := hF 0
      have hm := mul_le_mul_of_nonneg_left (by linarith :
        1-μ.real (F : Set ((f.surfaceWindow → W) × (f.baseWindow → V))) ≤ ε/(f.bound+1)) hb
      have hfrac : f.bound*(ε/(f.bound+1)) ≤ ε := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hb1).2 (by nlinarith)
      exact hm.trans hfrac
end JointLimitJointCylinder

/-- Mixing of all bounded joint cylinder functions. In particular the indicators of
arbitrary events in any finite joint window are allowed. Separation is cofinite in
the translation group. Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
def JointLimitMixing {G ι κ V W : Type*} [Group G] [MulAction G ι] [MulAction G κ]
    [MeasurableSpace V] [MeasurableSpace W] [Countable V] [Countable W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (Q : Measure ((κ → W) × (ι → V))) : Prop :=
  ∀ f h : JointLimitJointCylinder ι κ V W,
    Tendsto (fun g : G => jointLimitCovariance Q f.eval
      (h.eval ∘ jointLimitTranslation g)) cofinite (𝓝 0)

section Approximation
variable {G ι κ V W : Type*} [Group G] [MulAction G ι] [MulAction G κ]
  [MeasurableSpace V] [MeasurableSpace W] [Countable V] [Countable W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

private theorem truncated_mixing
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hmix : JointLimitProductMixing (G := G) Q)
    (f h : JointLimitJointCylinder ι κ V W)
    (F : Finset ((f.surfaceWindow → W) × (f.baseWindow → V)))
    (H : Finset ((h.surfaceWindow → W) × (h.baseWindow → V))) :
    Tendsto (fun g : G => jointLimitCovariance Q (f.truncate F).eval
      ((h.truncate H).eval ∘ jointLimitTranslation g)) cofinite (𝓝 0) := by
  have hm (v : JointLimitJointCylinder ι κ V W) s :
      Measurable (fun p : (κ → W) × (ι → V) =>
        (v.atomBase s).eval p.2 * (v.atomSurface s).eval p.1) :=
    ((v.atomBase s).measurable_eval.comp measurable_snd).mul
      ((v.atomSurface s).measurable_eval.comp measurable_fst)
  have hb (v : JointLimitJointCylinder ι κ V W) s (p : (κ → W) × (ι → V)) :
      |(v.atomBase s).eval p.2 * (v.atomSurface s).eval p.1| ≤ v.bound := by
    have he := mul_le_mul ((v.atomBase s).eval_bound p.2) ((v.atomSurface s).eval_bound p.1)
      (abs_nonneg _) v.bound_nonneg
    simpa only [abs_mul, JointLimitJointCylinder.atomBase, JointLimitJointCylinder.atomSurface,
      mul_one] using he
  have heq (g : G) : jointLimitCovariance Q (f.truncate F).eval
      ((h.truncate H).eval ∘ jointLimitTranslation g) =
      ∑ s ∈ F, ∑ t ∈ H, jointLimitCovariance Q
        (fun p => (f.atomBase s).eval p.2*(f.atomSurface s).eval p.1)
        (fun p => (h.atomBase t).eval (jointLimitTranslation g p).2 *
          (h.atomSurface t).eval (jointLimitTranslation g p).1) := by
    have h₁ : (f.truncate F).eval = fun p =>
        ∑ s ∈ F, (f.atomBase s).eval p.2*(f.atomSurface s).eval p.1 := by
      funext p
      exact f.truncate_eval F p
    have h₂ : ((h.truncate H).eval ∘ jointLimitTranslation g) = fun p =>
        ∑ t ∈ H, (h.atomBase t).eval (jointLimitTranslation g p).2 *
          (h.atomSurface t).eval (jointLimitTranslation g p).1 := by
      funext p
      exact h.truncate_eval H (jointLimitTranslation g p)
    rw [h₁, h₂]
    exact jointLimit_covariance_finsetSum Q F H _ _ (hm f)
      (fun t => (hm h t).comp (jointLimitReindex_measurable _ _)) f.bound_nonneg (hb f)
      (fun t p => hb h t (jointLimitTranslation g p))
  have ht := tendsto_finsetSum F (fun s _ => tendsto_finsetSum H (fun t _ =>
    hmix (f.atomBase s) (h.atomBase t) (f.atomSurface s) (h.atomSurface t)))
  simp_rw [heq]
  simpa only [Finset.sum_const_zero, jointLimitTranslation, jointLimitReindex] using ht

/-- Approximation by finite joint-window atoms extends product-cylinder mixing to
arbitrary bounded joint cylinders. Stationarity controls the translated truncation error. -/
theorem jointLimit_productMixing_to_mixing
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hstat : ∀ g : G, Q.map (jointLimitTranslation g) = Q)
    (hmix : JointLimitProductMixing (G := G) Q) : JointLimitMixing (G := G) Q := by
  intro f h
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := 2*h.bound+2*f.bound
  let L := C+1
  have hC : 0 ≤ C := by dsimp [C]; linarith [h.bound_nonneg, f.bound_nonneg]
  have hL : 0 < L := by dsimp [L]; linarith
  let η := ε/(2*L)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨F, hF⟩ := f.exists_truncate Q η hη
  obtain ⟨H, hH⟩ := h.exists_truncate Q η hη
  have ht := Metric.tendsto_nhds.mp (truncated_mixing Q hmix f h F H) (ε/2) (by linarith)
  filter_upwards [ht] with g hg
  let t : ((κ → W) × (ι → V)) → ((κ → W) × (ι → V)) := jointLimitTranslation g
  have hmt : Measurable t := jointLimitReindex_measurable _ _
  have hmean : (∫ p, |h.eval (t p)-(h.truncate H).eval (t p)| ∂Q) ≤ η := by
    have hm : StronglyMeasurable (fun p => |h.eval p-(h.truncate H).eval p|) :=
      (continuous_abs.measurable.comp (h.measurable_eval.sub (h.truncate H).measurable_eval)).stronglyMeasurable
    have he := integral_map_of_stronglyMeasurable (μ := Q) hmt hm
    rw [hstat g] at he
    exact he ▸ hH
  have herr := jointLimit_covariance_error Q f.eval (h.eval ∘ t)
    (f.truncate F).eval ((h.truncate H).eval ∘ t)
    f.measurable_eval (h.measurable_eval.comp hmt) (f.truncate F).measurable_eval
    ((h.truncate H).measurable_eval.comp hmt)
    f.bound_nonneg h.bound_nonneg f.eval_bound (fun p => h.eval_bound (t p))
    (f.truncate F).eval_bound (fun p => (h.truncate H).eval_bound (t p))
  have herr' : |jointLimitCovariance Q f.eval (h.eval ∘ t) -
      jointLimitCovariance Q (f.truncate F).eval ((h.truncate H).eval ∘ t)| ≤ C*η := by
    exact herr.trans (by
      have h₁ := mul_le_mul_of_nonneg_left hF (show 0 ≤ 2*h.bound by linarith [h.bound_nonneg])
      have h₂ := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2*f.bound by linarith [f.bound_nonneg])
      dsimp [C]
      linarith)
  have hhalf : L*η = ε/2 := by dsimp [η]; field_simp
  have hsmall : C*η < ε/2 := by rw [← hhalf]; dsimp [L]; nlinarith
  have hg' : |jointLimitCovariance Q (f.truncate F).eval ((h.truncate H).eval ∘ t)| < ε/2 := by
    simpa only [Real.dist_eq, sub_zero] using hg
  change dist (jointLimitCovariance Q f.eval (h.eval ∘ t)) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have htri := abs_add_le
    (jointLimitCovariance Q f.eval (h.eval ∘ t) -
      jointLimitCovariance Q (f.truncate F).eval ((h.truncate H).eval ∘ t))
    (jointLimitCovariance Q (f.truncate F).eval ((h.truncate H).eval ∘ t))
  rw [sub_add_cancel] at htri
  linarith
end Approximation

end TiltedIsing.Impl
end
