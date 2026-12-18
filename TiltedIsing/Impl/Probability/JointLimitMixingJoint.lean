-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimitMixing

import Mathlib.Tactic

/-!
# Mixing transfer for an action on the joint state

Unlike `JointLimitConditionalMixing`, this version lets the group act on the entire pair. The
second coordinate of a translate may therefore depend on the first coordinate, as it does for
common-root translations of interface histories and spins. The proof is the conditional
covariance decomposition: the conditional covariance term and the covariance of conditional
means both tend to zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
namespace TiltedIsing.Impl

/-- A measurable bounded real observable. -/
structure JointLimitBoundedObservable (X : Type*) [MeasurableSpace X] where
  eval : X → ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  measurable_eval : Measurable eval
  eval_bound : ∀ x, |eval x| ≤ bound

/-- Measurability and compatibility of a joint action with its action on the base. -/
structure JointLimitMeasurableJointAction
    (G X Y : Type*) [Group G] [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] : Prop where
  joint_measurable : ∀ g : G, Measurable (fun p : X × Y => g • p)
  base_measurable : ∀ g : G, Measurable (fun x : X => g • x)
  fst_smul : ∀ (g : G) (p : X × Y), (g • p).1 = g • p.1

/-- The regular conditional distribution of the second coordinate given the first. -/
def jointLimitJointConditionalKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q] : Kernel X Y := by
  letI : Nonempty (X × Y) := nonempty_of_isProbabilityMeasure Q
  letI : Nonempty Y := ⟨(Classical.choice (inferInstance : Nonempty (X × Y))).2⟩
  exact condDistrib Prod.snd Prod.fst Q

instance jointLimitJointConditionalKernel_markov {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q] :
    IsMarkovKernel (jointLimitJointConditionalKernel Q) := by
  unfold jointLimitJointConditionalKernel
  infer_instance

/-- The conditional mean of a spin observable after translating the full joint state. -/
def jointLimitJointConditionalMean {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (h : JointLimitBoundedObservable Y) (g : G) (x : X) : ℝ :=
  ∫ y, h.eval ((g⁻¹ • (x, y)).2) ∂jointLimitJointConditionalKernel Q x

/-- Expected absolute conditional covariance when the group acts on the joint state. -/
def jointLimitJointConditionalCovariance {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (f h : JointLimitBoundedObservable Y) (g : G) : ℝ :=
  let μ := Q.map Prod.fst
  MeasureTheory.integral μ (fun x =>
    |jointLimitCovariance (jointLimitJointConditionalKernel Q x) f.eval
      (fun y => h.eval ((g⁻¹ • (x, y)).2))|)

/-- Mixing of conditional means for a selected family of observables on the spin coordinate.
The second mean is formed after applying the same full-state action that translates the
observable. -/
def JointLimitJointConditionalMeansMixingOn {G X Y O : Type*} [Group G] [Countable G]
    [Infinite G] [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (observe : O → JointLimitBoundedObservable Y)
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q] : Prop :=
  ∀ (a b : JointLimitBoundedObservable X) (f h : O),
    Tendsto (fun g : G => jointLimitCovariance (Q.map Prod.fst)
      (fun x => a.eval x * jointLimitJointConditionalMean Q (observe f) (1 : G) x)
      (fun x => b.eval (g⁻¹ • x) * jointLimitJointConditionalMean Q (observe h) g x))
      cofinite (𝓝 0)

/-- Product-observable mixing for a measurable action on the whole joint state, restricted to
a selected observable family on the second coordinate. -/
def JointLimitJointProductMixingOn {G X Y O : Type*} [Group G] [Countable G] [Infinite G]
    [MulAction G X] [MulAction G (X × Y)] [MeasurableSpace X] [MeasurableSpace Y]
    (observe : O → JointLimitBoundedObservable Y)
    (Q : Measure (X × Y)) : Prop :=
  ∀ (a b : JointLimitBoundedObservable X) (f h : O),
    Tendsto (fun g : G => jointLimitCovariance Q
      (fun p => a.eval p.1 * (observe f).eval p.2)
      (fun p => b.eval (g⁻¹ • p.1) * (observe h).eval ((g⁻¹ • p).2)))
      cofinite (𝓝 0)

/-- Mixing of conditional means for all bounded measurable spin observables. -/
def JointLimitJointConditionalMeansMixing {G X Y : Type*} [Group G] [Countable G]
    [Infinite G] [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q] : Prop :=
  JointLimitJointConditionalMeansMixingOn (G := G) (X := X) (Y := Y)
    (O := JointLimitBoundedObservable Y)
    (fun f => f) Q

/-- Strong mixing of the rooted-history marginal, tested on all bounded measurable observables.
For countable discrete history carriers this is the usual event-mixing formulation of the rooted
reference law. -/
def JointLimitJointBaseMixing {G X : Type*} [Group G] [Countable G] [Infinite G]
    [MulAction G X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  (∀ g : G, μ.map (fun x : X => g • x) = μ) ∧
  ∀ (a b : JointLimitBoundedObservable X),
    Tendsto (fun g : G => jointLimitCovariance μ a.eval
      (fun x => b.eval (g⁻¹ • x))) cofinite (𝓝 0)

/-- The conditional spin mean under the joint law's regular conditional kernel, before applying
any translation. -/
def jointLimitJointKernelMean {G X Y : Type*} [Group G] [MulAction G X]
    [MulAction G (X × Y)] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (h : JointLimitBoundedObservable Y) (x : X) : ℝ :=
  ∫ y, h.eval y ∂jointLimitJointConditionalKernel Q x

/-- Translation covariance of an infinite-height conditional kernel, expressed in the form used
by the common-root action: conditioning a translated spin observable at a rooted history is the
same as evaluating its unshifted mean at the translated history. -/
def JointLimitJointConditionalMeanCovariant {G X Y : Type*} [Group G] [MulAction G X]
    [MulAction G (X × Y)] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q] : Prop :=
  ∀ (h : JointLimitBoundedObservable Y) (g : G),
    (fun x => jointLimitJointConditionalMean Q h g x) =ᵐ[Q.map Prod.fst]
      (fun x => jointLimitJointKernelMean (G := G) (X := X) (Y := Y)
        Q h (g⁻¹ • x))

/-- Covariance of the conditional kernel turns its translated conditional means into functions
of the translated rooted history. Rooted-history mixing then proves the conditional-means clause
of the joint-limit transfer, without mixing over representatives of one common-root history. -/
theorem jointLimit_jointAction_conditionalMeansMixing_of_baseMixing
    {G X Y O : Type*} [Group G] [Countable G] [Infinite G]
    [MulAction G X] [MulAction G (X × Y)] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (observe : O → JointLimitBoundedObservable Y)
    (hbase : JointLimitJointBaseMixing (G := G) (Q.map Prod.fst))
    (hcov : JointLimitJointConditionalMeanCovariant (G := G) Q) :
    JointLimitJointConditionalMeansMixingOn (G := G) observe Q := by
  intro a b f h
  let μ := Q.map Prod.fst
  let K := jointLimitJointConditionalKernel Q
  let mf : X → ℝ := fun x =>
    jointLimitJointKernelMean (G := G) (X := X) (Y := Y) Q (observe f) x
  let mh : X → ℝ := fun x =>
    jointLimitJointKernelMean (G := G) (X := X) (Y := Y) Q (observe h) x
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hmFmeas : Measurable mf := by
    change Measurable (fun x => ∫ y, (observe f).eval y ∂K x)
    have hstrong : StronglyMeasurable
        (fun p : X × Y => (observe f).eval p.2) :=
      ((observe f).measurable_eval.comp measurable_snd).stronglyMeasurable
    exact (hstrong.integral_kernel_prod_right' (κ := K)).measurable
  have hmHmeas : Measurable mh := by
    change Measurable (fun x => ∫ y, (observe h).eval y ∂K x)
    have hstrong : StronglyMeasurable
        (fun p : X × Y => (observe h).eval p.2) :=
      ((observe h).measurable_eval.comp measurable_snd).stronglyMeasurable
    exact (hstrong.integral_kernel_prod_right' (κ := K)).measurable
  have hmFbound (x : X) : |mf x| ≤ (observe f).bound := by
    letI : IsProbabilityMeasure (K x) := by infer_instance
    exact jointLimit_integral_bound (K x) (observe f).eval (observe f).bound
      (observe f).eval_bound
  have hmHbound (x : X) : |mh x| ≤ (observe h).bound := by
    letI : IsProbabilityMeasure (K x) := by infer_instance
    exact jointLimit_integral_bound (K x) (observe h).eval (observe h).bound
      (observe h).eval_bound
  let A : JointLimitBoundedObservable X :=
    ⟨fun x => a.eval x * mf x, a.bound * (observe f).bound,
      mul_nonneg a.bound_nonneg (observe f).bound_nonneg,
      a.measurable_eval.mul hmFmeas, fun x => by
        rw [abs_mul]
        exact mul_le_mul (a.eval_bound x) (hmFbound x) (abs_nonneg _) a.bound_nonneg⟩
  let B : JointLimitBoundedObservable X :=
    ⟨fun x => b.eval x * mh x, b.bound * (observe h).bound,
      mul_nonneg b.bound_nonneg (observe h).bound_nonneg,
      b.measurable_eval.mul hmHmeas, fun x => by
        rw [abs_mul]
        exact mul_le_mul (b.eval_bound x) (hmHbound x) (abs_nonneg _) b.bound_nonneg⟩
  have hmix := hbase.2 A B
  have hfirst : (fun x => a.eval x *
      jointLimitJointConditionalMean Q (observe f) (1 : G) x) =ᵐ[μ] A.eval := by
    filter_upwards with x
    simp [A, mf, jointLimitJointConditionalMean, jointLimitJointKernelMean,
      jointLimitJointConditionalKernel]
  have hcovEq (g : G) : jointLimitCovariance μ
      (fun x => a.eval x * jointLimitJointConditionalMean Q (observe f) (1 : G) x)
      (fun x => b.eval (g⁻¹ • x) *
        jointLimitJointConditionalMean Q (observe h) g x) =
      jointLimitCovariance μ A.eval (fun x => B.eval (g⁻¹ • x)) := by
    have hcovariant := hcov (observe h) g
    have hsecond : (fun x => b.eval (g⁻¹ • x) *
        jointLimitJointConditionalMean Q (observe h) g x) =ᵐ[μ]
        (fun x => B.eval (g⁻¹ • x)) := by
      filter_upwards [hcovariant] with x hx
      change b.eval (g⁻¹ • x) *
          jointLimitJointConditionalMean Q (observe h) g x =
        b.eval (g⁻¹ • x) * jointLimitJointKernelMean Q (observe h) (g⁻¹ • x)
      rw [hx]
    have hprod : ∫ x,
        (a.eval x * jointLimitJointConditionalMean Q (observe f) (1 : G) x) *
          (b.eval (g⁻¹ • x) * jointLimitJointConditionalMean Q (observe h) g x) ∂μ =
        ∫ x, A.eval x * B.eval (g⁻¹ • x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfirst, hsecond] with x hfx hhx
      rw [hfx, hhx]
    have hleft : ∫ x, a.eval x *
        jointLimitJointConditionalMean Q (observe f) (1 : G) x ∂μ =
        ∫ x, A.eval x ∂μ := integral_congr_ae hfirst
    have hright : ∫ x, b.eval (g⁻¹ • x) *
        jointLimitJointConditionalMean Q (observe h) g x ∂μ =
        ∫ x, B.eval (g⁻¹ • x) ∂μ := integral_congr_ae hsecond
    unfold jointLimitCovariance
    rw [hprod, hleft, hright]
  exact (Filter.tendsto_congr hcovEq).2 hmix

/-- Conditional-mean mixing for a selected observable family only needs covariance of the
conditional kernel on that family. This is the form used by the Ising application, whose
observables are finite spin cylinders. -/
theorem jointLimit_jointAction_conditionalMeansMixingOn_of_baseMixing
    {G X Y O : Type*} [Group G] [Countable G] [Infinite G]
    [MulAction G X] [MulAction G (X × Y)] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (observe : O → JointLimitBoundedObservable Y)
    (hbase : JointLimitJointBaseMixing (G := G) (Q.map Prod.fst))
    (hcov : ∀ (h : O) (g : G),
      (fun x => jointLimitJointConditionalMean Q (observe h) g x) =ᵐ[Q.map Prod.fst]
        (fun x => jointLimitJointKernelMean (G := G) (X := X) (Y := Y)
          Q (observe h) (g⁻¹ • x))) :
    JointLimitJointConditionalMeansMixingOn (G := G) observe Q := by
  intro a b f h
  let μ := Q.map Prod.fst
  let K := jointLimitJointConditionalKernel Q
  let mf : X → ℝ := fun x =>
    jointLimitJointKernelMean (G := G) (X := X) (Y := Y) Q (observe f) x
  let mh : X → ℝ := fun x =>
    jointLimitJointKernelMean (G := G) (X := X) (Y := Y) Q (observe h) x
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hmFmeas : Measurable mf := by
    change Measurable (fun x => ∫ y, (observe f).eval y ∂K x)
    have hstrong : StronglyMeasurable
        (fun p : X × Y => (observe f).eval p.2) :=
      ((observe f).measurable_eval.comp measurable_snd).stronglyMeasurable
    exact (hstrong.integral_kernel_prod_right' (κ := K)).measurable
  have hmHmeas : Measurable mh := by
    change Measurable (fun x => ∫ y, (observe h).eval y ∂K x)
    have hstrong : StronglyMeasurable
        (fun p : X × Y => (observe h).eval p.2) :=
      ((observe h).measurable_eval.comp measurable_snd).stronglyMeasurable
    exact (hstrong.integral_kernel_prod_right' (κ := K)).measurable
  have hmFbound (x : X) : |mf x| ≤ (observe f).bound := by
    letI : IsProbabilityMeasure (K x) := by infer_instance
    exact jointLimit_integral_bound (K x) (observe f).eval (observe f).bound
      (observe f).eval_bound
  have hmHbound (x : X) : |mh x| ≤ (observe h).bound := by
    letI : IsProbabilityMeasure (K x) := by infer_instance
    exact jointLimit_integral_bound (K x) (observe h).eval (observe h).bound
      (observe h).eval_bound
  let A : JointLimitBoundedObservable X :=
    ⟨fun x => a.eval x * mf x, a.bound * (observe f).bound,
      mul_nonneg a.bound_nonneg (observe f).bound_nonneg,
      a.measurable_eval.mul hmFmeas, fun x => by
        rw [abs_mul]
        exact mul_le_mul (a.eval_bound x) (hmFbound x) (abs_nonneg _) a.bound_nonneg⟩
  let B : JointLimitBoundedObservable X :=
    ⟨fun x => b.eval x * mh x, b.bound * (observe h).bound,
      mul_nonneg b.bound_nonneg (observe h).bound_nonneg,
      b.measurable_eval.mul hmHmeas, fun x => by
        rw [abs_mul]
        exact mul_le_mul (b.eval_bound x) (hmHbound x) (abs_nonneg _) b.bound_nonneg⟩
  have hmix := hbase.2 A B
  have hfirst : (fun x => a.eval x *
      jointLimitJointConditionalMean Q (observe f) (1 : G) x) =ᵐ[μ] A.eval := by
    filter_upwards with x
    simp [A, mf, jointLimitJointConditionalMean, jointLimitJointKernelMean,
      jointLimitJointConditionalKernel]
  have hcovEq (g : G) : jointLimitCovariance μ
      (fun x => a.eval x * jointLimitJointConditionalMean Q (observe f) (1 : G) x)
      (fun x => b.eval (g⁻¹ • x) *
        jointLimitJointConditionalMean Q (observe h) g x) =
      jointLimitCovariance μ A.eval (fun x => B.eval (g⁻¹ • x)) := by
    have hcovariant := hcov h g
    have hsecond : (fun x => b.eval (g⁻¹ • x) *
        jointLimitJointConditionalMean Q (observe h) g x) =ᵐ[μ]
        (fun x => B.eval (g⁻¹ • x)) := by
      filter_upwards [hcovariant] with x hx
      change b.eval (g⁻¹ • x) *
          jointLimitJointConditionalMean Q (observe h) g x =
        b.eval (g⁻¹ • x) * jointLimitJointKernelMean Q (observe h) (g⁻¹ • x)
      rw [hx]
    have hprod : ∫ x,
        (a.eval x * jointLimitJointConditionalMean Q (observe f) (1 : G) x) *
          (b.eval (g⁻¹ • x) * jointLimitJointConditionalMean Q (observe h) g x) ∂μ =
        ∫ x, A.eval x * B.eval (g⁻¹ • x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfirst, hsecond] with x hfx hhx
      rw [hfx, hhx]
    have hleft : ∫ x, a.eval x *
        jointLimitJointConditionalMean Q (observe f) (1 : G) x ∂μ =
        ∫ x, A.eval x ∂μ := integral_congr_ae hfirst
    have hright : ∫ x, b.eval (g⁻¹ • x) *
        jointLimitJointConditionalMean Q (observe h) g x ∂μ =
        ∫ x, B.eval (g⁻¹ • x) ∂μ := integral_congr_ae hsecond
    unfold jointLimitCovariance
    rw [hprod, hleft, hright]
  exact (Filter.tendsto_congr hcovEq).2 hmix

/-- Product mixing for all bounded measurable observables on both coordinates. -/
def JointLimitJointProductMixing {G X Y : Type*} [Group G] [Countable G] [Infinite G]
    [MulAction G X] [MulAction G (X × Y)] [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Measure (X × Y)) : Prop :=
  JointLimitJointProductMixingOn (G := G) (X := X) (Y := Y)
    (O := JointLimitBoundedObservable Y) (fun f => f) Q

private theorem jointLimitJoint_totalCovariance {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (A B : X × Y → ℝ) (hA : Measurable A) (hB : Measurable B)
    (CA CB : ℝ) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hAb : ∀ p, |A p| ≤ CA) (hBb : ∀ p, |B p| ≤ CB) :
    jointLimitCovariance Q A B =
      (∫ x, jointLimitCovariance (jointLimitJointConditionalKernel Q x)
        (fun y => A (x, y)) (fun y => B (x, y)) ∂Q.map Prod.fst) +
      jointLimitCovariance (Q.map Prod.fst)
        (fun x => ∫ y, A (x, y) ∂jointLimitJointConditionalKernel Q x)
        (fun x => ∫ y, B (x, y) ∂jointLimitJointConditionalKernel Q x) := by
  let μ := Q.map Prod.fst
  let K := jointLimitJointConditionalKernel Q
  let mA : X → ℝ := fun x => ∫ y, A (x, y) ∂K x
  let mB : X → ℝ := fun x => ∫ y, B (x, y) ∂K x
  let mAB : X → ℝ := fun x => ∫ y, A (x, y) * B (x, y) ∂K x
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hdis : μ ⊗ₘ K = Q := by
    letI : Nonempty (X × Y) := nonempty_of_isProbabilityMeasure Q
    letI : Nonempty Y := ⟨(Classical.choice (inferInstance : Nonempty (X × Y))).2⟩
    dsimp [μ, K, jointLimitJointConditionalKernel]
    simpa using compProd_map_condDistrib (μ := Q) (X := Prod.fst) (Y := Prod.snd)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hAsec (x : X) : Measurable (fun y : Y => A (x, y)) := by
    exact hA.comp (measurable_const.prodMk measurable_id)
  have hBsec (x : X) : Measurable (fun y : Y => B (x, y)) := by
    exact hB.comp (measurable_const.prodMk measurable_id)
  have hABsec (x : X) : Measurable (fun y : Y => A (x, y) * B (x, y)) :=
    (hAsec x).mul (hBsec x)
  have hmA : Measurable mA :=
    (hA.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hmB : Measurable mB :=
    (hB.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hmAB : Measurable mAB :=
    ((hA.mul hB).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hmAb (x : X) : |mA x| ≤ CA := by
    letI : IsProbabilityMeasure (K x) := by infer_instance
    exact jointLimit_integral_bound (K x) (fun y => A (x, y)) CA (fun y => hAb (x, y))
  have hmBb (x : X) : |mB x| ≤ CB := by
    letI : IsProbabilityMeasure (K x) := by infer_instance
    exact jointLimit_integral_bound (K x) (fun y => B (x, y)) CB (fun y => hBb (x, y))
  have hmABb (x : X) : |mAB x| ≤ CA * CB := by
    letI : IsProbabilityMeasure (K x) := by infer_instance
    apply jointLimit_integral_bound
    intro y
    rw [abs_mul]
    exact mul_le_mul (hAb (x, y)) (hBb (x, y)) (abs_nonneg _) hCA
  have hmeanA : ∫ p, A p ∂Q = ∫ x, mA x ∂μ := by
    rw [← hdis]
    have hI := jointLimit_bounded_integrable (μ ⊗ₘ K) A hA CA hAb
    rw [Measure.integral_compProd hI]
  have hmeanB : ∫ p, B p ∂Q = ∫ x, mB x ∂μ := by
    rw [← hdis]
    have hI := jointLimit_bounded_integrable (μ ⊗ₘ K) B hB CB hBb
    rw [Measure.integral_compProd hI]
  have hmeanAB : ∫ p, A p * B p ∂Q = ∫ x, mAB x ∂μ := by
    rw [← hdis]
    have hI := jointLimit_bounded_integrable (μ ⊗ₘ K) (fun p => A p * B p)
      (hA.mul hB) (CA * CB) (by
        intro p
        rw [abs_mul]
        exact mul_le_mul (hAb p) (hBb p) (abs_nonneg _) hCA)
    rw [Measure.integral_compProd hI]
  have hmcov : Integrable (fun x => mA x * mB x) μ :=
    jointLimit_bounded_integrable μ (fun x => mA x * mB x) (hmA.mul hmB)
      (CA * CB) (by
        intro x
        rw [abs_mul]
        exact mul_le_mul (hmAb x) (hmBb x) (abs_nonneg _) hCA)
  have hcovK : Integrable (fun x => mAB x - mA x * mB x) μ := by
    exact (jointLimit_bounded_integrable μ mAB hmAB (CA * CB) hmABb).sub hmcov
  have hcovKint :
      ∫ x, mAB x - mA x * mB x ∂μ =
        (∫ x, mAB x ∂μ) - ∫ x, mA x * mB x ∂μ := by
    rw [integral_sub
      (jointLimit_bounded_integrable μ mAB hmAB (CA * CB) hmABb) hmcov]
  have hcovμ : jointLimitCovariance μ mA mB =
      (∫ x, mA x * mB x ∂μ) - (∫ x, mA x ∂μ) * ∫ x, mB x ∂μ := rfl
  have hinner (x : X) : jointLimitCovariance (K x)
      (fun y => A (x, y)) (fun y => B (x, y)) = mAB x - mA x * mB x := by
    rfl
  have hfirst :
      (∫ x, jointLimitCovariance (K x) (fun y => A (x, y))
        (fun y => B (x, y)) ∂μ) = ∫ x, mAB x - mA x * mB x ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hinner
  unfold jointLimitCovariance
  rw [hmeanAB, hmeanA, hmeanB]
  calc
    _ = ((∫ x, mAB x ∂μ) - ∫ x, mA x * mB x ∂μ) +
        ((∫ x, mA x * mB x ∂μ) - (∫ x, mA x ∂μ) * ∫ x, mB x ∂μ) := by ring
    _ = (∫ x, mAB x - mA x * mB x ∂μ) +
        ((∫ x, mA x * mB x ∂μ) - (∫ x, mA x ∂μ) * ∫ x, mB x ∂μ) := by
      rw [integral_sub (jointLimit_bounded_integrable μ mAB hmAB (CA*CB) hmABb) hmcov]
    _ = (∫ x, jointLimitCovariance (K x)
        (fun y => A (x, y)) (fun y => B (x, y)) ∂μ) +
        jointLimitCovariance μ mA mB := by rw [← hfirst, hcovμ]

/-- A bounded-observable covariance is controlled by twice the product of the uniform bounds. -/
theorem jointLimitJoint_covariance_abs_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f h : Ω → ℝ)
    (Bf Bh : ℝ) (hBf : 0 ≤ Bf) (hBh : 0 ≤ Bh)
    (hf : ∀ x, |f x| ≤ Bf) (hh : ∀ x, |h x| ≤ Bh) :
    |jointLimitCovariance μ f h| ≤ 2 * Bf * Bh := by
  have hp : ∀ x, |f x * h x| ≤ Bf * Bh := by
    intro x
    rw [abs_mul]
    exact mul_le_mul (hf x) (hh x) (abs_nonneg _) hBf
  have hprod := jointLimit_integral_bound μ (fun x => f x * h x) (Bf * Bh) hp
  have hfi := jointLimit_integral_bound μ f Bf hf
  have hhi := jointLimit_integral_bound μ h Bh hh
  unfold jointLimitCovariance
  calc
    _ ≤ |∫ x, f x * h x ∂μ| + |(∫ x, f x ∂μ) * ∫ x, h x ∂μ| := abs_sub _ _
    _ ≤ Bf * Bh + Bf * Bh := by
      apply add_le_add hprod
      rw [abs_mul]
      exact mul_le_mul hfi hhi (abs_nonneg _) hBf
    _ = 2 * Bf * Bh := by ring

/-- Mixing transfer for a selected spin-observable family. It is enough that the expected
conditional covariance and the covariance of conditional means both vanish under cofinite
translation. -/
theorem jointLimit_jointAction_mixingTransferOn {G X Y O : Type*} [Group G] [Countable G]
    [Infinite G] [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (hact : JointLimitMeasurableJointAction G X Y)
    (observe : O → JointLimitBoundedObservable Y)
    (hmean : JointLimitJointConditionalMeansMixingOn (G := G) observe Q)
    (hcov : ∀ (f h : O),
      Tendsto (fun g : G => jointLimitJointConditionalCovariance Q
        (observe f) (observe h) g) cofinite (𝓝 0)) :
    JointLimitJointProductMixingOn (G := G) observe Q := by
  intro a b f₀ h₀
  let f := observe f₀
  let h := observe h₀
  change Tendsto (fun g : G => jointLimitCovariance Q
    (fun p => a.eval p.1 * f.eval p.2)
    (fun p => b.eval (g⁻¹ • p.1) * h.eval ((g⁻¹ • p).2))) cofinite (𝓝 0)
  have hmean_cov := hmean a b f₀ h₀
  have hfirst := hcov f₀ h₀
  rw [Metric.tendsto_nhds] at hmean_cov hfirst ⊢
  intro ε hε
  have hden : 0 < 2 * (a.bound * b.bound + 1) := by
    nlinarith [a.bound_nonneg, b.bound_nonneg]
  filter_upwards [hmean_cov (ε / 2) (by linarith), hfirst (ε / (2 *
    (a.bound * b.bound + 1))) (div_pos hε hden)] with g hm hc
  let A : X × Y → ℝ := fun p => a.eval p.1 * f.eval p.2
  let B : X × Y → ℝ := fun p => b.eval (g⁻¹ • p.1) * h.eval ((g⁻¹ • p).2)
  have hA : Measurable A := by
    exact (a.measurable_eval.comp measurable_fst).mul
      (f.measurable_eval.comp measurable_snd)
  have hB : Measurable B := by
    have hbase : Measurable (fun p : X × Y => g⁻¹ • p.1) := by
      exact (hact.base_measurable g⁻¹).comp measurable_fst
    have hjointSecond : Measurable (fun p : X × Y => (g⁻¹ • p).2) := by
      exact measurable_snd.comp (hact.joint_measurable g⁻¹)
    exact (b.measurable_eval.comp hbase).mul (h.measurable_eval.comp hjointSecond)
  have hAb (p : X × Y) : |A p| ≤ a.bound * f.bound := by
    rw [abs_mul]
    exact mul_le_mul (a.eval_bound p.1) (f.eval_bound p.2) (abs_nonneg _) a.bound_nonneg
  have hBb (p : X × Y) : |B p| ≤ b.bound * h.bound := by
    rw [abs_mul]
    exact mul_le_mul (b.eval_bound _) (h.eval_bound _) (abs_nonneg _) b.bound_nonneg
  let μ := Q.map Prod.fst
  let K := jointLimitJointConditionalKernel Q
  let cfun : X → ℝ := fun x => jointLimitCovariance (K x) f.eval
    (fun y => h.eval ((g⁻¹ • (x, y)).2))
  let mA : X → ℝ := fun x => a.eval x * jointLimitJointConditionalMean Q f (1 : G) x
  let mB : X → ℝ := fun x => b.eval (g⁻¹ • x) * jointLimitJointConditionalMean Q h g x
  have hbase : Measurable (fun x : X => g⁻¹ • x) := hact.base_measurable g⁻¹
  have hjointSecond : Measurable (fun p : X × Y => (g⁻¹ • p).2) :=
    measurable_snd.comp (hact.joint_measurable g⁻¹)
  have hleft : Measurable (fun p : X × Y => f.eval p.2) :=
    f.measurable_eval.comp measurable_snd
  have hright : Measurable (fun p : X × Y => h.eval ((g⁻¹ • p).2)) :=
    h.measurable_eval.comp hjointSecond
  have hprod : Measurable (fun p : X × Y => f.eval p.2 * h.eval ((g⁻¹ • p).2)) :=
    hleft.mul hright
  have hmeasCF : Measurable cfun := by
    change Measurable (fun x =>
      (∫ y, f.eval y * h.eval ((g⁻¹ • (x, y)).2) ∂K x) -
        (∫ y, f.eval y ∂K x) * ∫ y, h.eval ((g⁻¹ • (x, y)).2) ∂K x)
    exact ((hprod.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable).sub
      (((hleft.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable).mul
        ((hright.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable))
  have hcb (x : X) : |cfun x| ≤ 2 * f.bound * h.bound := by
    letI : IsProbabilityMeasure (K x) := by infer_instance
    exact jointLimitJoint_covariance_abs_bound (K x) f.eval
      (fun y => h.eval ((g⁻¹ • (x, y)).2)) f.bound h.bound
      f.bound_nonneg h.bound_nonneg f.eval_bound (fun y => h.eval_bound _)
  have htotal := jointLimitJoint_totalCovariance (G := G) (X := X) (Y := Y) Q A B hA hB
    (a.bound * f.bound) (b.bound * h.bound)
    (mul_nonneg a.bound_nonneg f.bound_nonneg)
    (mul_nonneg b.bound_nonneg h.bound_nonneg) hAb hBb
  have hcond_integrable : Integrable (fun x => a.eval x * b.eval (g⁻¹ • x) * cfun x) μ := by
    have hbound (x : X) :
        |a.eval x * b.eval (g⁻¹ • x) * cfun x| ≤
          (a.bound * b.bound) * (2 * f.bound * h.bound) := by
      rw [abs_mul, abs_mul]
      calc
        _ = (|a.eval x| * |b.eval (g⁻¹ • x)|) * |cfun x| := by ring
        _ ≤ (a.bound * b.bound) * |cfun x| := by
          exact mul_le_mul
            (mul_le_mul (a.eval_bound x) (b.eval_bound (g⁻¹ • x))
              (abs_nonneg _) a.bound_nonneg)
                (le_refl _) (abs_nonneg _) (mul_nonneg a.bound_nonneg b.bound_nonneg)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcb x)
          (mul_nonneg a.bound_nonneg b.bound_nonneg)
    exact jointLimit_bounded_integrable μ _
      ((a.measurable_eval.mul (b.measurable_eval.comp hbase)).mul hmeasCF)
      (a.bound*b.bound*(2*f.bound*h.bound))
      (by intro x; simpa [mul_assoc, mul_left_comm, mul_comm] using hbound x)
  have hmajorMeas : Measurable (fun x : X => a.bound * b.bound * |cfun x|) := by
    exact (measurable_const : Measurable (fun _ : X => a.bound * b.bound)).mul
      (continuous_abs.measurable.comp hmeasCF)
  have hcondPoint :
      |∫ x, a.eval x * b.eval (g⁻¹ • x) * cfun x ∂μ| ≤
        a.bound * b.bound * jointLimitJointConditionalCovariance Q f h g := by
    calc
      _ ≤ ∫ x, |a.eval x * b.eval (g⁻¹ • x) * cfun x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, a.bound * b.bound * |cfun x| ∂μ := by
        apply integral_mono
        · exact hcond_integrable.abs
        · exact jointLimit_bounded_integrable μ _
            hmajorMeas
            (a.bound * b.bound * (2 * f.bound * h.bound)) (by
              intro x
              rw [abs_of_nonneg (mul_nonneg
                (mul_nonneg a.bound_nonneg b.bound_nonneg) (abs_nonneg _))]
              exact mul_le_mul_of_nonneg_left (hcb x)
                (mul_nonneg a.bound_nonneg b.bound_nonneg))
        · intro x
          change |a.eval x * b.eval (g⁻¹ • x) * cfun x| ≤
            a.bound * b.bound * |cfun x|
          rw [abs_mul, abs_mul]
          calc
            _ = (|a.eval x| * |b.eval (g⁻¹ • x)|) * |cfun x| := by ring
            _ ≤ a.bound * b.bound * |cfun x| := by
              exact mul_le_mul
                (mul_le_mul (a.eval_bound x) (b.eval_bound (g⁻¹ • x))
                  (abs_nonneg _) a.bound_nonneg)
                (le_refl _) (abs_nonneg _) (mul_nonneg a.bound_nonneg b.bound_nonneg)
      _ = _ := by
        rw [integral_const_mul]
        simp [jointLimitJointConditionalCovariance, cfun, K, μ]
  have hmeanPoint : |jointLimitCovariance μ mA mB| < ε / 2 := by
    simpa [mA, mB, jointLimitJointConditionalMean] using hm
  have hcovPoint : jointLimitJointConditionalCovariance Q f h g <
      ε / (2 * (a.bound * b.bound + 1)) := by
    have hnonneg : 0 ≤ jointLimitJointConditionalCovariance Q f h g := by
      unfold jointLimitJointConditionalCovariance
      exact integral_nonneg (fun _ => abs_nonneg _)
    have hdist := hc
    rw [Real.dist_eq] at hdist
    simpa [f, h, Real.dist_eq, abs_of_nonneg hnonneg] using hdist
  have hdecomp : jointLimitCovariance Q A B =
      (∫ x, a.eval x * b.eval (g⁻¹ • x) * cfun x ∂μ) +
        jointLimitCovariance μ mA mB := by
    have hmeanA' :
        (fun x => ∫ y, A (x, y) ∂K x) = mA := by
      funext x
      change (∫ y, a.eval x * f.eval y ∂K x) =
        a.eval x * jointLimitJointConditionalMean Q f (1 : G) x
      rw [integral_const_mul]
      simp [jointLimitJointConditionalMean, K]
    have hmeanB' :
        (fun x => ∫ y, B (x, y) ∂K x) = mB := by
      funext x
      change (∫ y, b.eval (g⁻¹ • x) * h.eval ((g⁻¹ • (x, y)).2) ∂K x) =
        b.eval (g⁻¹ • x) * jointLimitJointConditionalMean Q h g x
      rw [integral_const_mul]
      simp [jointLimitJointConditionalMean, K]
    have hcovK' : ∀ x, jointLimitCovariance (K x)
        (fun y => A (x, y)) (fun y => B (x, y)) =
          a.eval x * b.eval (g⁻¹ • x) * cfun x := by
      intro x
      have hproj (y : Y) : (g⁻¹ • (x, y)).1 = g⁻¹ • x :=
        hact.fst_smul g⁻¹ (x, y)
      let c := a.eval x
      let d := b.eval (g⁻¹ • x)
      let u : Y → ℝ := f.eval
      let v : Y → ℝ := fun y => h.eval ((g⁻¹ • (x, y)).2)
      have hprod :
          (∫ y, A (x, y) * B (x, y) ∂K x) = c * d * (∫ y, u y * v y ∂K x) := by
        calc
          _ = ∫ y, (c * d) * (u y * v y) ∂K x := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun y => by
              dsimp [A, B, c, d, u, v]
              ring)
          _ = _ := by rw [integral_const_mul]
      have hmeanU : (∫ y, A (x, y) ∂K x) = c * (∫ y, u y ∂K x) := by
        dsimp [A, c, u]
        rw [integral_const_mul]
      have hmeanV : (∫ y, B (x, y) ∂K x) = d * (∫ y, v y ∂K x) := by
        dsimp [B, d, v]
        rw [integral_const_mul]
      unfold jointLimitCovariance
      rw [hprod, hmeanU, hmeanV]
      simp [cfun, jointLimitCovariance, K, u, v, c, d]
      ring_nf
    rw [jointLimitJoint_totalCovariance (G := G) (X := X) (Y := Y) Q A B hA hB
      (a.bound*f.bound) (b.bound*h.bound)
      (mul_nonneg a.bound_nonneg f.bound_nonneg)
      (mul_nonneg b.bound_nonneg h.bound_nonneg) hAb hBb]
    congr 1
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall hcovK'
    · rw [hmeanA', hmeanB']
  have htotBound : |jointLimitCovariance Q A B| < ε := by
    rw [hdecomp]
    have hfirst : |∫ x, a.eval x * b.eval (g⁻¹ • x) * cfun x ∂μ| < ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcovPoint.le
        (mul_nonneg a.bound_nonneg b.bound_nonneg)
      have hscale : (a.bound*b.bound) * (ε / (2*(a.bound*b.bound+1))) < ε/2 := by
        have hab : 0 ≤ a.bound*b.bound := mul_nonneg a.bound_nonneg b.bound_nonneg
        have hden' : 0 < a.bound*b.bound+1 := by linarith
        have hratio : a.bound*b.bound / (a.bound*b.bound+1) < 1 := by
          rw [div_lt_one hden']
          linarith
        calc
          _ = (ε / 2) * (a.bound*b.bound / (a.bound*b.bound+1)) := by
            field_simp
          _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hratio (by linarith)
          _ = ε / 2 := by ring
      exact lt_of_le_of_lt hcondPoint (by nlinarith [hscale])
    exact (abs_add_le _ _).trans_lt (by linarith)
  simpa [A, B, JointLimitJointProductMixingOn] using htotBound

/- Statement — `jointLimit_jointAction_mixingTransferOn`
(the proof of Lemma 6.7 [`lem:joint-limit`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; joint-action variant of
`lem:joint-limit`).

Verbatim Lean statement:

```lean
theorem jointLimit_jointAction_mixingTransferOn {G X Y O : Type*} [Group G] [Countable G]
    [Infinite G] [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (hact : JointLimitMeasurableJointAction G X Y)
    (observe : O → JointLimitBoundedObservable Y)
    (hmean : JointLimitJointConditionalMeansMixingOn (G := G) observe Q)
    (hcov : ∀ (f h : O),
      Tendsto (fun g : G => jointLimitJointConditionalCovariance Q
        (observe f) (observe h) g) cofinite (𝓝 0)) :
    JointLimitJointProductMixingOn (G := G) observe Q
```

- `hact` supplies measurable translations on the whole joint state and their base action.
- `hcov` is decay of the expected absolute conditional covariance for the selected spin
  observables.
- `hmean` is mixing of the corresponding conditional means on the base coordinate.
- The conclusion is product-observable mixing under the full joint action. -/

/-- The joint-action version of `lem:joint-limit`'s mixing conclusion for all bounded
measurable observables. The translated spin observable is evaluated on the full joint action. -/
theorem jointLimit_jointAction_mixingTransfer {G X Y : Type*} [Group G] [Countable G]
    [Infinite G] [MulAction G X] [MulAction G (X × Y)]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (hact : JointLimitMeasurableJointAction G X Y)
    (hmean : JointLimitJointConditionalMeansMixing (G := G) Q)
    (hcov : ∀ (f h : JointLimitBoundedObservable Y),
      Tendsto (fun g : G => jointLimitJointConditionalCovariance Q f h g)
        cofinite (𝓝 0)) :
    JointLimitJointProductMixing (G := G) Q := by
  change JointLimitJointConditionalMeansMixingOn (G := G)
    (X := X) (Y := Y) (O := JointLimitBoundedObservable Y) (fun f => f) Q at hmean
  exact jointLimit_jointAction_mixingTransferOn Q hact (fun f => f) hmean hcov

end TiltedIsing.Impl
end

