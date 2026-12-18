-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelCommonRootAction
public import TiltedIsing.Impl.Probability.JointLimitMixingJoint

import Mathlib.Tactic

/-!
# The finite-height annealed law on common-root history and spins

This carrier retains the full physically rooted interface history and applies the same
root correction to the reconstructed spins (Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open Topology
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Sos

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Transfer

/-- Regard a bounded finite-window spin observable as a measurable bounded observable on the
whole spin configuration space. -/
def contourKernelCylinderObservable
    (f : TiltedIsing.Impl.JointLimitCylinder Cube Bool) :
    TiltedIsing.Impl.JointLimitBoundedObservable (Cube → Bool) :=
  ⟨f.eval, f.bound, f.bound_nonneg, f.measurable_eval, f.eval_bound⟩

/-- Common-root histories are countable source states; this law uses their atomic measurable
presentation. -/
instance (priority := 2000) contourKernelCommonRootHistory_measurableSpace
    {n Θ₁ Θ₂ : ℕ+} :
    MeasurableSpace (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) := ⊤

instance contourKernelCommonRootGroup_countable : Countable ContourKernelCommonRootGroup :=
  Countable.of_equiv (ℤ × ℤ) Multiplicative.ofAdd

instance contourKernelCube_countable : Countable Cube := by
  dsimp [Cube]
  infer_instance

private theorem contourKernel_periodicSurface_countable (n Θ₁ Θ₂ : ℕ+) :
    Countable (PeriodicTorusSurface n Θ₁ Θ₂) := by
  have hh : (⋃ M : ℕ, TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M).Countable :=
    Set.countable_iUnion fun M => (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).countable
  have he : (⋃ M : ℕ, TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) =
      {σ | ∃ M : ℕ, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M} := by
    ext σ
    simp
  rw [he] at hh
  exact hh.to_subtype

instance contourKernelUnboundedInterface_countable {n Θ₁ Θ₂ : ℕ+} :
    Countable (UnboundedBubbleFreeInterface n Θ₁ Θ₂) := by
  letI : Countable (PeriodicTorusSurface n Θ₁ Θ₂) :=
    contourKernel_periodicSurface_countable n Θ₁ Θ₂
  apply Function.Injective.countable (f := fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    I.periodicSurface)
  intro I J h
  exact Subtype.ext
    (congrArg (fun S : PeriodicTorusSurface n Θ₁ Θ₂ => S.1) h)

instance contourKernelPhysicalInterfaceRoot_countable {n Θ₁ Θ₂ : ℕ+} :
    Countable (PhysicalInterfaceRoot n Θ₁ Θ₂) := by
  infer_instance

/-- The full annealed history/spin law at a finite height cutoff. The interface is converted to
its physical common-root history, and the exact same vertical correction is applied to the
parity-reconstructed spin configuration. -/
@[expose] def finiteHeightAnnealedContourKernelCommonRootJointPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    PMF (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂) :=
  (finiteHeightAnnealedContourFamilyPMF β n Θ₁ Θ₂ M).map fun p =>
    let I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ :=
      physicalInterfaceBandInclusion p.1
    let R := physicalInterfaceRootOf I
    let P := physicalInterface_commonRootHistoryEquiv R
    (P, physicalInterfaceCubeTranslate (0, 0, -physicalInterfaceRootHeight I)
      (contourFamilyToggle n Θ₁ Θ₂ M p.1.1 p.2))

/-- The finite-height annealed law on the source common-root joint carrier. -/
@[expose] def finiteHeightAnnealedContourKernelCommonRootJointMeasure
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Measure (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂) :=
  (finiteHeightAnnealedContourKernelCommonRootJointPMF β n Θ₁ Θ₂ M).toMeasure

instance finiteHeightAnnealedContourKernelCommonRootJointMeasure_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    IsProbabilityMeasure
      (finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ M) := by
  unfold finiteHeightAnnealedContourKernelCommonRootJointMeasure
  infer_instance

/-- Countability of the source's rooted history, transported from the physical-root carrier. -/
instance contourKernelCommonRootHistory_countable {n Θ₁ Θ₂ : ℕ+} :
    Countable (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :=
  Countable.of_equiv (PhysicalInterfaceRoot n Θ₁ Θ₂)
    (physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))

/-- The rooted-history coordinate inherits the horizontal action from the joint action. -/
instance contourKernelCommonRootHistory_action {n Θ₁ Θ₂ : ℕ+} :
    MulAction (ContourKernelCommonRootGroup)
      (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) where
  smul := contourKernelCommonRootHistoryTranslate
  one_smul := by
    intro P
    let σ : Cube → Bool := fun _ => false
    letI : MulAction ContourKernelCommonRootGroup
        (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂) :=
      contourKernelCommonRootJointAction
    have h : (1 : ContourKernelCommonRootGroup) • (P, σ) = (P, σ) :=
      one_smul ContourKernelCommonRootGroup (P, σ)
    exact congrArg Prod.fst h
  mul_smul := by
    intro g h P
    let σ : Cube → Bool := fun _ => false
    letI : MulAction ContourKernelCommonRootGroup
        (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂) :=
      contourKernelCommonRootJointAction
    have hmul : (g * h) • (P, σ) = g • (h • (P, σ)) := mul_smul g h (P, σ)
    exact congrArg Prod.fst hmul

/-- Conditional-data view of the concrete finite-height common-root law. The sequence index is
held constant at the selected cutoff so the same fixed-reference estimate applies at every
exhaustion index. -/
def finiteHeightAnnealedContourKernelCommonRootConditionalData
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (M : ℕ) :
    ContourKernelCommonRootConditionalData (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) := by
  let Q := finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ M
  letI : IsProbabilityMeasure Q :=
    finiteHeightAnnealedContourKernelCommonRootJointMeasure_probability β n Θ₁ Θ₂ M
  refine ⟨fun _ => Q.map Prod.fst, ?_, ?_, ?_⟩
  · intro m
    infer_instance
  · intro m P
    exact jointLimitJointConditionalKernel Q P
  · intro m P
    letI : IsMarkovKernel (jointLimitJointConditionalKernel Q) :=
      jointLimitJointConditionalKernel_markov Q
    infer_instance

/-- The fixed-reference estimate yields the expected conditional-covariance decay for the
concrete annealed cutoff law. The estimate is uniform in the rooted history and in the cutoff;
common-root translations reindex the second spin window with that history's correction. -/
def FiniteHeightAnnealedCommonRootFixedReferenceEstimate
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (M : ℕ) : Prop :=
  ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
    ∃ R : ℕ, ∀ (m : ℕ) (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)
      (u : Cube → Cube),
      letI := (finiteHeightAnnealedContourKernelCommonRootConditionalData
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β M).conditionalProbability m P
      (∀ a ∈ f.window, ∀ b ∈ (h.reindex u).window,
        R < contourKernelCubeDistance a b) →
      |jointLimitCovariance
        ((finiteHeightAnnealedContourKernelCommonRootConditionalData
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β M).conditionalLaw m P)
        f.eval (h.reindex u).eval| ≤ ε

theorem finiteHeightAnnealedContourKernelCommonRootJointMeasure_conditionalCovariance_tendsto
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (M : ℕ)
    (hfixed : FiniteHeightAnnealedCommonRootFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β M) :
    ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool),
      Tendsto (fun g : ContourKernelCommonRootGroup =>
        TiltedIsing.Impl.jointLimitJointConditionalCovariance
          (finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ M)
          (contourKernelCylinderObservable f)
          (contourKernelCylinderObservable h) g)
        Filter.cofinite (𝓝 0) := by
  let Q := finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ M
  let D := finiteHeightAnnealedContourKernelCommonRootConditionalData
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β M
  have hdecay := contourKernelCommonRootConditionalCovarianceDecay_of_fixedReferenceBound
    D hfixed
  intro f h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfield := hdecay f h (ε / 2) (by linarith)
  filter_upwards [hfield] with g hg
  obtain ⟨m, hm⟩ := hg.exists
  let μ := Q.map Prod.fst
  letI : IsProbabilityMeasure Q :=
    finiteHeightAnnealedContourKernelCommonRootJointMeasure_probability β n Θ₁ Θ₂ M
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  letI : IsProbabilityMeasure (D.referenceLaw m) := D.referenceProbability m
  have hae : ∀ᵐ P ∂μ,
      |jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
        (fun σ => h.eval
          ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))| ≤ ε / 2 := by
    simpa [D, finiteHeightAnnealedContourKernelCommonRootConditionalData, μ, Q] using hm
  let cfun : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ := fun P =>
    |jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
      (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))|
  have hcfun : Measurable cfun := measurable_of_countable cfun
  have hcfun_bound (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
      |cfun P| ≤ 2 * f.bound * h.bound := by
    rw [abs_of_nonneg (abs_nonneg _)]
    exact TiltedIsing.Impl.jointLimitJoint_covariance_abs_bound
      (jointLimitJointConditionalKernel Q P) f.eval
      (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))
      f.bound h.bound f.bound_nonneg h.bound_nonneg f.eval_bound
      (fun σ => h.eval_bound _)
  have hcfun_integrable : Integrable cfun μ :=
    jointLimit_bounded_integrable μ cfun hcfun (2 * f.bound * h.bound) hcfun_bound
  have hconst_integrable : Integrable (fun _ : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ =>
      ε / 2) μ := integrable_const _
  have hae' : cfun ≤ᵐ[μ] fun _ : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ => ε / 2 := by
    filter_upwards [hae] with P hP
    exact hP
  have hIntegral : ∫ P, cfun P ∂μ ≤ ε / 2 := by
    calc
      _ ≤ ∫ _ : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂, ε / 2 ∂μ :=
        integral_mono_ae hcfun_integrable hconst_integrable hae'
      _ = ε / 2 := by simp [Measure.real]
  have hnonneg : 0 ≤ ∫ P, cfun P ∂μ := integral_nonneg (fun _ => abs_nonneg _)
  change dist (∫ P, cfun P ∂μ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- The physically rooted history and spin actions form a measurable joint action. The rooted
history carrier is countable, so its values can be partitioned into countably many fixed spin
reindexings when checking measurability on each spin coordinate. -/
def contourKernelCommonRootMeasurableAction {n Θ₁ Θ₂ : ℕ+} :
    TiltedIsing.Impl.JointLimitMeasurableJointAction
      ContourKernelCommonRootGroup
      (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (Cube → Bool) where
  joint_measurable := by
    intro g
    apply Measurable.prodMk
    · exact (measurable_of_countable
        (contourKernelCommonRootHistoryTranslate g)).comp measurable_fst
    · refine measurable_pi_iff.mpr ?_
      intro c
      apply measurable_to_bool
      let idx : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → Cube :=
        fun P => contourKernelCommonRootReindex g P c
      have hdecomp :
          {p : ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂ |
            p.2 (idx p.1) = true} =
          ⋃ P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
            {p : ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂ |
              p.1 = P ∧ p.2 (idx P) = true} := by
        ext ⟨P, σ⟩
        simp [idx]
      change MeasurableSet
        {p : ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂ |
          p.2 (idx p.1) = true}
      rw [hdecomp]
      apply MeasurableSet.iUnion
      intro P
      have hEval : Measurable
          (fun p : ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂ =>
            p.2 (idx P)) := by
        exact (measurable_pi_apply (X := fun _ : Cube => Bool) (idx P)).comp
          measurable_snd
      change MeasurableSet
        ((Prod.fst : ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂ →
          PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) ⁻¹' {P} ∩
          (fun p : ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂ =>
            p.2 (idx P)) ⁻¹' {true})
      exact (measurable_fst (measurableSet_singleton P)).inter
        (hEval (measurableSet_singleton true))
  base_measurable := by
    intro g
    exact measurable_of_countable _
  fst_smul := by
    intro g p
    rfl

/-- Uniform fixed-reference mixing of the infinite-height conditional spin law at a common-root
history. The second observable may be reindexed by any state-dependent common-root correction. -/
def InfiniteHeightCommonRootFixedReferenceEstimate {n Θ₁ Θ₂ : ℕ+}
    (Q : Measure (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂))
    [IsProbabilityMeasure Q] : Prop :=
  ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
    ∃ R : ℕ, ∀ (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (u : Cube → Cube),
      (∀ a ∈ f.window, ∀ b ∈ (h.reindex u).window,
        R < contourKernelCubeDistance a b) →
      |jointLimitCovariance (jointLimitJointConditionalKernel Q P)
        f.eval (h.reindex u).eval| ≤ ε

/-- A uniform infinite-height fixed-reference covariance estimate implies decay of the
conditional-covariance field for the common-root joint law. The transverse horizontal action
escapes every finite set while the shared vertical correction is arbitrary. -/
theorem contourKernelCommonRootJointConditionalCovariance_tendsto_of_fixedReferenceBound
    {n Θ₁ Θ₂ : ℕ+}
    (Q : Measure (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂))
    [IsProbabilityMeasure Q]
    (hfixed : InfiniteHeightCommonRootFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) Q) :
    ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool),
      Tendsto (fun g : ContourKernelCommonRootGroup =>
        TiltedIsing.Impl.jointLimitJointConditionalCovariance Q
          (contourKernelCylinderObservable f)
          (contourKernelCylinderObservable h) g)
        Filter.cofinite (𝓝 0) := by
  classical
  intro f h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := hfixed f h (ε / 2) (by linarith)
  obtain ⟨N, hseparate⟩ :=
    contourKernelCommonRootTranslation_eventually_separated f.window h.window R
  have hlarge : ∀ᶠ g : ContourKernelCommonRootGroup in Filter.cofinite,
      N ≤ max g.toAdd.1.natAbs g.toAdd.2.natAbs := by
    let ball : Set ContourKernelCommonRootGroup :=
      {g | max g.toAdd.1.natAbs g.toAdd.2.natAbs < N}
    have hball : ball.Finite := by
      let I : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
      have hI : I.Finite := Set.finite_Icc _ _
      letI : Finite {x : ℤ // x ∈ I} := hI.to_subtype
      let enc : {g : ContourKernelCommonRootGroup // g ∈ ball} →
          {x : ℤ // x ∈ I} × {x : ℤ // x ∈ I} := fun g => by
        have h₁ : |g.1.toAdd.1| < (N : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) g.2)
        have h₂ : |g.1.toAdd.2| < (N : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) g.2)
        refine (⟨g.1.toAdd.1, ?_⟩, ⟨g.1.toAdd.2, ?_⟩)
        · exact ⟨le_of_lt (abs_lt.mp h₁).1, le_of_lt (abs_lt.mp h₁).2⟩
        · exact ⟨le_of_lt (abs_lt.mp h₂).1, le_of_lt (abs_lt.mp h₂).2⟩
      have henc : Function.Injective enc := by
        intro x y h
        apply Subtype.ext
        apply Multiplicative.ofAdd.injective
        exact Prod.ext (congrArg (fun z => z.1.val) h)
          (congrArg (fun z => z.2.val) h)
      exact Set.finite_coe_iff.mpr (Finite.of_injective enc henc)
    filter_upwards [hball.compl_mem_cofinite] with g hg
    have hnot : ¬ max g.toAdd.1.natAbs g.toAdd.2.natAbs < N := by
      simpa [ball] using hg
    exact le_of_not_gt hnot
  filter_upwards [hlarge] with g hg
  have hbound : ∀ P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
      |jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
        (fun σ => h.eval
          ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))| ≤ ε / 2 := by
    intro P
    letI : IsMarkovKernel (jointLimitJointConditionalKernel Q) :=
      jointLimitJointConditionalKernel_markov Q
    letI : IsProbabilityMeasure (jointLimitJointConditionalKernel Q P) := by infer_instance
    let u := contourKernelCommonRootReindex g⁻¹ P
    letI : DecidableEq Cube := Classical.decEq Cube
    have hsep : ∀ a ∈ f.window, ∀ b ∈ (h.reindex u).window,
        R < contourKernelCubeDistance a b := by
      intro a ha b hb
      rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, hbEq⟩
      subst b
      have hdist := hseparate g.toAdd hg
        (-contourKernelCommonRootCorrection g⁻¹ P) a ha b₀ hb₀
      simpa [u, contourKernelCommonRootReindex_inv_apply] using hdist
    letI : IsProbabilityMeasure (jointLimitJointConditionalKernel Q P) := by
      letI : IsMarkovKernel (jointLimitJointConditionalKernel Q) :=
        jointLimitJointConditionalKernel_markov Q
      infer_instance
    have hc := hR P u hsep
    have hfun : (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2)) =
        (h.reindex u).eval := by
      funext σ
      simp [u, contourKernelCommonRootJointTranslate_snd_eq_reindex,
        TiltedIsing.Impl.JointLimitCylinder.reindex_eval]
    rw [hfun]
    exact hc
  let μ := Q.map Prod.fst
  let cfun : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ := fun P =>
      jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
        (fun σ => h.eval
          ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))
  have hcfun : Measurable (fun P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ =>
      |cfun P|) :=
    measurable_of_countable _
  have hcfun_bound (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
      abs (abs (cfun P)) ≤ 2 * f.bound * h.bound := by
    letI : IsMarkovKernel (jointLimitJointConditionalKernel Q) :=
      jointLimitJointConditionalKernel_markov Q
    letI : IsProbabilityMeasure (jointLimitJointConditionalKernel Q P) := by infer_instance
    simpa [cfun, abs_abs] using TiltedIsing.Impl.jointLimitJoint_covariance_abs_bound
      (jointLimitJointConditionalKernel Q P) f.eval
      (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))
      f.bound h.bound f.bound_nonneg h.bound_nonneg f.eval_bound
      (fun σ => h.eval_bound _)
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hcfun_integrable : Integrable (fun P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ =>
      |jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
        (fun σ => h.eval
          ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))|) μ :=
    jointLimit_bounded_integrable μ _ hcfun (2 * f.bound * h.bound) hcfun_bound
  have hconst_integrable : Integrable
      (fun _ : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ => ε / 2) μ :=
    integrable_const _
  have hae : (fun P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ =>
      |jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
        (fun σ => h.eval
          ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))|) ≤ᵐ[μ]
      fun _ => ε / 2 := by
    filter_upwards [ae_of_all _ hbound] with P hP
    exact hP
  have hIntegral : ∫ P, |jointLimitCovariance
      (jointLimitJointConditionalKernel Q P) f.eval
      (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))| ∂μ ≤ ε / 2 := by
    calc
      _ ≤ ∫ _ : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂, ε / 2 ∂μ :=
        integral_mono_ae hcfun_integrable hconst_integrable hae
      _ = ε / 2 := by simp [Measure.real]
  change dist (TiltedIsing.Impl.jointLimitJointConditionalCovariance Q
      (contourKernelCylinderObservable f) (contourKernelCylinderObservable h) g) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have hnonneg : 0 ≤ TiltedIsing.Impl.jointLimitJointConditionalCovariance Q
      (contourKernelCylinderObservable f) (contourKernelCylinderObservable h) g := by
    unfold TiltedIsing.Impl.jointLimitJointConditionalCovariance
    exact integral_nonneg (fun _ => abs_nonneg _)
  rw [abs_of_nonneg hnonneg]
  have hvalue : TiltedIsing.Impl.jointLimitJointConditionalCovariance Q
      (contourKernelCylinderObservable f) (contourKernelCylinderObservable h) g =
      ∫ P, |jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
        (fun σ => h.eval
          ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))| ∂μ := rfl
  rw [hvalue]
  linarith

/-- Infinite-height for the common-root joint law. The fixed-reference estimate supplies
the conditional-covariance term, and translation covariance supplies the conditional-mean
covariance through rooted-history mixing. -/
theorem isingContourKernel_infiniteHeightCommonRootJointMixing
    {n Θ₁ Θ₂ : ℕ+}
    (Q : Measure (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂))
    [IsProbabilityMeasure Q]
    (hbase : TiltedIsing.Impl.JointLimitJointBaseMixing
      (G := ContourKernelCommonRootGroup) (Q.map Prod.fst))
    (hmeanCovariant : TiltedIsing.Impl.JointLimitJointConditionalMeanCovariant
      (G := ContourKernelCommonRootGroup) Q)
    (hfixed : InfiniteHeightCommonRootFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) Q) :
    TiltedIsing.Impl.JointLimitJointProductMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      contourKernelCylinderObservable Q := by
  have hmean := TiltedIsing.Impl.jointLimit_jointAction_conditionalMeansMixing_of_baseMixing
    Q contourKernelCylinderObservable hbase hmeanCovariant
  have hcov := contourKernelCommonRootJointConditionalCovariance_tendsto_of_fixedReferenceBound
    Q hfixed
  exact TiltedIsing.Impl.jointLimit_jointAction_mixingTransferOn Q
    contourKernelCommonRootMeasurableAction contourKernelCylinderObservable hmean hcov

/-- The joint-limit mixing consumer on the concrete Ising common-root carrier. The hypothesis
on conditional means is precisely mixing of the history observables after averaging the spin
kernel; `hcov` is the finite/reference estimate transferred to the joint law. -/
theorem isingContourKernel_commonRootJointMixing_of_conditionalFields
    {n Θ₁ Θ₂ : ℕ+}
    (Q : Measure (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂))
    [IsProbabilityMeasure Q]
    (hmean : TiltedIsing.Impl.JointLimitJointConditionalMeansMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitBoundedObservable (Cube → Bool))
      (fun f => f) Q)
    (hcov : ∀ (f h : TiltedIsing.Impl.JointLimitBoundedObservable (Cube → Bool)),
      Tendsto (fun g : ContourKernelCommonRootGroup =>
        TiltedIsing.Impl.jointLimitJointConditionalCovariance Q f h g)
        Filter.cofinite (𝓝 0)) :
    TiltedIsing.Impl.JointLimitJointProductMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitBoundedObservable (Cube → Bool))
      (fun f => f) Q := by
  exact TiltedIsing.Impl.jointLimit_jointAction_mixingTransfer Q
    contourKernelCommonRootMeasurableAction hmean hcov

/-- The joint-limit mixing consumer restricted to the source's finite-window spin observables.
The base history observables remain arbitrary bounded measurable functions. -/
theorem isingContourKernel_commonRootJointCylinderMixing_of_conditionalFields
    {n Θ₁ Θ₂ : ℕ+}
    (Q : Measure (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂))
    [IsProbabilityMeasure Q]
    (hmean : TiltedIsing.Impl.JointLimitJointConditionalMeansMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      contourKernelCylinderObservable Q)
    (hcov : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool),
      Tendsto (fun g : ContourKernelCommonRootGroup =>
        TiltedIsing.Impl.jointLimitJointConditionalCovariance Q
          (contourKernelCylinderObservable f) (contourKernelCylinderObservable h) g)
        Filter.cofinite (𝓝 0)) :
    TiltedIsing.Impl.JointLimitJointProductMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      contourKernelCylinderObservable Q := by
  exact TiltedIsing.Impl.jointLimit_jointAction_mixingTransferOn Q
    contourKernelCommonRootMeasurableAction contourKernelCylinderObservable hmean hcov

/- Statement — `finiteHeightAnnealedContourKernelCommonRootJointPMF`
(Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
def finiteHeightAnnealedContourKernelCommonRootJointPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    PMF (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂)
```

- Fixed inverse temperature, cylinder slopes, and height cutoff: binders `β n Θ₁ Θ₂ M`.
- Annealed sample: `finiteHeightAnnealedContourFamilyPMF` samples the actual erased interface
  and compatible contour family.
- Full interface history: the first coordinate is the common-root equivalence applied to
  `physicalInterfaceRootOf (physicalInterfaceBandInclusion I)`.
- Common rerooting: the spin coordinate uses the same integer `-physicalInterfaceRootHeight I`
  as the history's vertical normalization.
- Spin reconstruction: `contourFamilyToggle` adds the sampled contour fillings modulo two.

The old pair law has reference coordinate only and therefore cannot carry the state-dependent
common-root action. This law is the restated joint carrier used for that action. -/

/-- Ising application of the joint-action consumer, using the concrete finite-height law as its
carrier. The limiting law may be supplied by the local-limit construction. -/
theorem finiteHeightAnnealedContourKernelCommonRootJointMeasure_mixing
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (M : ℕ)
    (hmean : TiltedIsing.Impl.JointLimitJointConditionalMeansMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      contourKernelCylinderObservable
      (finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ M))
    (hfixed : FiniteHeightAnnealedCommonRootFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β M) :
    TiltedIsing.Impl.JointLimitJointProductMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      contourKernelCylinderObservable
      (finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ M) := by
  have hcov := finiteHeightAnnealedContourKernelCommonRootJointMeasure_conditionalCovariance_tendsto
    β M hfixed
  exact isingContourKernel_commonRootJointCylinderMixing_of_conditionalFields
    _ hmean hcov

end TiltedIsing.Impl.Ising
end
