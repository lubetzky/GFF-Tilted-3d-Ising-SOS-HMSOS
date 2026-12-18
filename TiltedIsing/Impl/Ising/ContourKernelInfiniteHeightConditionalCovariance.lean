-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelInfiniteHeightCommonRootJoint

import Mathlib.Tactic

/-! # Conditional covariance for the concrete infinite-height law

The product law is disintegrated by the full-lattice contour kernel. The fixed-reference
estimate, together with common-root horizontal separation, gives the 
conditional-covariance field (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.Ising

/-- The physical cube translation convention. -/
def contourKernelR101Translate (k x : Cube) : Cube := k + x

/-- The translated reference convention. -/
def contourKernelR101TranslateReference (k : Cube) (reference : Cube → Bool) : Cube → Bool :=
  fun x => reference (x - k)

/-- The finite-window coordinate equivalence used in the full-lattice covariance statement.
It maps a spin assignment on `A` to the translated assignment on `A + k`. -/
noncomputable def contourKernelR101WindowEquiv (k : Cube) (A : Finset Cube) :
    (A → Bool) ≃ (A.image (contourKernelR101Translate k) → Bool) where
  toFun σ := fun y => σ ⟨y.1 - k, by
    rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
    rw [← hxy]
    simpa [contourKernelR101Translate, Prod.add_def, Prod.sub_def] using hx⟩
  invFun τ := fun x => τ ⟨contourKernelR101Translate k x.1,
    Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
  left_inv := by
    intro σ
    funext x
    apply congrArg σ
    apply Subtype.ext
    simp [contourKernelR101Translate, Prod.add_def, Prod.sub_def]
  right_inv := by
    intro τ
    funext y
    apply congrArg τ
    apply Subtype.ext
    simp [contourKernelR101Translate, Prod.add_def, Prod.sub_def]

/-- The full-lattice finite-window covariance statement, carried as a named locality clause. -/
def ContourKernelFullLatticeTranslationCovarianceStatement : Prop :=
  ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
    ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∀ (reference : Cube → Bool)
      (A : Finset Cube) (k : Cube),
      (fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ) reference A).map
          (contourKernelR101WindowEquiv k A) =
        fullLatticeContourKernelWindowMeasure β (le_trans hβ₀ hβ)
          (contourKernelR101TranslateReference k reference)
          (A.image (contourKernelR101Translate k))

/-- Common-rooting the horizontally translated interface is exactly one physical cube
translation of its reference field. -/
theorem contourKernelCommonRootReferenceConfiguration_translate
    {n Θ₁ Θ₂ : ℕ+} (g : ContourKernelCommonRootGroup)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    contourKernelCommonRootReferenceConfiguration
        (contourKernelCommonRootHistoryTranslate g P) =
      contourKernelR101TranslateReference
        (contourKernelCommonRootVector g +
          (0, 0, contourKernelCommonRootCorrection g P))
        (contourKernelCommonRootReferenceConfiguration P) := by
  let e : PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
    physicalInterface_commonRootHistoryEquiv
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  let I := e.symm P
  have hheight : physicalInterfaceRootHeight
      (physicalInterfaceCubeTranslateAction (contourKernelCommonRootVector g) I.1) =
      -contourKernelCommonRootCorrection g P := by
    simp [contourKernelCommonRootCorrection, e, I]
  simp only [contourKernelCommonRootReferenceConfiguration,
    contourKernelCommonRootHistoryTranslate, contourKernelR101TranslateReference,
    Equiv.symm_apply_apply]
  funext x
  change (physicalInterfaceRootOf
      (physicalInterfaceCubeTranslateAction (contourKernelCommonRootVector g) I.1)).1.1 x =
    I.1.1 (x - (contourKernelCommonRootVector g +
      (0, 0, contourKernelCommonRootCorrection g P)))
  simp only [physicalInterfaceRootOf, physicalInterfaceVerticalAction_val,
    physicalInterfaceCubeTranslateAction_val, contourKernelR101TranslateReference,
    physicalInterfaceCubeTranslate]
  rw [hheight]
  simp [interfaceVerticalTranslate, physicalInterfaceCubeTranslate,
    contourKernelCommonRootVector,
    contourKernelCommonRootCorrection, Prod.add_def, Prod.sub_def]

private theorem fullLatticeWindow_integral_eval
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β)
    (reference : Cube → Bool) (f : TiltedIsing.Impl.JointLimitCylinder Cube Bool) :
    ∫ σ, f.eval σ ∂fullLatticeContourKernelLaw β hβ reference =
      ∫ s, f.value s ∂fullLatticeContourKernelWindowMeasure β hβ reference f.window := by
  let ν := fullLatticeContourKernelLaw β hβ reference
  have hmap : ν.map f.window.restrict =
      fullLatticeContourKernelWindowMeasure β hβ reference f.window := rfl
  calc
    ∫ σ, f.eval σ ∂ν = ∫ σ, f.value (f.window.restrict σ) ∂ν := rfl
    _ = ∫ s, f.value s ∂ν.map f.window.restrict := by
      symm
      exact MeasureTheory.integral_map (Finset.measurable_restrict f.window).aemeasurable
        (measurable_of_countable f.value).aestronglyMeasurable
    _ = ∫ s, f.value s ∂fullLatticeContourKernelWindowMeasure β hβ reference f.window := by
      rw [hmap]

/-- The finite-window translation identity identifies the conditional means of every spin
cylinder. The only analytic input is covariance of the finite-window measures; the rest is
integration on the window and the common-root action's reference/reindex identities. -/
theorem contourKernelInfiniteHeightCommonRootJointMeasure_conditionalMeanCovariantOn_of_windowCovariance
    {n Θ₁ Θ₂ : ℕ+}
    (μ : Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂))
    [IsProbabilityMeasure μ] (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β)
    (hbaseStationary : ∀ g : ContourKernelCommonRootGroup,
      μ.map (fun P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ => g • P) = μ)
    (hwindowCovariant : ∀ (reference : Cube → Bool) (A : Finset Cube) (k : Cube),
      (fullLatticeContourKernelWindowMeasure β hβ reference A).map
          (contourKernelR101WindowEquiv k A) =
        fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelR101TranslateReference k reference)
          (A.image (contourKernelR101Translate k))) :
    ∀ (f : TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      (g : ContourKernelCommonRootGroup),
      (fun P => TiltedIsing.Impl.jointLimitJointConditionalMean
        (contourKernelInfiniteHeightCommonRootJointMeasure μ β hβ)
        (contourKernelCylinderObservable f) g P) =ᵐ[
          (contourKernelInfiniteHeightCommonRootJointMeasure μ β hβ).map Prod.fst]
        (fun P => TiltedIsing.Impl.jointLimitJointKernelMean
          (G := ContourKernelCommonRootGroup)
          (X := PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (Y := Cube → Bool)
          (contourKernelInfiniteHeightCommonRootJointMeasure μ β hβ)
          (contourKernelCylinderObservable f) (g⁻¹ • P)) := by
  classical
  let Q := contourKernelInfiniteHeightCommonRootJointMeasure μ β hβ
  let K := contourKernelInfiniteHeightCommonRootKernel
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ
  let μref := Q.map Prod.fst
  letI : IsProbabilityMeasure Q :=
    contourKernelInfiniteHeightCommonRootJointMeasure_probability μ β hβ
  have hfst : μref = μ := by
    change (μ ⊗ₘ K).map Prod.fst = μ
    exact Measure.fst_compProd μ K
  have hcond := contourKernelInfiniteHeightCommonRootJointMeasure_conditionalKernel_ae
    μ β hβ
  have hcondRef :
      (fun P => TiltedIsing.Impl.jointLimitJointConditionalKernel Q P) =ᵐ[μ]
        (fun P => K P) := by
    simpa [Q, K, hfst] using hcond
  intro f g
  change (fun P => TiltedIsing.Impl.jointLimitJointConditionalMean Q
      (contourKernelCylinderObservable f) g P) =ᵐ[μref]
    (fun P => TiltedIsing.Impl.jointLimitJointKernelMean
      (G := ContourKernelCommonRootGroup)
      (X := PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (Y := Cube → Bool)
      Q (contourKernelCylinderObservable f) (g⁻¹ • P))
  rw [hfst]
  have hcondInv :
      (fun P => TiltedIsing.Impl.jointLimitJointConditionalKernel Q (g⁻¹ • P)) =ᵐ[μ]
        (fun P => K (g⁻¹ • P)) := by
    have hset : MeasurableSet {P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ |
        TiltedIsing.Impl.jointLimitJointConditionalKernel Q P = K P} := by
      trivial
    have hAE : ∀ᵐ P ∂μ.map
        (fun P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ => g⁻¹ • P),
        TiltedIsing.Impl.jointLimitJointConditionalKernel Q P = K P := by
      rw [hbaseStationary (g⁻¹)]
      exact hcondRef
    exact (ae_map_iff (measurable_of_countable
      (fun P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ => g⁻¹ • P)).aemeasurable
      hset).mp hAE
  filter_upwards [hcondRef, hcondInv] with P hP hPinv
  let k : Cube := contourKernelCommonRootVector (g⁻¹) +
    (0, 0, contourKernelCommonRootCorrection (g⁻¹) P)
  let u : Cube → Cube := fun x => x - k
  have hu : u = contourKernelCommonRootReindex (g⁻¹) P := by
    funext x
    simp [u, k, contourKernelCommonRootReindex]
  have href : contourKernelCommonRootReferenceConfiguration (g⁻¹ • P) =
      contourKernelR101TranslateReference k
        (contourKernelCommonRootReferenceConfiguration P) := by
    change contourKernelCommonRootReferenceConfiguration
        (contourKernelCommonRootHistoryTranslate (g⁻¹) P) = _
    exact contourKernelCommonRootReferenceConfiguration_translate (g⁻¹) P
  have hwindowMean :
      ∫ σ, f.eval (σ ∘ u) ∂K P =
        ∫ σ, f.eval σ ∂K (g⁻¹ • P) := by
    letI : DecidableEq Cube := instDecidableEqProd
    let A₀ := (f.reindex u).window
    let e := contourKernelR101WindowEquiv k A₀
    let A₁ := A₀.image (contourKernelR101Translate k)
    have hA₁ : A₁ = f.window := by
      have hcomp : contourKernelR101Translate k ∘ u = id := by
        funext x
        simp [u, contourKernelR101Translate, Prod.add_def, Prod.sub_def]
      apply Finset.ext
      intro x
      simp only [A₁, Finset.mem_image]
      change (∃ a, a ∈ A₀ ∧ contourKernelR101Translate k a = x) ↔ x ∈ f.window
      constructor
      · rintro ⟨a, ha, hax⟩
        have ha' : ∃ z, z ∈ f.window ∧ u z = a := by
          letI : DecidableEq Cube := fun a b => Classical.propDecidable (a = b)
          exact Finset.mem_image.mp ha
        rcases ha' with ⟨z, hz, hza⟩
        have hxz : x = z := by
          calc
            x = contourKernelR101Translate k a := hax.symm
            _ = contourKernelR101Translate k (u z) := by rw [← hza]
            _ = z := congrFun hcomp z
        simpa [hxz] using hz
      · intro hx
        have hmem : u x ∈ A₀ := by
          letI : DecidableEq Cube := fun a b => Classical.propDecidable (a = b)
          exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        refine ⟨u x, hmem, ?_⟩
        exact congrFun hcomp x
    have hA₁mem (a : f.window) : a.1 ∈ A₁ := by
      rw [hA₁]
      exact a.2
    let ftranslated : TiltedIsing.Impl.JointLimitCylinder Cube Bool := {
      window := A₁
      value := fun s => f.value (fun a => s ⟨a.1, hA₁mem a⟩)
      bound := f.bound
      bound_nonneg := f.bound_nonneg
      bounded := fun s => f.bounded _ }
    have hmap := hwindowCovariant
      (contourKernelCommonRootReferenceConfiguration P) A₀ k
    have hmap' :
        (fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelCommonRootReferenceConfiguration P) A₀).map e =
          fullLatticeContourKernelWindowMeasure β hβ
            (contourKernelCommonRootReferenceConfiguration (g⁻¹ • P)) A₁ := by
      simpa [e, A₁, href] using hmap
    have he : Measurable e := measurable_of_countable _
    have hleft :
        ∫ σ, f.eval (σ ∘ u) ∂K P =
          ∫ s, (f.reindex u).value s ∂fullLatticeContourKernelWindowMeasure β hβ
            (contourKernelCommonRootReferenceConfiguration P) A₀ := by
      calc
        _ = ∫ σ, (f.reindex u).eval σ ∂K P := by
          exact integral_congr_ae (Filter.Eventually.of_forall fun σ => by
            simp [TiltedIsing.Impl.JointLimitCylinder.reindex_eval])
        _ = _ := fullLatticeWindow_integral_eval β hβ
          (contourKernelCommonRootReferenceConfiguration P) (f.reindex u)
    have htransport (s : A₀ → Bool) :
        ftranslated.value (e s) = (f.reindex u).value s := by
      apply congrArg f.value
      funext a
      simp [ftranslated, e, contourKernelR101WindowEquiv,
        TiltedIsing.Impl.JointLimitCylinder.reindex, u]
      rfl
    have hmapIntegral :
        ∫ s, ftranslated.value (e s) ∂fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelCommonRootReferenceConfiguration P) A₀ =
        ∫ s, ftranslated.value s ∂
          (fullLatticeContourKernelWindowMeasure β hβ
            (contourKernelCommonRootReferenceConfiguration P) A₀).map e := by
      exact (MeasureTheory.integral_map he.aemeasurable
        (measurable_of_countable ftranslated.value).aestronglyMeasurable).symm
    have hmiddle :
        ∫ s, (f.reindex u).value s ∂fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelCommonRootReferenceConfiguration P) A₀ =
        ∫ s, ftranslated.value s ∂fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelCommonRootReferenceConfiguration (g⁻¹ • P)) A₁ := by
      calc
        _ = ∫ s, ftranslated.value (e s) ∂fullLatticeContourKernelWindowMeasure β hβ
            (contourKernelCommonRootReferenceConfiguration P) A₀ := by
          apply integral_congr_ae
          filter_upwards with s
          exact htransport s
        _ = ∫ s, ftranslated.value s ∂
            (fullLatticeContourKernelWindowMeasure β hβ
              (contourKernelCommonRootReferenceConfiguration P) A₀).map e :=
          hmapIntegral
        _ = _ := by rw [hmap']
    have hEval (σ : Cube → Bool) : ftranslated.eval σ = f.eval σ := by
      change f.value (fun a => σ (⟨a.1, hA₁mem a⟩ : A₁).1) =
        f.value (fun a => σ a.1)
      apply congrArg f.value
      funext a
      rfl
    have hright :
        ∫ σ, f.eval σ ∂K (g⁻¹ • P) =
          ∫ s, ftranslated.value s ∂fullLatticeContourKernelWindowMeasure β hβ
            (contourKernelCommonRootReferenceConfiguration (g⁻¹ • P)) A₁ := by
      calc
        _ = ∫ σ, ftranslated.eval σ ∂K (g⁻¹ • P) := by
          apply integral_congr_ae
          filter_upwards with σ
          exact (hEval σ).symm
        _ = _ := fullLatticeWindow_integral_eval β hβ
          (contourKernelCommonRootReferenceConfiguration (g⁻¹ • P)) ftranslated
    calc
      _ = _ := hleft
      _ = _ := hmiddle
      _ = _ := hright.symm
    
  change (∫ σ, f.eval ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2)
      ∂TiltedIsing.Impl.jointLimitJointConditionalKernel Q P) =
    ∫ σ, f.eval σ ∂TiltedIsing.Impl.jointLimitJointConditionalKernel Q (g⁻¹ • P)
  rw [hP, hPinv]
  have haction : (fun σ => f.eval
      ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2)) =
      (fun σ => f.eval (σ ∘ u)) := by
    funext σ
    rw [contourKernelCommonRootJointTranslate_snd_eq_reindex, hu]
  rw [haction]
  exact hwindowMean

/-- The concrete full-lattice kernel's uniform fixed-reference estimate transfers through the
almost-everywhere regular conditional law of its product joint measure to the conditional
covariance field. The statement allows arbitrary rooted-history laws, including ones without
full support. -/
theorem contourKernelInfiniteHeightCommonRootJointMeasure_conditionalCovariance_tendsto
    {n Θ₁ Θ₂ : ℕ+}
    (μ : Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂))
    [IsProbabilityMeasure μ] (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β)
    (hfixed : InfiniteHeightCommonRootKernelFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ) :
    ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool),
      Tendsto (fun g : ContourKernelCommonRootGroup =>
        TiltedIsing.Impl.jointLimitJointConditionalCovariance
          (contourKernelInfiniteHeightCommonRootJointMeasure μ β hβ)
          (contourKernelCylinderObservable f) (contourKernelCylinderObservable h) g)
        Filter.cofinite (𝓝 0) := by
  classical
  let Q := contourKernelInfiniteHeightCommonRootJointMeasure μ β hβ
  letI : IsProbabilityMeasure Q :=
    contourKernelInfiniteHeightCommonRootJointMeasure_probability μ β hβ
  have hcond := contourKernelInfiniteHeightCommonRootJointMeasure_conditionalKernel_ae
    μ β hβ
  have hfst : Q.map Prod.fst = μ := by
    change (μ ⊗ₘ contourKernelInfiniteHeightCommonRootKernel β hβ).map Prod.fst = μ
    exact Measure.fst_compProd μ (contourKernelInfiniteHeightCommonRootKernel β hβ)
  have hcondRef :
      (fun P => jointLimitJointConditionalKernel Q P) =ᵐ[Q.map Prod.fst]
        (fun P => contourKernelInfiniteHeightCommonRootKernel β hβ P) := by
    simpa [hfst] using hcond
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
  let μref := Q.map Prod.fst
  let cfun : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ := fun P =>
    |jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
      (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))|
  have hbound : cfun ≤ᵐ[μref] fun _ => ε / 2 := by
    filter_upwards [hcondRef] with P hP
    let u := contourKernelCommonRootReindex g⁻¹ P
    letI : DecidableEq Cube := fun a b => Classical.propDecidable (a = b)
    have hsep : ∀ a ∈ f.window, ∀ b ∈ (h.reindex u).window,
        R < contourKernelCubeDistance a b := by
      intro a ha b hb
      rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, hbEq⟩
      subst b
      have hdist := hseparate g.toAdd hg
        (-contourKernelCommonRootCorrection g⁻¹ P) a ha b₀ hb₀
      simpa [u, contourKernelCommonRootReindex_inv_apply] using hdist
    have hc := hR P u hsep
    have hfun : (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2)) =
        (h.reindex u).eval := by
      funext σ
      simp [u, contourKernelCommonRootJointTranslate_snd_eq_reindex,
        TiltedIsing.Impl.JointLimitCylinder.reindex_eval]
    change |jointLimitCovariance (jointLimitJointConditionalKernel Q P) f.eval
      (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))| ≤ ε / 2
    rw [hP, hfun]
    exact hc
  have hmeas : Measurable cfun := measurable_of_countable _
  have hcfun_bound (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
      |cfun P| ≤ 2 * f.bound * h.bound := by
    rw [abs_of_nonneg (abs_nonneg _)]
    letI : IsMarkovKernel (jointLimitJointConditionalKernel Q) :=
      jointLimitJointConditionalKernel_markov Q
    letI : IsProbabilityMeasure (jointLimitJointConditionalKernel Q P) := by infer_instance
    exact TiltedIsing.Impl.jointLimitJoint_covariance_abs_bound
      (jointLimitJointConditionalKernel Q P) f.eval
      (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))
      f.bound h.bound f.bound_nonneg h.bound_nonneg f.eval_bound
      (fun σ => h.eval_bound _)
  have hcfun_integrable : Integrable cfun μref :=
    jointLimit_bounded_integrable μref cfun hmeas (2 * f.bound * h.bound)
      hcfun_bound
  have hconst_integrable : Integrable
      (fun _ : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ => ε / 2) μref :=
    integrable_const _
  have hIntegral : ∫ P, cfun P ∂μref ≤ ε / 2 := by
    calc
      _ ≤ ∫ _ : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂, ε / 2 ∂μref :=
        integral_mono_ae hcfun_integrable hconst_integrable hbound
      _ = ε / 2 := by simp [Measure.real]
  have hnonneg : 0 ≤ ∫ P, cfun P ∂μref := integral_nonneg (fun _ => abs_nonneg _)
  change dist (TiltedIsing.Impl.jointLimitJointConditionalCovariance Q
      (contourKernelCylinderObservable f) (contourKernelCylinderObservable h) g) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · have hvalue : TiltedIsing.Impl.jointLimitJointConditionalCovariance Q
        (contourKernelCylinderObservable f) (contourKernelCylinderObservable h) g =
        ∫ P, cfun P ∂μref := rfl
    rw [hvalue]
    linarith
  · unfold TiltedIsing.Impl.jointLimitJointConditionalCovariance
    exact integral_nonneg (fun _ => abs_nonneg _)

/-- The concrete infinite-height conditional-covariance decomposition at one temperature. -/
private theorem contourKernelInfiniteHeightCommonRootJointMeasure_mixing_at_beta
    {n Θ₁ Θ₂ : ℕ+}
    (μ : Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂))
    [IsProbabilityMeasure μ] (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β)
    (hfixed : InfiniteHeightCommonRootKernelFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ)
    (hbase : TiltedIsing.Impl.JointLimitJointBaseMixing
      (G := ContourKernelCommonRootGroup) μ)
    (hwindowCovariant : ∀ (reference : Cube → Bool) (A : Finset Cube) (k : Cube),
      (fullLatticeContourKernelWindowMeasure β hβ reference A).map
          (contourKernelR101WindowEquiv k A) =
        fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelR101TranslateReference k reference)
          (A.image (contourKernelR101Translate k))) :
    TiltedIsing.Impl.JointLimitJointProductMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      contourKernelCylinderObservable
      (contourKernelInfiniteHeightCommonRootJointMeasure μ β hβ) := by
  let Q := contourKernelInfiniteHeightCommonRootJointMeasure μ β hβ
  letI : IsProbabilityMeasure Q :=
    contourKernelInfiniteHeightCommonRootJointMeasure_probability μ β hβ
  have hfst : Q.map Prod.fst = μ := by
    change (μ ⊗ₘ contourKernelInfiniteHeightCommonRootKernel β hβ).map Prod.fst = μ
    exact Measure.fst_compProd μ _
  have hbaseQ : TiltedIsing.Impl.JointLimitJointBaseMixing
      (G := ContourKernelCommonRootGroup) (Q.map Prod.fst) := by
    rw [hfst]
    exact hbase
  have hmeanCovariant :=
    contourKernelInfiniteHeightCommonRootJointMeasure_conditionalMeanCovariantOn_of_windowCovariance
      μ β hβ hbase.1 hwindowCovariant
  have hmeanOn : ∀ (f : TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      (g : ContourKernelCommonRootGroup),
      (fun P => TiltedIsing.Impl.jointLimitJointConditionalMean Q
        (contourKernelCylinderObservable f) g P) =ᵐ[Q.map Prod.fst]
        (fun P => TiltedIsing.Impl.jointLimitJointKernelMean
          (G := ContourKernelCommonRootGroup)
          (X := PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (Y := Cube → Bool)
          Q (contourKernelCylinderObservable f) (g⁻¹ • P)) := by
    intro f g
    simpa [Q] using hmeanCovariant f g
  have hmeans := TiltedIsing.Impl.jointLimit_jointAction_conditionalMeansMixingOn_of_baseMixing
    Q contourKernelCylinderObservable hbaseQ hmeanOn
  have hcov := contourKernelInfiniteHeightCommonRootJointMeasure_conditionalCovariance_tendsto
    μ β hβ hfixed
  simpa [Q] using TiltedIsing.Impl.jointLimit_jointAction_mixingTransferOn Q
    contourKernelCommonRootMeasurableAction contourKernelCylinderObservable hmeans hcov

/-- The mixing conclusion of Proposition 6.25 [`prop:ising-contour-kernel`] on the concrete
common-root law. Its only source hypothesis is mixing of the rooted
history law; stationarity is part of the standard stationary mixing formulation. -/
def IsingContourKernelP67bStatement : Prop :=
  ∀ {n Θ₁ Θ₂ : ℕ+}
    (μ : Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂))
    [IsProbabilityMeasure μ],
    TiltedIsing.Impl.JointLimitJointBaseMixing
      (G := ContourKernelCommonRootGroup) μ →
    ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
        TiltedIsing.Impl.JointLimitJointProductMixingOn
          (G := ContourKernelCommonRootGroup)
          (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
          contourKernelCylinderObservable
          (contourKernelInfiniteHeightCommonRootJointMeasure μ β
            (le_trans hβ₀ hβ))

/- Statement — `prop:ising-contour-kernel#mixing`'s joint-limit clause
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
def IsingContourKernelP67bStatement: Prop :=
 ∀ {n Θ₁ Θ₂ : ℕ+}
 (μ : Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂))
 [IsProbabilityMeasure μ],
 JointLimitJointBaseMixing (G := ContourKernelCommonRootGroup) μ →
 ∃ β₀ : ℝ, ∃ hβ₀ : fullLatticeContourKernelThreshold ≤ β₀,
 ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
 JointLimitJointProductMixingOn (G := ContourKernelCommonRootGroup)
 (O := JointLimitCylinder Cube Bool) contourKernelCylinderObservable
 (contourKernelInfiniteHeightCommonRootJointMeasure μ β
 (le_trans hβ₀ hβ))
```

- The rooted-history mixing condition appears as the sole conditional premise after `μ` is fixed.
- The conclusion is mixing for the concrete compProd law of the rooted history and the
 infinite-height contour kernel. -/

/-- The window-measure covariance bridges to cylinder conditional means. Together with the
fixed-reference estimate and the rooted-history mixing hypothesis, it proves the mixing conclusion
for the concrete common-root law
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem contourKernelInfiniteHeightCommonRootJointMixing_of_windowCovariance
    (hwindowCovariance : ContourKernelFullLatticeTranslationCovarianceStatement) :
    IsingContourKernelP67bStatement := by
  intro n Θ₁ Θ₂ μ hμ hbase
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨βa, hβaFull, _, _, _, _, _, _, hP67a⟩ :=
    contourKernelInfiniteHeightCommonRootKernel_fixedReferenceEstimate_from_P67a
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  obtain ⟨βc, hβcFull, hCovariance⟩ := hwindowCovariance
  let β₀ := max βa βc
  have hβ₀full : fullLatticeContourKernelThreshold ≤ β₀ :=
    le_trans hβaFull (le_max_left _ _)
  refine ⟨β₀, hβ₀full, ?_⟩
  intro β hβ
  have hβa : βa ≤ β := le_trans (le_max_left _ _) hβ
  have hβc : βc ≤ β := le_trans (le_max_right _ _) hβ
  have hβfull : fullLatticeContourKernelThreshold ≤ β := le_trans hβ₀full hβ
  have hfixed : InfiniteHeightCommonRootKernelFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβfull := hP67a β hβa
  have hwindowCovariant : ∀ (reference : Cube → Bool) (A : Finset Cube) (k : Cube),
      (fullLatticeContourKernelWindowMeasure β hβfull reference A).map
          (contourKernelR101WindowEquiv k A) =
        fullLatticeContourKernelWindowMeasure β hβfull
          (contourKernelR101TranslateReference k reference)
          (A.image (contourKernelR101Translate k)) := by
    intro reference A k
    exact hCovariance β hβc reference A k
  exact contourKernelInfiniteHeightCommonRootJointMeasure_mixing_at_beta
    μ β hβfull hfixed hbase hwindowCovariant

end TiltedIsing.Impl.Ising
end
