-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelCommonRootCarrier
public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeLocalLimit
public import TiltedIsing.Impl.Ising.ContourKernelMixingNode
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Tactic

/-! # Infinite-height kernel in the common-root frame

The full-lattice kernel is evaluated at the reference configuration carried by each complete
common-root interface history, and the joint law is the rooted-history measure compounded with
that kernel (Proposition 6.25 [`prop:ising-contour-kernel`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open Filter Topology
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.Ising

/-- The reference spin configuration carried by a common-root interface history. The full
interface remains in the carrier; this projection selects its rooted bulk reference
(Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def contourKernelCommonRootReferenceConfiguration
    {n Θ₁ Θ₂ : ℕ+}
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) : Cube → Bool :=
  ((physicalInterface_commonRootHistoryEquiv
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P).1

/-- The infinite-height spin kernel in the common-root frame. At each rooted history it is the
full-lattice contour kernel with that history's reference configuration
(Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def contourKernelInfiniteHeightCommonRootKernel
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β) :
    Kernel (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (Cube → Bool) :=
  Kernel.ofFunOfCountable fun P =>
    fullLatticeContourKernelLaw β hβ
      (contourKernelCommonRootReferenceConfiguration P)

instance contourKernelInfiniteHeightCommonRootKernel_markov
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β) :
    IsMarkovKernel (contourKernelInfiniteHeightCommonRootKernel
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ) := by
  constructor
  intro P
  exact fullLatticeContourKernelLaw_probability β hβ
    (contourKernelCommonRootReferenceConfiguration P)

/-- The concrete infinite-height annealed joint law. It is the rooted-history measure
compounded with the full-lattice spin kernel at the reference configuration carried by each
history (Proposition 6.25 [`prop:ising-contour-kernel`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def contourKernelInfiniteHeightCommonRootJointMeasure
    {n Θ₁ Θ₂ : ℕ+} (μ : Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂))
    (β : ℝ) (hβ : fullLatticeContourKernelThreshold ≤ β) :
    Measure (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂) :=
  μ ⊗ₘ contourKernelInfiniteHeightCommonRootKernel
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ

instance contourKernelInfiniteHeightCommonRootJointMeasure_probability
    {n Θ₁ Θ₂ : ℕ+}
    (μ : Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂))
    [IsProbabilityMeasure μ] (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β) :
    IsProbabilityMeasure (contourKernelInfiniteHeightCommonRootJointMeasure
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) μ β hβ) := by
  constructor
  unfold contourKernelInfiniteHeightCommonRootJointMeasure
  rw [Measure.compProd_apply_univ]
  exact measure_univ

/-- The regular conditional spin law of the concrete infinite-height joint law is its defining
full-lattice kernel almost everywhere in the rooted-history marginal. -/
theorem contourKernelInfiniteHeightCommonRootJointMeasure_conditionalKernel_ae
    {n Θ₁ Θ₂ : ℕ+}
    (μ : Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂))
    [IsProbabilityMeasure μ] (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β) :
    jointLimitJointConditionalKernel
      (contourKernelInfiniteHeightCommonRootJointMeasure
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) μ β hβ) =ᵐ[μ]
      contourKernelInfiniteHeightCommonRootKernel
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ := by
  let K := contourKernelInfiniteHeightCommonRootKernel
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ
  let Q := contourKernelInfiniteHeightCommonRootJointMeasure
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) μ β hβ
  letI : IsProbabilityMeasure Q :=
    contourKernelInfiniteHeightCommonRootJointMeasure_probability μ β hβ
  have hpair : Nonempty
      (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ × (Cube → Bool)) :=
    nonempty_of_isProbabilityMeasure Q
  letI : Nonempty (Cube → Bool) :=
    ⟨(Classical.choice hpair).2⟩
  have hfst : Q.map Prod.fst = μ := by
    change (μ ⊗ₘ K).map Prod.fst = μ
    exact Measure.fst_compProd μ K
  have hfactor : Q.map (fun p :
      PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ × (Cube → Bool) => (p.1, p.2)) =
      Q.map Prod.fst ⊗ₘ K := by
    calc
      _ = Q := by simp
      _ = μ ⊗ₘ K := rfl
      _ = Q.map Prod.fst ⊗ₘ K := by rw [hfst]
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd
    measurable_fst.aemeasurable measurable_snd.aemeasurable hfactor
  simpa [Q, K, jointLimitJointConditionalKernel, hfst] using hcond

/-- The fixed-reference estimate for the actual full-lattice conditional kernel carried by a
common-root history. -/
def InfiniteHeightCommonRootKernelFixedReferenceEstimate
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β) : Prop :=
  ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
    ∃ R : ℕ, ∀ (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)
      (u : Cube → Cube),
      (∀ a ∈ f.window, ∀ b ∈ (h.reindex u).window,
        R < contourKernelCubeDistance a b) →
      |jointLimitCovariance
        (contourKernelInfiniteHeightCommonRootKernel β hβ P)
        f.eval (h.reindex u).eval| ≤ ε

private theorem contourKernelDistance_le_of_planarDistanceWithin
    {x y : Cube} {d : ℕ} (h : planarDistanceWithin x y d) :
    contourKernelCubeDistance x y ≤ d := by
  rcases h with ⟨h₁, h₂, h₃⟩
  have h₁' : (x.1 - y.1).natAbs ≤ d := by
    have hz : ((x.1 - y.1).natAbs : ℤ) ≤ (d : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h₁
    exact_mod_cast hz
  have h₂' : (x.2.1 - y.2.1).natAbs ≤ d := by
    have hz : ((x.2.1 - y.2.1).natAbs : ℤ) ≤ (d : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h₂
    exact_mod_cast hz
  have h₃' : (x.2.2 - y.2.2).natAbs ≤ d := by
    have hz : ((x.2.2 - y.2.2).natAbs : ℤ) ≤ (d : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h₃
    exact_mod_cast hz
  unfold contourKernelCubeDistance
  exact max_le h₁' (max_le h₂' h₃')

/-- The full-lattice bound yields uniform fixed-reference mixing of the infinite-height
kernel, including every state-dependent common-root reindexing of the second window. -/
theorem contourKernelInfiniteHeightCommonRootKernel_fixedReferenceEstimate_of_P67a
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (hβ : fullLatticeContourKernelThreshold ≤ β)
    (hP67β : ∃ β₀ : ℝ, ∃ hβ₀full : fullLatticeContourKernelThreshold ≤ β₀,
      ∃ hβ₀periodic : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∃ hβle : β₀ ≤ β,
          (∀ (reference : Cube → Bool) (A B : Finset Cube) (d : ℕ)
            (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ planarDistanceWithin a b d)
            (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
            (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
            (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
            let W := A ∪ B
            |jointLimitCovariance
              (fullLatticeContourKernelWindowMeasure β (le_trans hβ₀full hβle)
                reference W)
              (fun s : W → Bool => f (fun a : A =>
                s ⟨a.val, Finset.mem_union_left B a.property⟩))
              (fun s : W → Bool => g (fun b : B =>
                s ⟨b.val, Finset.mem_union_right A b.property⟩))|
              ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                Real.exp (-c * β * ((d : ℝ) + 1)))) :
    InfiniteHeightCommonRootKernelFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β hβ := by
  classical
  obtain ⟨β₀, hβ₀full, hβ₀periodic, C, c, hβ₀pos, hC, hc,
    ⟨hβle, hfull⟩⟩ := hP67β
  have hβpos : 0 < β := lt_of_lt_of_le hβ₀pos hβle
  intro f h ε hε
  let f' := f
  let h' := h
  let A := f'.window
  let B := h'.window
  let cardBound : ℝ := ((A.card + B.card : ℕ) : ℝ)
  let coefficient : ℝ := C * f'.bound * h'.bound * cardBound
  have hcoeff : 0 ≤ coefficient := by
    dsimp [coefficient, cardBound]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hC.le f'.bound_nonneg) h'.bound_nonneg)
      (Nat.cast_nonneg _)
  have hlinear : Tendsto (fun d : ℕ => c * β * (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hc hβpos)
  have hexponent : Tendsto (fun d : ℕ => -(c * β * (d : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hlinear
  have hexp : Tendsto (fun d : ℕ => Real.exp (-(c * β * (d : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hexponent
  have hsmall : Tendsto (fun d : ℕ => coefficient *
      Real.exp (-(c * β * (d : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using hexp.const_mul coefficient
  have hev : ∀ᶠ d : ℕ in atTop,
      coefficient * Real.exp (-(c * β * (d : ℝ))) ∈ Metric.ball 0 ε :=
    hsmall.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨R, hR⟩ := (Filter.eventually_atTop.1 hev)
  refine ⟨R, ?_⟩
  intro P u hsep
  letI : DecidableEq Cube := instDecidableEqProd
  let B' := (h'.reindex u).window
  let W := A ∪ B'
  let ν := fullLatticeContourKernelLaw β hβ
      (contourKernelCommonRootReferenceConfiguration P)
  let fW : (W → Bool) → ℝ := fun s => f'.value (fun a =>
    s ⟨a.val, Finset.mem_union_left B' a.property⟩)
  let hW : (W → Bool) → ℝ := fun s => (h'.reindex u).value (fun b =>
    s ⟨b.val, Finset.mem_union_right A b.property⟩)
  have hfW : ∀ s, |fW s| ≤ f'.bound := fun s => f'.bounded _
  have hhW : ∀ s, |hW s| ≤ h'.bound := fun s => (h'.reindex u).bounded _
  have hwindowCov :
      jointLimitCovariance
        (fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelCommonRootReferenceConfiguration P) W) fW hW =
      jointLimitCovariance ν f'.eval (h'.reindex u).eval := by
    have hmap := TiltedIsing.Impl.jointLimit_covariance_map ν W.restrict
      (Finset.measurable_restrict W) fW hW
      (measurable_of_countable fW) (measurable_of_countable hW)
    have hfcomp : fW ∘ W.restrict = f'.eval := by
      funext σ
      apply congrArg f'.value
      funext a
      rfl
    have hhcomp : hW ∘ W.restrict = (h'.reindex u).eval := by
      funext σ
      apply congrArg (h'.reindex u).value
      funext b
      rfl
    simpa [ν, fullLatticeContourKernelWindowMeasure, hfcomp, hhcomp] using hmap
  have hsep' : ∀ a ∈ A, ∀ b ∈ B', ¬ planarDistanceWithin a b R := by
    intro a ha b hb hnear
    have hdist := contourKernelDistance_le_of_planarDistanceWithin hnear
    exact (not_lt_of_ge hdist) (hsep a ha b hb)
  have hbound := hfull
    (contourKernelCommonRootReferenceConfiguration P) A B' R hsep'
    f'.value (h'.reindex u).value f'.bound h'.bound
    f'.bound_nonneg h'.bound_nonneg f'.bounded (h'.reindex u).bounded
  have hbound' :
      |jointLimitCovariance
        (fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelCommonRootReferenceConfiguration P) W) fW hW| ≤
        C * f'.bound * h'.bound * ((A.card + B'.card : ℕ) : ℝ) *
          Real.exp (-(c * β * ((R : ℝ) + 1))) := by
    simpa only [W, fW, hW, neg_mul] using hbound
  have hcard : B'.card ≤ B.card := by
    have hBimage : B' = B.image u := by
      ext b
      simp [B', B, h', TiltedIsing.Impl.JointLimitCylinder.reindex]
    rw [hBimage]
    exact Finset.card_image_le
  have hcardReal : ((A.card + B'.card : ℕ) : ℝ) ≤
      ((A.card + B.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left hcard A.card
  have hcoefficient : C * f'.bound * h'.bound * ((A.card + B'.card : ℕ) : ℝ) ≤
      coefficient := by
    dsimp [coefficient, cardBound]
    exact mul_le_mul_of_nonneg_left hcardReal
      (mul_nonneg (mul_nonneg hC.le f'.bound_nonneg) h'.bound_nonneg)
  have hsmallR : coefficient * Real.exp (-(c * β * (R : ℝ))) < ε := by
    have h := hR R le_rfl
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h
    have hnonneg : 0 ≤ coefficient * Real.exp (-(c * β * (R : ℝ))) :=
      mul_nonneg hcoeff (Real.exp_nonneg _)
    simpa [abs_of_nonneg hnonneg] using h
  calc
    |jointLimitCovariance
        (contourKernelInfiniteHeightCommonRootKernel β hβ P)
        f.eval (h.reindex u).eval| =
      |jointLimitCovariance ν f'.eval (h'.reindex u).eval| := by
        change |jointLimitCovariance
          (fullLatticeContourKernelLaw β hβ
            (contourKernelCommonRootReferenceConfiguration P))
          f.eval (h.reindex u).eval| = _
        rfl
    _ = |jointLimitCovariance
        (fullLatticeContourKernelWindowMeasure β hβ
          (contourKernelCommonRootReferenceConfiguration P) W) fW hW| :=
          congrArg abs hwindowCov.symm
    _ ≤ C * f'.bound * h'.bound * ((A.card + B'.card : ℕ) : ℝ) *
        Real.exp (-(c * β * ((R : ℝ) + 1))) := hbound'
    _ ≤ coefficient * Real.exp (-(c * β * (R : ℝ))) := by
      have hcardpart :
          C * f'.bound * h'.bound * ((A.card + B'.card : ℕ) : ℝ) *
              Real.exp (-(c * β * ((R : ℝ) + 1))) ≤
            coefficient * Real.exp (-(c * β * ((R : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hcoefficient (Real.exp_nonneg _)
      have hcp : 0 < c * β := mul_pos hc hβpos
      have harg : -(c * β * ((R : ℝ) + 1)) ≤ -(c * β * (R : ℝ)) := by
        calc
          -(c * β * ((R : ℝ) + 1)) = -(c * β * (R : ℝ)) - c * β := by ring
          _ ≤ -(c * β * (R : ℝ)) := sub_le_self _ hcp.le
      have hexple : Real.exp (-(c * β * ((R : ℝ) + 1))) ≤
          Real.exp (-(c * β * (R : ℝ))) := by
        exact Real.exp_le_exp.mpr harg
      calc
        _ ≤ coefficient * Real.exp (-(c * β * ((R : ℝ) + 1))) := hcardpart
        _ ≤ coefficient * Real.exp (-(c * β * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hexple hcoeff
    _ ≤ ε := le_of_lt hsmallR

/-- The compiled common-constant node supplies the large-temperature threshold and the
uniform fixed-reference estimate for the concrete infinite-height kernel. -/
theorem contourKernelInfiniteHeightCommonRootKernel_fixedReferenceEstimate_from_P67a :
    ∀ {n Θ₁ Θ₂ : ℕ+},
    ∃ β₀ : ℝ,
      ∃ hβ₀full : fullLatticeContourKernelThreshold ≤ β₀,
        ∃ hβ₀periodic : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
          ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
            ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
              InfiniteHeightCommonRootKernelFixedReferenceEstimate
                (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β (le_trans hβ₀full hβ) := by
  intro n Θ₁ Θ₂
  obtain ⟨β₀, hβ₀full, hβ₀periodic, C, c, hβ₀pos, hC, hc,
    ⟨hfull, _, _⟩⟩ := isingContourKernel_mixing_fixedReference_commonConstants
  refine ⟨β₀, hβ₀full, hβ₀periodic, C, c, hβ₀pos, hC, hc, ?_⟩
  intro β hβ
  have hβfull : fullLatticeContourKernelThreshold ≤ β := le_trans hβ₀full hβ
  have hfullβ := hfull β hβ
  exact contourKernelInfiniteHeightCommonRootKernel_fixedReferenceEstimate_of_P67a
    β hβfull ⟨β₀, hβ₀full, hβ₀periodic, C, c, hβ₀pos, hC, hc,
      ⟨hβ, hfullβ⟩⟩

end TiltedIsing.Impl.Ising
