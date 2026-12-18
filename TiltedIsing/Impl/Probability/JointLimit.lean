-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimitCylinderMixing

/-! The annealed joint-limit lemma, Lemma 6.7 [`lem:joint-limit`]. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace TiltedIsing.Impl
universe u v

/-- The product-cylinder stage of mixing transfer: stationarity, mixing of the base limit,
and the iterated conditional covariance hypothesis imply mixing of the joint local
limit, tested on products of bounded base and surface cylinders, the generating
class in the source proof. Separation is the cofinite filter on a countably infinite
group (on ℤ², leaving every finite box). Source: the proof of Lemma 6.7 [`lem:joint-limit`]. No derived mean-replacement estimate is a hypothesis. -/
private theorem jointLimit_productMixing {G ι κ : Type*} {V W : Type v}
    [Group G] [Countable G] [Infinite G] [MulAction G ι] [MulAction G κ]
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W)
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hQ : jointLimitLocally D.P Q)
    (hstat : ∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation g) = D.P n)
    (hbase : JointLimitBaseMixing (G := G) D.baseLimit)
    (hcond : JointLimitConditionalMixing (G := G) D) :
    JointLimitProductMixing (G := G) Q := by
  let : ∀ n, IsProbabilityMeasure (D.P n) := D.probability
  intro a b f h
  let C₁ := a.bound*b.bound
  let C₂ := 2*a.bound*b.bound*f.bound*h.bound
  have hC₁ : 0 ≤ C₁ := mul_nonneg a.bound_nonneg b.bound_nonneg
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      a.bound_nonneg) b.bound_nonneg) f.bound_nonneg) h.bound_nonneg
  let L := C₁+4*C₂+3
  have hL : 0 < L := by dsimp [L]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(2*L)
  have hη : 0 < η := div_pos hε (by positivity)
  have hdf : ∀ᶠ r in atTop, D.delta f.window r < η :=
    (tendsto_order.mp (D.delta_zero f.window)).2 η hη
  have hdh : ∀ᶠ r in atTop, D.delta h.window r < η :=
    (tendsto_order.mp (D.delta_zero h.window)).2 η hη
  obtain ⟨r, hfr, hhr⟩ := (hdf.and hdh).exists
  let af := a.mul (D.kernelMean f r)
  let bh := b.mul (D.kernelMean h r)
  have hbm := Metric.tendsto_nhds.mp (hbase af bh) η hη
  filter_upwards [hcond f h η hη, hbm] with g hcg hbg
  let bg := b.reindex (fun i => g⁻¹ • i)
  let hg := h.reindex (fun i => g⁻¹ • i)
  let bhg := bh.reindex (fun i => g⁻¹ • i)
  let q := jointLimitCovariance Q (fun p => a.eval p.2*f.eval p.1)
    (fun p => bg.eval p.2*hg.eval p.1)
  let R : ℕ → ℝ := fun n => jointLimitCovariance (D.P n)
    (fun p => a.eval p.2*f.eval p.1) (fun p => bg.eval p.2*hg.eval p.1)
  let S : ℕ → ℝ := fun n => jointLimitCovariance (D.P n)
    (fun p => af.eval p.2) (fun p => bhg.eval p.2)
  let s := jointLimitCovariance D.baseLimit af.eval bhg.eval
  have htR : Tendsto R atTop (𝓝 q) :=
    jointLimit_productCovariance_tendsto D.P Q hQ a bg f hg
  have htS : Tendsto S atTop (𝓝 s) := D.baseCovariance_tendsto af bhg
  have heR := Metric.tendsto_nhds.mp htR η hη
  have heS := Metric.tendsto_nhds.mp htS η hη
  obtain ⟨n, hn, hcn, hnR, hnS⟩ := ((D.covariance_replacement hstat a b f h g r η hη).and
    (hcg.and (heR.and heS))).exists
  have hrep : |R n-S n| ≤ C₁*η+4*C₂*η := by
    have hmul₁ := mul_le_mul_of_nonneg_left hcn hC₁
    have hmul₂ : C₂*(D.delta f.window r+D.delta h.window r+2*η) ≤ C₂*(4*η) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂
    exact hn.trans (by dsimp [R, S, af, bh, bhg, bg, hg, C₁, C₂] at *; nlinarith only [hmul₁, hmul₂])
  have hnR' : |R n-q| < η := by simpa only [Real.dist_eq] using hnR
  have hnS' : |S n-s| < η := by simpa only [Real.dist_eq] using hnS
  have hs : |s| < η := by
    change |jointLimitCovariance D.baseLimit af.eval
      (fun s => bh.eval (s ∘ fun i => g⁻¹ • i))| < η
    simpa only [Real.dist_eq, sub_zero] using hbg
  have hbound : |q| < L*η := by
    have h₁ := abs_add_le (q-R n) (R n-S n)
    have h₂ := abs_add_le (q-S n) (S n-s)
    have h₃ := abs_add_le (q-s) s
    rw [sub_add_sub_cancel] at h₁ h₂
    rw [sub_add_cancel] at h₃
    rw [abs_sub_comm q (R n)] at h₁
    dsimp [L]
    linarith
  have hhalf : L*η = ε/2 := by dsimp [η]; field_simp
  change dist q 0 < ε
  rw [Real.dist_eq, sub_zero]
  linarith

/-- **`lem:joint-limit#mixing-transfer`.** Stationary finite-volume couplings, a mixing
base limit, and decay of expected absolute conditional covariance imply mixing of
all bounded joint cylinder functions. The conditional covariance is computed from
`condDistrib`; separation is the cofinite filter on a countably infinite translation
group, equivalently leaving every finite box for ℤ².
Source: the proof of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimit_mixingTransfer {G ι κ : Type*} {V W : Type v}
    [Group G] [Countable G] [Infinite G] [MulAction G ι] [MulAction G κ]
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W)
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hQ : jointLimitLocally D.P Q)
    (hstat : ∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation g) = D.P n)
    (hbase : JointLimitBaseMixing (G := G) D.baseLimit)
    (hcond : JointLimitConditionalMixing (G := G) D) :
    JointLimitMixing (G := G) Q := by
  apply jointLimit_productMixing_to_mixing Q
    ((jointLimit_windowwise D).2.2 Q inferInstance hQ G hstat)
  exact jointLimit_productMixing D Q hQ hstat hbase hcond

/-- **`lem:joint-limit`.** The concrete annealed kernel hypotheses give a unique local
probability coupling, full-countable-window TV convergence and tightness, and transfer
stationarity. Under base mixing and the stated conditional covariance decay they also
transfer mixing. This combines the windowwise, countable-data, and mixing steps.

Source: Lemma 6.7 [`lem:joint-limit`], with carrier fixed.
Mixing is stated for arbitrary bounded joint cylinder functions.
The additional consequence formulated using Mathlib's `ErgodicSMul` is not asserted here. -/
theorem jointLimit {ι κ : Type*} {V W : Type v}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) :
    (∀ (A : Finset κ) (C : Finset ι) (r : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
        jointLimitTV (jointLimitWindowLaw (D.P p.1) A C)
          (jointLimitWindowLaw (D.P p.2) A C) ≤ 2*D.delta A r+ε) ∧
    (∃! Q : Measure ((κ → W) × (ι → V)),
      IsProbabilityMeasure Q ∧ jointLimitLocally D.P Q) ∧
    (∀ Q : Measure ((κ → W) × (ι → V)), IsProbabilityMeasure Q → jointLimitLocally D.P Q →
      (∀ (A : Finset κ) (C : Finset ι),
        Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (D.P n) A C)
          (jointLimitWindowLaw Q A C)) atTop (𝓝 0) ∧
        ∀ ε > 0, ∃ F : Finset ((A → W) × (C → V)), ∀ n,
          1-ε ≤ (jointLimitWindowLaw (D.P n) A C).real (F : Set ((A → W) × (C → V)))) ∧
      (∀ (G : Type u) [Group G] [MulAction G ι] [MulAction G κ],
        (∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation (V := V) (W := W) g) = D.P n) →
          ∀ g : G, Q.map (jointLimitTranslation g) = Q) ∧
      (∀ (G : Type u) [Group G] [Countable G] [Infinite G] [MulAction G ι] [MulAction G κ],
        (∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation (V := V) (W := W) g) = D.P n) →
        JointLimitBaseMixing (G := G) D.baseLimit → JointLimitConditionalMixing (G := G) D →
          JointLimitMixing (G := G) Q)) := by
  have hw := jointLimit_windowwise.{u} D
  refine ⟨hw.1, hw.2.1, ?_⟩
  intro Q hprob hlocal
  refine ⟨(jointLimit_countableData D).2 Q hprob hlocal, hw.2.2 Q hprob hlocal, ?_⟩
  intro G instGroup instCountable instInfinite instBase instSurface hstat hbase hcond
  let := hprob
  exact jointLimit_mixingTransfer D Q hlocal hstat hbase hcond

end TiltedIsing.Impl
end
