-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TiltedIsing.Impl.Transfer.LiftFibersHeight
public import TiltedIsing.Impl.Transfer.StationaryDisplacement

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Logarithmic displacement preserves the reference plane

The exponential-tail moment bound, Borel–Cantelli logarithmic displacement estimate, and transfer
of the reference-plane asymptotic in `lem:physical-reconstruction#tail-plane-control`,
the proof of Lemma 6.15 [`lem:physical-reconstruction`].
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Transfer

/-- Stationarity transports a one-site exponential displacement tail to every physical
base point.  The event is the source event `|R₀| ≥ r`, translated using the common-rerooting
cocycle. -/
theorem physical_reconstruction_displacement_tail_at_every_site
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Ω μ)
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (hcov : ∀ v ω z, R (A.shift v ω) z = R ω (z + v))
    (C c : ℝ)
    (hTail : ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω (0, 0)|}).toReal ≤ C * Real.exp (-c * r))
    (z : ℤ × ℤ) (r : ℝ) (hr : 0 ≤ r) :
    (μ {ω | r ≤ |R ω z|}).toReal ≤ C * Real.exp (-c * r) := by
  let S₀ : Set Ω := {ω | r ≤ |R ω (0, 0)|}
  let Sz : Set Ω := {ω | r ≤ |R ω z|}
  have hcoord : Measurable (fun ω => R ω (0, 0)) := (measurable_pi_iff.mp hR) (0, 0)
  have hS₀ : MeasurableSet S₀ := by
    change MeasurableSet {ω | r ≤ |R ω (0, 0)|}
    exact measurableSet_le measurable_const hcoord.abs
  have hpre : (A.shift z) ⁻¹' S₀ = Sz := by
    ext ω
    change (r ≤ |R (A.shift z ω) (0, 0)|) ↔ r ≤ |R ω z|
    rw [hcov z ω (0, 0)]
    rw [show ((0, 0) : ℤ × ℤ) + z = z by ext <;> simp]
  have hmeasure : μ Sz = μ S₀ := by
    rw [← hpre]
    exact (A.measurePreserving z).measure_preimage hS₀.nullMeasurableSet
  calc
    (μ {ω | r ≤ |R ω z|}).toReal = (μ Sz).toReal := by rfl
    _ = (μ S₀).toReal := congrArg ENNReal.toReal hmeasure
    _ ≤ C * Real.exp (-c * r) := hTail r hr

/-! ### HELPER Statement — stationarity transports the displacement tail

Lean statement, verbatim:

```lean
theorem physical_reconstruction_displacement_tail_at_every_site
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Ω μ)
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (hcov : ∀ v ω z, R (A.shift v ω) z = R ω (z + v))
    (C c : ℝ)
    (hTail : ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω (0, 0)|}).toReal ≤ C * Real.exp (-c * r))
    (z : ℤ × ℤ) (r : ℝ) (hr : 0 ≤ r) :
    (μ {ω | r ≤ |R ω z|}).toReal ≤ C * Real.exp (-c * r)
```

- Stationary law and physical reroots: `A`.
- Measurable displacement field and its translation cocycle: `R`, `hR`, and `hcov`.
- Exponential tail at the origin: `C`, `c`, and `hTail`.
- Tail at any translated site: the conclusion, using measure preservation of `A.shift z`.

This is the stationarity clause used before the Borel–Cantelli estimate in the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

/-- Max-norm radius of a physical base square. -/
def physicalBaseRadius (z : ℤ × ℤ) : ℝ :=
  max |(z.1 : ℝ)| |(z.2 : ℝ)|

/-- Uniform-on-balls convergence of a random height to the plane with coefficients `a,b`. -/
def HasUniformPhysicalPlane {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : ℤ × ℤ → Ω → ℝ) (a b : ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
      physicalBaseRadius z ≤ R →
        |h z ω + a * (z.1 : ℝ) + b * (z.2 : ℝ)| ≤ ε * R

/-- The source's pathwise logarithmic displacement estimate, with the physical max norm. -/
def HasLogarithmicPhysicalDisplacement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : Ω → (ℤ × ℤ → ℝ)) : Prop :=
  ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℤ × ℤ,
    |R ω z| ≤ C * Real.log (2 + physicalBaseRadius z)

private theorem physicalTailKernel_summable (p : ℝ) (hp : 3 < p) :
    Summable (fun z : ℤ × ℤ => (2 + physicalBaseRadius z) ^ (-p)) := by
  let s := p / 2
  have hs : 1 < s := by dsimp [s]; linarith
  let f : ℤ → ℝ := fun x => (|(x : ℝ) + 1 / 2|) ^ (-s)
  have hf : Summable f := by
    have h := (Real.summable_one_div_int_add_rpow (1 / 2) s).2 hs
    simpa [f, Real.rpow_neg (abs_nonneg _)] using h
  have hprod : Summable (fun z : ℤ × ℤ => f z.1 * f z.2) := by
    apply (summable_prod_of_nonneg (fun z : ℤ × ℤ => mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))).2
    constructor
    · intro x
      exact hf.mul_left (f x)
    · have hsum : Summable (fun x : ℤ => f x * ∑' y : ℤ, f y) :=
        hf.mul_right _
      have heq : (fun x : ℤ => ∑' y : ℤ, f x * f y) =
          fun x => f x * ∑' y : ℤ, f y := by
        funext x
        exact hf.tsum_mul_left (f x)
      rw [← heq] at hsum
      exact hsum
  apply hprod.of_nonneg_of_le
  · intro z
    exact Real.rpow_nonneg (by dsimp [physicalBaseRadius]; positivity) _
  · intro z
    let a : ℝ := 2 + physicalBaseRadius z
    have ha : 0 < a := by dsimp [a, physicalBaseRadius]; positivity
    have hrad : 0 ≤ physicalBaseRadius z := by
      dsimp [physicalBaseRadius]
      positivity
    have hax : |(z.1 : ℝ) + 1 / 2| ≤ a := by
      dsimp [a, physicalBaseRadius]
      calc
        |(z.1 : ℝ) + 1 / 2| ≤ |(z.1 : ℝ)| + |(1 / 2 : ℝ)| := abs_add_le _ _
        _ ≤ 2 + max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
          have hmax := le_max_left |(z.1 : ℝ)| |(z.2 : ℝ)|
          norm_num
          linarith
    have hay : |(z.2 : ℝ) + 1 / 2| ≤ a := by
      dsimp [a, physicalBaseRadius]
      calc
        |(z.2 : ℝ) + 1 / 2| ≤ |(z.2 : ℝ)| + |(1 / 2 : ℝ)| := abs_add_le _ _
        _ ≤ 2 + max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
          have hmax := le_max_right |(z.1 : ℝ)| |(z.2 : ℝ)|
          norm_num
          linarith
    have hax0 : 0 < |(z.1 : ℝ) + 1 / 2| := by
      apply abs_pos.mpr
      intro h
      have hreal : 2 * (z.1 : ℝ) + 1 = 0 := by linarith
      have h' : (2 * z.1 + 1 : ℤ) = 0 := by exact_mod_cast hreal
      omega
    have hay0 : 0 < |(z.2 : ℝ) + 1 / 2| := by
      apply abs_pos.mpr
      intro h
      have hreal : 2 * (z.2 : ℝ) + 1 = 0 := by linarith
      have h' : (2 * z.2 + 1 : ℤ) = 0 := by exact_mod_cast hreal
      omega
    have hpowx : a ^ (-s) ≤ |(z.1 : ℝ) + 1 / 2| ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hax0 hax (by dsimp [s]; linarith)
    have hpowy : a ^ (-s) ≤ |(z.2 : ℝ) + 1 / 2| ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hay0 hay (by dsimp [s]; linarith)
    have hmul : a ^ (-s) * a ^ (-s) ≤ f z.1 * f z.2 :=
      mul_le_mul hpowx hpowy (Real.rpow_nonneg (le_of_lt ha) _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    have hpdecomp : -p = -s + -s := by dsimp [s]; ring
    rw [hpdecomp, Real.rpow_add ha]
    exact hmul

/-- Exponential displacement tails give a summable family of logarithmic-exceedance events on
the physical lattice. The exponent threshold is the source's `K > 3/c` in
the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/
theorem physical_reconstruction_logTail_events_summable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (C c K : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hK : 3 / c < K)
    (hTail : ∀ z : ℤ × ℤ, ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω z|}).toReal ≤ C * Real.exp (-c * r)) :
    Summable (fun z : ℤ × ℤ =>
      (μ {ω | K * Real.log (2 + physicalBaseRadius z) ≤ |R ω z|}).toReal) := by
  let p := c * K
  have hp : 3 < p := by
    have h := (div_lt_iff₀ hc).mp hK
    dsimp [p]
    nlinarith [mul_comm K c]
  have hkernel := physicalTailKernel_summable p hp
  have hmajor : Summable (fun z : ℤ × ℤ => C * (2 + physicalBaseRadius z) ^ (-p)) :=
    hkernel.mul_left C
  apply hmajor.of_nonneg_of_le
  · intro z
    positivity
  · intro z
    let A := 2 + physicalBaseRadius z
    have hA : 0 < A := by dsimp [A, physicalBaseRadius]; positivity
    have hrad : 0 ≤ physicalBaseRadius z := by
      dsimp [physicalBaseRadius]
      positivity
    have hAone : 1 ≤ A := by dsimp [A]; linarith
    have hlog : 0 ≤ Real.log A := Real.log_nonneg hAone
    have hr : 0 ≤ K * Real.log A := mul_nonneg (le_of_lt (lt_trans (by positivity) hK)) hlog
    have ht := hTail z (K * Real.log A) hr
    rw [show -c * (K * Real.log A) = (-p) * Real.log A by dsimp [p]; ring] at ht
    have hexp : Real.exp ((-p) * Real.log A) = A ^ (-p) := by
      rw [Real.rpow_def_of_pos hA]
      congr 1
      ring
    rw [hexp] at ht
    exact ht

/-- An exponential tail at the root gives every finite positive moment of the root displacement,
by the layer-cake formula and exponential decay of polynomially weighted tails. -/
theorem physical_reconstruction_exponential_tail_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hTail : ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω (0, 0)|}).toReal ≤ C * Real.exp (-c * r))
    (p : ℝ) (hp : 0 < p) :
    Integrable (fun ω => |R ω (0, 0)| ^ p) μ := by
  let f : Ω → ℝ := fun ω => |R ω (0, 0)|
  let q := p - 1
  let g : ℝ → ℝ := fun t => C * (t ^ q * Real.exp (-c * t ^ (1 : ℝ)))
  have hsite : Measurable (fun ω => R ω (0, 0)) :=
    (measurable_pi_apply (0, 0)).comp hR
  have hfmeas : AEStronglyMeasurable f μ := by
    dsimp [f]
    exact hsite.abs.aestronglyMeasurable
  have hf_nonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards with ω
    exact abs_nonneg _
  have hformula := MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul μ
    hf_nonneg hfmeas.aemeasurable hp
  have hkernel : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := q) (b := c) (by dsimp [q]; linarith) one_pos hc
    exact hbase.const_mul C
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    dsimp [g]
    exact mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) q)
      (Real.exp_nonneg _))
  have hkernel_ne_top :
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) ≠ ∞ :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hkernel.aestronglyMeasurable hg_nonneg).mpr hkernel
  have htailBound (t : ℝ) (ht : 0 < t) :
      μ {ω | t ≤ f ω} ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := by
    have hreal := hTail t ht.le
    have hnonneg : 0 ≤ C * Real.exp (-c * t) :=
      mul_nonneg hC (Real.exp_nonneg _)
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
      hnonneg).2
    simpa [f] using hreal
  have hboundIntegral :
      (∫⁻ t in Set.Ioi (0 : ℝ),
        μ {ω | t ≤ f ω} * ENNReal.ofReal (t ^ q)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t) := by
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have htail := htailBound t ht
    have hpow : 0 ≤ t ^ q := Real.rpow_nonneg (le_of_lt ht) q
    calc
      μ {ω | t ≤ f ω} * ENNReal.ofReal (t ^ q) ≤
          ENNReal.ofReal (C * Real.exp (-c * t)) * ENNReal.ofReal (t ^ q) :=
            by simpa [mul_comm] using mul_le_mul_right htail (ENNReal.ofReal (t ^ q))
      _ = ENNReal.ofReal (g t) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _))]
        congr 1
        dsimp [g]
        rw [Real.rpow_one]
        ring
  have hbound_ne_top :
      (∫⁻ t in Set.Ioi (0 : ℝ),
        μ {ω | t ≤ f ω} * ENNReal.ofReal (t ^ q)) ≠ ∞ :=
    ne_top_of_le_ne_top hkernel_ne_top hboundIntegral
  have hmoment_ne_top :
      (∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ) ≠ ∞ := by
    rw [hformula]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbound_ne_top
  have hpmeas : AEStronglyMeasurable (fun ω => f ω ^ p) μ := by
    fun_prop
  have hpnonneg : 0 ≤ᵐ[μ] fun ω => f ω ^ p := by
    filter_upwards with ω
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hintegrable := (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
    hpmeas hpnonneg).mp hmoment_ne_top
  simpa [f] using hintegrable

/-! ### Statement — exponential tails give all positive moments

Lean statement, verbatim:

```lean
theorem physical_reconstruction_exponential_tail_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hTail : ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω (0, 0)|}).toReal ≤ C * Real.exp (-c * r))
    (p : ℝ) (hp : 0 < p) :
    Integrable (fun ω => |R ω (0, 0)| ^ p) μ
```

- Exponential tail of the origin displacement: `C`, `c`, `hC`, `hc`, and `hTail`.
- Measurable displacement field: `R` and `hR`.
- Any positive moment order: `p` and `hp`.
- Integrability of that moment: the conclusion, by the layer-cake formula and exponential decay
  of polynomially weighted tails.

Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

private theorem physical_log_bound_of_finite_exceptions
    (Rω : ℤ × ℤ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hbad : {z : ℤ × ℤ |
      K * Real.log (2 + physicalBaseRadius z) ≤ |Rω z|}.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℤ × ℤ,
      |Rω z| ≤ C * Real.log (2 + physicalBaseRadius z) := by
  let F := hbad.toFinset
  let ratio : ℤ × ℤ → ℝ := fun z =>
    |Rω z| / Real.log (2 + physicalBaseRadius z)
  let C := K + ∑ z ∈ F, ratio z
  have hlog (z : ℤ × ℤ) : 0 < Real.log (2 + physicalBaseRadius z) := by
    apply Real.log_pos
    have hrad : 0 ≤ physicalBaseRadius z := by
      dsimp [physicalBaseRadius]
      positivity
    linarith
  have hratio (z : ℤ × ℤ) : 0 ≤ ratio z := by
    dsimp [ratio]
    exact div_nonneg (abs_nonneg _) (le_of_lt (hlog z))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg hK (Finset.sum_nonneg fun x hx => hratio x)
  refine ⟨C, hC, ?_⟩
  intro z
  by_cases hz : K * Real.log (2 + physicalBaseRadius z) ≤ |Rω z|
  · have hzF : z ∈ F := by simpa [F] using hz
    have hsingle : ratio z ≤ ∑ x ∈ F, ratio x :=
      Finset.single_le_sum (fun x hx => hratio x) hzF
    have hmul := mul_le_mul_of_nonneg_right hsingle (le_of_lt (hlog z))
    have hcancel : ratio z * Real.log (2 + physicalBaseRadius z) = |Rω z| := by
      dsimp [ratio]
      exact div_mul_cancel₀ _ (ne_of_gt (hlog z))
    rw [hcancel] at hmul
    change |Rω z| ≤ (K + ∑ x ∈ F, ratio x) *
      Real.log (2 + physicalBaseRadius z)
    calc
      |Rω z| ≤ (∑ x ∈ F, ratio x) * Real.log (2 + physicalBaseRadius z) := hmul
      _ ≤ (K + ∑ x ∈ F, ratio x) * Real.log (2 + physicalBaseRadius z) := by
        rw [add_mul]
        exact le_add_of_nonneg_left (mul_nonneg hK (le_of_lt (hlog z)))
  · have hz' : |Rω z| < K * Real.log (2 + physicalBaseRadius z) := lt_of_not_ge hz
    have hKleC : K ≤ C := by
      dsimp [C]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x hx => hratio x)
    exact (le_of_lt hz').trans (mul_le_mul_of_nonneg_right hKleC
      (le_of_lt (hlog z)))

/-! The exponential-tail estimate and first Borel–Cantelli step in
the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/
theorem physical_reconstruction_logarithmic_displacement_of_exponential_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Ω μ)
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (hcov : ∀ v ω z, R (A.shift v ω) z = R ω (z + v))
    (C c K : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hK : 3 / c < K)
    (hTail : ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω (0, 0)|}).toReal ≤ C * Real.exp (-c * r)) :
    HasLogarithmicPhysicalDisplacement μ R := by
  have hTailAll (z : ℤ × ℤ) (r : ℝ) (hr : 0 ≤ r) :
      (μ {ω | r ≤ |R ω z|}).toReal ≤ C * Real.exp (-c * r) :=
    physical_reconstruction_displacement_tail_at_every_site A R hR hcov C c hTail z r hr
  have hsum := physical_reconstruction_logTail_events_summable
    R hR C c K hC hc hK hTailAll
  let E (z : ℤ × ℤ) : Set Ω :=
    {ω | K * Real.log (2 + physicalBaseRadius z) ≤ |R ω z|}
  let p (z : ℤ × ℤ) : NNReal := (μ (E z)).toNNReal
  have hpReal : Summable (fun z : ℤ × ℤ => (p z : ℝ)) := by
    have heq : (fun z : ℤ × ℤ => (p z : ℝ)) =
        fun z => (μ (E z)).toReal := by
      funext z
      simp [p, ENNReal.coe_toNNReal_eq_toReal]
    rw [heq]
    exact hsum
  have hp : Summable p := NNReal.summable_coe.mp hpReal
  have hsumENN : (∑' z : ℤ × ℤ, μ (E z)) ≠ (⊤ : ENNReal) := by
    have hcoe : (∑' z : ℤ × ℤ, (p z : ENNReal)) ≠ (⊤ : ENNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mpr hp
    have hfun : (fun z : ℤ × ℤ => μ (E z)) = fun z => (p z : ENNReal) := by
      funext z
      exact (ENNReal.coe_toNNReal (measure_ne_top μ (E z))).symm
    rw [hfun]
    exact hcoe
  have hfinite := MeasureTheory.ae_finite_setOfPred_mem hsumENN
  filter_upwards [hfinite] with ω hω
  exact physical_log_bound_of_finite_exceptions (fun z => R ω z) K
    (le_of_lt (lt_trans (by positivity) hK)) (by
      simpa [E] using hω)

/-! ### Statement — exponential tail gives pathwise logarithmic displacement

Lean statement, verbatim:

```lean
theorem physical_reconstruction_logarithmic_displacement_of_exponential_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Ω μ)
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (hcov : ∀ v ω z, R (A.shift v ω) z = R ω (z + v))
    (C c K : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hK : 3 / c < K)
    (hTail : ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω (0, 0)|}).toReal ≤ C * Real.exp (-c * r)) :
    HasLogarithmicPhysicalDisplacement μ R
```

- Stationary physical rerooting and the displacement translation cocycle:
  `A`, `R`, `hR`, and `hcov`.
- Exponential tail at the root: `C`, `c`, `hc`, and `hTail`.
- Lattice summability threshold: `K` and `hK : 3 / c < K`.
- Almost surely, one finite constant bounds `|R_z|` by `log (2 + |z|)` for every physical
  lattice point: the conclusion, proved by sitewise stationarity, summable exceedance events,
  Borel–Cantelli, and absorption of the finite exceptional set.

Source clause: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

/-- A displacement that is logarithmic uniformly over physical base squares leaves the limiting
reference plane unchanged (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem physical_reconstruction_plane_transfer_of_logarithmic_displacement
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Ω → (ℤ × ℤ → ℝ)) (φ h : ℤ × ℤ → Ω → ℝ)
    (a b : ℝ)
    (hdecode : ∀ z ω, h z ω = φ z ω + R ω z)
    (hlog : HasLogarithmicPhysicalDisplacement μ R)
    (hφplane : HasUniformPhysicalPlane μ φ a b) :
    HasUniformPhysicalPlane μ h a b := by
  filter_upwards [hlog, hφplane] with ω hωlog hωplane
  obtain ⟨C, hC, hRlog⟩ := hωlog
  intro ε hε
  obtain ⟨Rφ, hRφ, hφ⟩ := hωplane (ε / 2) (by positivity)
  let δ := ε / (4 * (C + 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hlogLittle := Real.isLittleO_log_id_atTop.def hδ
  have hshift : Tendsto (fun R : ℝ => R + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_id
  have hlogEventually : ∀ᶠ R : ℝ in atTop,
      |Real.log (R + 2)| ≤ δ * |R + 2| := by
    filter_upwards [hshift.eventually hlogLittle] with R hR
    simpa only [Real.norm_eq_abs, id_eq] using hR
  obtain ⟨Rlog, hRlogEvent⟩ := (eventually_atTop.1 hlogEventually)
  let R₀ := max 2 (max Rφ Rlog)
  have hR₀ : 1 ≤ R₀ := by
    dsimp [R₀]
    exact le_trans (by norm_num) (le_max_left 2 (max Rφ Rlog))
  refine ⟨R₀, hR₀, ?_⟩
  intro Rbig hRbig z hz
  have hR2 : 2 ≤ Rbig := le_trans (le_max_left _ _) hRbig
  have hRφ' : Rφ ≤ Rbig :=
    le_trans (le_trans (le_max_left Rφ Rlog) (le_max_right 2 (max Rφ Rlog))) hRbig
  have hRlog' : Rlog ≤ Rbig :=
    le_trans (le_trans (le_max_right Rφ Rlog) (le_max_right 2 (max Rφ Rlog))) hRbig
  have hφbound := hφ Rbig hRφ' z hz
  have hlogBound := hRlogEvent Rbig hRlog'
  have hargPos : 0 < 2 + physicalBaseRadius z := by
    have hrad : 0 ≤ physicalBaseRadius z := by
      dsimp [physicalBaseRadius]
      positivity
    linarith
  have hrad : 0 ≤ physicalBaseRadius z := by
    dsimp [physicalBaseRadius]
    positivity
  have hargLe : 2 + physicalBaseRadius z ≤ Rbig + 2 := by linarith
  have hlogMono := Real.log_le_log hargPos hargLe
  have hlogNonneg : 0 ≤ Real.log (2 + physicalBaseRadius z) := by
    apply Real.log_nonneg
    linarith
  have hRargPos : 0 < Rbig + 2 := by linarith
  have hlogRNonneg : 0 ≤ Real.log (Rbig + 2) := by
    apply Real.log_nonneg
    linarith
  have hlogAbs : |Real.log (Rbig + 2)| = Real.log (Rbig + 2) := abs_of_nonneg hlogRNonneg
  have hargAbs : |Rbig + 2| = Rbig + 2 := abs_of_pos hRargPos
  have hdisp : |R ω z| ≤ ε / 2 * Rbig := by
    calc
      |R ω z| ≤ C * Real.log (2 + physicalBaseRadius z) := hRlog z
      _ ≤ C * Real.log (Rbig + 2) := mul_le_mul_of_nonneg_left hlogMono hC
      _ = C * |Real.log (Rbig + 2)| := by rw [hlogAbs]
      _ ≤ C * (δ * |Rbig + 2|) := mul_le_mul_of_nonneg_left hlogBound hC
      _ = C * (δ * (Rbig + 2)) := by rw [hargAbs]
      _ ≤ ε / 2 * Rbig := by
        have hRnonneg : 0 ≤ Rbig := by linarith
        have hCcoef : C * δ ≤ ε / 4 := by
          have hfrac : C / (4 * (C + 1)) ≤ 1 / 4 := by
            apply (div_le_iff₀ (by positivity : 0 < 4 * (C + 1))).2
            nlinarith [hC]
          calc
            C * δ = ε * (C / (4 * (C + 1))) := by dsimp [δ]; ring
            _ ≤ ε * (1 / 4) := mul_le_mul_of_nonneg_left hfrac hε.le
            _ = ε / 4 := by ring
        have hRplus : Rbig + 2 ≤ 2 * Rbig := by linarith
        calc
          C * (δ * (Rbig + 2)) = (C * δ) * (Rbig + 2) := by ring
          _ ≤ (ε / 4) * (Rbig + 2) :=
            mul_le_mul_of_nonneg_right hCcoef (by linarith)
          _ ≤ (ε / 4) * (2 * Rbig) :=
            mul_le_mul_of_nonneg_left hRplus (by positivity)
          _ = ε / 2 * Rbig := by ring
  have hdecode' := hdecode z ω
  rw [hdecode']
  calc
    |φ z ω + R ω z + a * (z.1 : ℝ) + b * (z.2 : ℝ)| ≤
        |φ z ω + a * (z.1 : ℝ) + b * (z.2 : ℝ)| + |R ω z| := by
          calc
            _ = |(φ z ω + a * (z.1 : ℝ) + b * (z.2 : ℝ)) + R ω z| := by congr 1 <;> ring
            _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 2 * Rbig + ε / 2 * Rbig := add_le_add hφbound hdisp
    _ = ε * Rbig := by ring

/-! ### HELPER Statement — logarithmic displacement plane transfer

Lean statement, verbatim:

```lean
theorem physical_reconstruction_plane_transfer_of_logarithmic_displacement
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Ω → (ℤ × ℤ → ℝ)) (φ h : ℤ × ℤ → Ω → ℝ)
    (a b : ℝ)
    (hdecode : ∀ z ω, h z ω = φ z ω + R ω z)
    (hlog : HasLogarithmicPhysicalDisplacement μ R)
    (hφplane : HasUniformPhysicalPlane μ φ a b) :
    HasUniformPhysicalPlane μ h a b
```

- Source reconstructed height: `h`, decomposed as reference height plus displacement by
  `hdecode`.
- Source reference-plane asymptotic from `eq:physical-reference-plane`: `hφplane`.
- Logarithmic displacement obtained by the source's exponential-tail Borel–Cantelli step:
  `hlog`.
- Same limiting plane for the reconstructed height: the conclusion.

This is the deterministic plane-transfer clause of
`lem:physical-reconstruction#tail-plane-control`, the proof of Lemma 6.15 [`lem:physical-reconstruction`].
-/

/-! ### Statement — `lem:physical-reconstruction#tail-plane-control`

Lean statement, verbatim:

```lean
theorem physical_reconstruction_tail_plane_control
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Ω μ)
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (hcov : ∀ v ω z, R (A.shift v ω) z = R ω (z + v))
    (hR₀ : Integrable (fun ω => R ω (0, 0)) μ)
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hTail : ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω (0, 0)|}).toReal ≤ C * Real.exp (-c * r))
    (h : ℤ × ℤ → Ω → ℝ) (φ : ℤ × ℤ → Ω → ℝ)
    (hdecode : ∀ z ω, h z ω = φ z ω + R ω z)
    (a b : ℝ) (hφplane : HasUniformPhysicalPlane μ φ a b) :
    (∀ p : ℝ, 0 < p → Integrable (fun ω => |R ω (0, 0)| ^ p) μ) ∧
    (∀ i : Fin 2,
      (∫ ω, displacementGradient R i ω ∂μ = 0) ∧
      (∫ ω, heightGradient h i ω ∂μ = ∫ ω, heightGradient φ i ω ∂μ)) ∧
    HasLogarithmicPhysicalDisplacement μ R ∧ HasUniformPhysicalPlane μ h a b
```

- Stationary common rerooting and displacement: `A`, `R`, `hR`, `hcov`, and `hR₀`.
- Exponential tail: `C`, `c`, `hC`, `hc`, and `hTail`.
- Reconstructed/reference heights and their pointwise decomposition: `h`, `φ`, and `hdecode`.
- Reference plane: `a`, `b`, and `hφplane`.
- All positive moments, zero mean displacement increments and unchanged mean gradients, the
  almost-sure logarithmic bound, and preservation of the limiting plane: the four conclusion
  clauses.

Source clauses: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

theorem physical_reconstruction_tail_plane_control
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction Ω μ)
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (hcov : ∀ v ω z, R (A.shift v ω) z = R ω (z + v))
    (hR₀ : Integrable (fun ω => R ω (0, 0)) μ)
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hTail : ∀ r : ℝ, 0 ≤ r →
      (μ {ω | r ≤ |R ω (0, 0)|}).toReal ≤ C * Real.exp (-c * r))
    (h : ℤ × ℤ → Ω → ℝ) (φ : ℤ × ℤ → Ω → ℝ)
    (hdecode : ∀ z ω, h z ω = φ z ω + R ω z)
    (a b : ℝ) (hφplane : HasUniformPhysicalPlane μ φ a b) :
    (∀ p : ℝ, 0 < p → Integrable (fun ω => |R ω (0, 0)| ^ p) μ) ∧
    (∀ i : Fin 2,
      (∫ ω, displacementGradient R i ω ∂μ = 0) ∧
      (∫ ω, heightGradient h i ω ∂μ = ∫ ω, heightGradient φ i ω ∂μ)) ∧
    HasLogarithmicPhysicalDisplacement μ R ∧ HasUniformPhysicalPlane μ h a b := by
  have hmean := physical_reconstruction_stationary_displacement
    A R hR hcov hR₀ h φ hdecode
  have hlog := physical_reconstruction_logarithmic_displacement_of_exponential_tail
    A R hR hcov C c (4 / c) hC hc
    (by
      have h34 : (3 : ℝ) < 4 := by norm_num
      exact div_lt_div_of_pos_right h34 hc)
    hTail
  refine ⟨?_, hmean.2, hlog, ?_⟩
  · intro p hp
    exact physical_reconstruction_exponential_tail_moments R hR C c hC hc hTail p hp
  · exact physical_reconstruction_plane_transfer_of_logarithmic_displacement
      R φ h a b hdecode hlog hφplane

end TiltedIsing.Impl.Transfer

end
