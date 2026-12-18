-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagRows
public import TiltedIsing.Impl.Reference.ContinuumSourceProbeLimit
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Finite native projection of a signed planar bilinear -/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Sample the zero-transfer bilinear in the native carrier, with the
same divisor that converts a local unit into the incoming fields.
The two signed phases act on positions relative to the source
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
@[expose] noncomputable def nativeReceivingBilinear
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) : Alg (irDim (packet7InitialRadius D) L) :=
  let c := packet7InitialRadius D
  nativeDivisor D g j • (((L : ℂ) ^ 2)⁻¹ • ∑ n ∈ irModes c L,
    (∫ᵛ x, sourceBilinearPhase (adaptedMode L n) (adaptedMode L n) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) • (phiMode c L true n w * phiMode c L false n w))

private theorem nativeSourceProbe_bilinear_modes (c : ℝ) {L : ℝ} (hL : 0 < L)
    (w : ℤˣ) {a : ℤ × ℤ} (ha : a ∈ irModes c L) (f : ℤ × ℤ → ℂ) :
    nativeSourceProbe c L a w w (((L : ℂ) ^ 2)⁻¹ • ∑ n ∈ irModes c L,
      f n • (phiMode c L true n w * phiMode c L false n w)) = f a := by
  classical
  let F := nativeSourceProbe c L a w w
  have hmon (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
      F (phiMode c L true n w * phiMode c L false n w) =
        (L : ℂ) ^ 2 * if n = a then 1 else 0 := by
    dsimp only [F]
    rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel, dite_eq_left ha,
      phiMode, phiMode, dite_eq_left hn, dite_eq_left hn, pairCoeff_phi_pair]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, Subtype.mk.injEq, and_true]
  change F _ = _
  simp only [map_smul, map_sum, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [hmon a ha, ite_eq_left rfl, mul_one]
    have hL₀ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp
  · intro n hn hna
    rw [hmon n hn, ite_eq_right hna, mul_zero, mul_zero]
  · exact fun H => (H ha).elim

private theorem adaptedMode_zero_pair (L : ℝ) :
    adaptedMode L (0, 0) = (Real.pi / L, Real.pi / L) := by
  ext <;> simp [adaptedMode] <;> ring

/-- The actual outgoing finite probe evaluates the signed phase at the
native lowest mode. That mode has momentum `(π/L, π/L)` and its phase
is kept until the large-period limit (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem nativeOutgoingProbe_nativeReceivingBilinear
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) :
    let p := adaptedMode L (0, 0)
    nativeOutgoingProbe D g w L j (nativeReceivingBilinear D g w L j μ) =
      ∫ᵛ x, sourceBilinearPhase p p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro p
  unfold nativeReceivingBilinear nativeOutgoingProbe
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    nativeSourceProbe_bilinear_modes _ hL _ hn, ← mul_assoc, inv_mul_cancel₀ hdiv, one_mul]

private theorem sourceBilinearPhase_integrable (p : ℝ × ℝ)
    (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) [IsFiniteMeasure μ.variation] :
    μ.Integrable (sourceBilinearPhase p p) := by
  have hm : Continuous (sourceBilinearPhase p p) := by unfold sourceBilinearPhase momentumPairing; fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  exact (Complex.norm_exp_I_mul_ofReal _).le

/-- A finite-period subtraction removes the mass tested at the lowest
native momentum. It is implemented by a contact measure with that signed
coefficient and is exactly the local unit subtraction in the receiving
recursion (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem nativeReceivingBilinear_sub_contact
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) [IsFiniteMeasure μ.variation] (a : ℂ) :
    nativeReceivingBilinear D g w L j (μ - VectorMeasure.dirac 0 a) =
      nativeReceivingBilinear D g w L j μ - a • nativeSourceUnit D g w L j := by
  classical
  have hphase (p : ℝ × ℝ) :
      (∫ᵛ x, sourceBilinearPhase p p x
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ - VectorMeasure.dirac 0 a]) =
      (∫ᵛ x, sourceBilinearPhase p p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) - a := by
    have hdirac : (VectorMeasure.dirac 0 a).Integrable (sourceBilinearPhase p p) := by
      change Integrable _ (VectorMeasure.dirac 0 a).variation
      rw [VectorMeasure.variation_dirac]
      exact (integrable_dirac (a := 0) (f := sourceBilinearPhase p p) enorm_lt_top).smul_measure enorm_ne_top
    rw [VectorMeasure.integral_sub_vectorMeasure (sourceBilinearPhase_integrable p μ) hdirac,
      VectorMeasure.integral_dirac]
    simp [sourceBilinearPhase, momentumPairing]
  unfold nativeReceivingBilinear nativeSourceUnit localQuadratic
  simp only [hphase, sub_smul, Finset.sum_sub_distrib, mul_zero, add_zero, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_sub]
  congr 1
  simp only [smul_comm a, Finset.smul_sum]

/-- The continuum-centered bilinear has a finite probe of size at most
`2 * (π / L) * M`, where `M` bounds its spatial first moment before
contact subtraction (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem norm_nativeOutgoingProbe_centeredBilinear_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ)
    [IsFiniteMeasure μ.variation] {M : ℝ} (hM : 0 ≤ M)
    (hmoment : (∫⁻ x, ENNReal.ofReal (‖x.1‖ + ‖x.2‖) ∂μ.variation) ≤ ENNReal.ofReal M) :
    ‖nativeOutgoingProbe D g w L j (nativeReceivingBilinear D g w L j (centeredSourceMeasure μ 0))‖ ≤
      2 * (Real.pi / L) * M := by
  rw [nativeOutgoingProbe_nativeReceivingBilinear D g w hL j hn hdiv]
  have hp : ‖adaptedMode L (0, 0)‖ ≤ Real.pi / L := by
    simp [adaptedMode_zero_pair, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hL]
  exact norm_centeredSourceMeasure_bilinearPhase_le μ hM _ _ hp hp hmoment

/-- On the same diagonal bilinear, variation convergence and the planar
first moment identify the actual native probe limit with the signed
contact mass. The field divisor cancels once in the probe. -/
theorem tendsto_nativeOutgoingProbe_nativeReceivingBilinear
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hdiv : nativeDivisor D g j ≠ 0)
    {μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ} [IsFiniteMeasure μ.variation]
    (μL : ℝ → VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ)
    [∀ L, IsFiniteMeasure (μL L).variation]
    (hμL : Tendsto (fun L => (μL L - μ).variation Set.univ) atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : (∫⁻ x, ENNReal.ofReal (‖x.1‖ + ‖x.2‖) ∂μ.variation) ≤ ENNReal.ofReal M) :
    Tendsto (fun L => nativeOutgoingProbe D g w L j (nativeReceivingBilinear D g w L j (μL L)))
      atTop (𝓝 (μ Set.univ)) := by
  let p (L : ℝ) := adaptedMode L (0, 0)
  have hd : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hp : Tendsto p atTop (𝓝 0) := by
    change Tendsto p atTop (𝓝 ((0 : ℝ), (0 : ℝ)))
    simpa only [p, adaptedMode_zero_pair] using hd.prodMk_nhds hd
  apply (tendsto_sourceBilinearPhase_pair_at_zero μL hμL hM hmoment hp hp).congr'
  filter_upwards [eventually_zeroMode_mem D, eventually_gt_atTop (0 : ℝ)] with L hn hL
  exact (nativeOutgoingProbe_nativeReceivingBilinear D g w hL j hn hdiv (μL L)).symm

/-- Finite contact subtraction converges in variation to continuum
contact subtraction on the same bilinear. The finite coefficient is the
actual outgoing probe at the lowest antiperiodic momentum. -/
theorem tendsto_nativeReceivingBilinear_trim_variation
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hdiv : nativeDivisor D g j ≠ 0)
    {μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ} [IsFiniteMeasure μ.variation]
    (μL : ℝ → VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ)
    [∀ L, IsFiniteMeasure (μL L).variation]
    (hμL : Tendsto (fun L => (μL L - μ).variation Set.univ) atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M)
    (hmoment : (∫⁻ x, ENNReal.ofReal (‖x.1‖ + ‖x.2‖) ∂μ.variation) ≤ ENNReal.ofReal M) :
    let a L := nativeOutgoingProbe D g w L j (nativeReceivingBilinear D g w L j (μL L))
    Tendsto (fun L => ((μL L - VectorMeasure.dirac 0 (a L)) -
      centeredSourceMeasure μ 0).variation Set.univ) atTop (𝓝 0) := by
  intro a
  have ha : Tendsto a atTop (𝓝 (μ Set.univ)) :=
    tendsto_nativeOutgoingProbe_nativeReceivingBilinear D g w j hdiv μL hμL hM hmoment
  have hsmall : Tendsto (fun L => (μL L - μ).variation Set.univ + ‖a L - μ Set.univ‖ₑ)
      atTop (𝓝 0) := by
    simpa only [sub_self, enorm_zero, add_zero] using
      (hμL.add ((ha.sub (tendsto_const_nhds (x := μ Set.univ))).enorm))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
    (fun _ => zero_le) (fun L => ?_)
  have hdirac : VectorMeasure.dirac 0 (a L) - VectorMeasure.dirac 0 (μ Set.univ) =
      (VectorMeasure.dirac 0 (a L - μ Set.univ) : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) := by
    ext E hE : 1
    by_cases h : (0 : (ℝ × ℝ) × (ℝ × ℝ)) ∈ E <;> simp [hE, h]
  rw [centeredSourceMeasure, sub_sub_sub_comm, hdirac]
  calc
    _ ≤ ((μL L - μ).variation + (VectorMeasure.dirac (0 : (ℝ × ℝ) × (ℝ × ℝ))
      (a L - μ Set.univ)).variation) Set.univ :=
      Measure.le_iff.mp VectorMeasure.variation_sub_le Set.univ MeasurableSet.univ
    _ = _ := by simp [VectorMeasure.variation_dirac]

end TiltedIsing.Impl.Reference.Packet7R1
