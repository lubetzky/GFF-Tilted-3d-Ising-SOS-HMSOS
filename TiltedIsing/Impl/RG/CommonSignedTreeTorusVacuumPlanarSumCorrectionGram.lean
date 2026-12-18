-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalControl
import TiltedIsing.Impl.RG.InfraredCovarianceGram
import Mathlib.Tactic

/-! # Gram vectors for the absorbed local addition to the fast line -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Lozenge Weak51
open scoped InnerProductSpace ComplexConjugate ENNReal

/-- A single local correction has the original site phases and the
normalized Fourier mass as its squared Gram norm. The phase change keeps
the same lattice coordinate reflection used by the bare vacuum rows. -/
theorem vacuumPlanar_localCorrection_gram
    (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (hg : Integrable g (volume.prod volume)) :
    ∃ A B : HexCoord → Lp ℂ 2 (volume.prod volume : Measure (ℝ × ℝ)),
      (∀ x y,
        Complex.exp (Complex.I * (momentumPairing p ((x-y).1, (x-y).2) : ℂ)) *
          shellInverseFourierInterpolation g ((x-y).1, (x-y).2) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 = ((2 * Real.pi) ^ 2)⁻¹ * ∫ q, ‖g q‖ ∂(volume.prod volume)) ∧
      (∀ y, ‖B y‖ ^ 2 = ((2 * Real.pi) ^ 2)⁻¹ * ∫ q, ‖g q‖ ∂(volume.prod volume)) := by
  obtain ⟨L,R,hinner,hL,hR⟩ := infraredGram_representation hg
  let coord (x : HexCoord) : ℝ × ℝ := (x.1, x.2)
  let phase (x : HexCoord) := Complex.exp (Complex.I * (momentumPairing p (-(coord x)) : ℂ))
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hnorm (x : HexCoord) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hcoord (x y : HexCoord) : coord (x-y) = coord x - coord y := by
    ext <;> simp [coord]
  have hphase (x y : HexCoord) : conj (phase x) * phase y =
      Complex.exp (Complex.I * (momentumPairing p (coord (x-y)) : ℂ)) := by
    unfold phase
    rw [← Complex.exp_conj, ← Complex.exp_add, hcoord]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, momentumPairing,
      Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  refine ⟨fun x => ((c : ℂ) * phase x) • L (coord x),
    fun y => ((c : ℂ) * phase y) • R (coord y), ?_, ?_, ?_⟩
  · intro x y
    rw [inner_smul_left, inner_smul_right, ← hinner, shellInverseFourierInterpolation]
    simp only [map_mul, Complex.conj_ofReal, Complex.real_smul]
    change _ * (((((2 * Real.pi) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ q, g q * Complex.exp (Complex.I * (momentumPairing q (coord (x-y)) : ℂ))
        ∂(volume.prod volume)) = _
    rw [hcoord, ← hphase]
    rw [show (((((2 * Real.pi) ^ 2)⁻¹ : ℝ) : ℂ)) = (c : ℂ) * (c : ℂ) by
      rw [← Complex.ofReal_mul, ← pow_two]; simp only [c, inv_pow]]
    ring
  · intro x
    rw [norm_smul, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_pow, hL]
    simp only [c, inv_pow]
  · intro y
    rw [norm_smul, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_pow, hR]
    simp only [c, inv_pow]

/-- The absorbed addition has Fourier mass of order the outer scale.
The bound uses its height `16/s` and a square of side `4 * I * s`.
It holds at both cutoffs, with the same chart constants. -/
theorem vacuumPlanar_localCorrection_mass_le_of_chartBounds
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hsP : P.s0 = O.shell.dStar)
    (hparam : physicalChartParameterNorm P.y ≤ O.shell.dStar.val)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j w : Fin 2) :
    let g := physicalTorusUVLocalCorrection P O j w
    Integrable g (volume.prod volume) ∧
      (∫ q, ‖g q‖ ∂(volume.prod volume)) ≤ 256 * I ^ 2 * O.shell.dStar.val := by
  intro g
  let s := O.shell.dStar.val
  let R := 2 * I * s
  have hs : 0 < s := O.shell.dStar.property
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨hcont, hsupp, hpt, _⟩ := physicalTorusUVLocalCorrection_control_of_chartBounds
    P O hsP hparam I E hI hE hmap hderiv hcapD hcapJ j w
  let Q : Set (ℝ × ℝ) := Metric.closedBall 0 R
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hsupport : Function.support g ⊆ Q := by
    intro q hq
    have hq' := (hsupp hq).2
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ := O.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ I * (2 * s) :=
        mul_le_mul hmap ((momentumProductNorm_le (O.A q)).trans hq') (norm_nonneg _) hI.le
      _ = R := by unfold R; ring
  have hgi : Integrable g (volume.prod volume) := hcont.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hQ (fun _ hq => Function.notMem_support.mp (fun hh => hq (hsupport hh))))
  refine ⟨hgi, ?_⟩
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have hrect : Q = Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    change Metric.closedBall ((0 : ℝ), (0 : ℝ)) R = _
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc, zero_sub, zero_add]
  have hμ : μ Q = ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * R) := by
    rw [hrect, Measure.prod_prod, Real.volume_Icc, show R - -R = 2 * R by ring]
  have hfinite : μ Q < ⊤ := by rw [hμ]; finiteness
  have hconst : Integrable (Q.indicator fun _ => 16 / s) μ := by
    rw [integrable_indicator_iff hQ.measurableSet]
    exact integrableOn_const hfinite.ne
  calc
    _ ≤ ∫ q, (Q.indicator fun _ => 16 / s) q ∂μ := by
      apply integral_mono hgi.norm hconst
      intro q
      by_cases hq : q ∈ Q
      · simpa only [Set.indicator_of_mem hq] using hpt q
      · change ‖g q‖ ≤ _
        rw [Set.indicator_of_notMem hq, Function.notMem_support.mp (fun h => hq (hsupport h)), norm_zero]
    _ = _ := by
      rw [integral_indicator_const _ hQ.measurableSet, Measure.real, hμ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * R)]
      unfold R
      rw [smul_eq_mul]
      field_simp [hs.ne']
      <;> ring

end TiltedIsing.Impl.RG.Packet3

