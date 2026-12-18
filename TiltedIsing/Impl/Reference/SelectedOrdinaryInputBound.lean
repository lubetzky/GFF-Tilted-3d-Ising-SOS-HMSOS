-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.SelectedOrdinaryScaledOrders
public import TiltedIsing.Impl.Reference.C3QuarticPreparedSelectedShell
import TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedJet
import TiltedIsing.Impl.Reference.SelectedOrdinaryLowModes
import TiltedIsing.Impl.Reference.C3QuarticRestartVolume
import all TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Induction invariant for the prepared native ordinary input -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The R0 increment bound on the actual normalized native quartic, on
one complex disc for the entire selected chart family (§5.7.1 [`sec:sharp-source-flow`]). -/
@[expose] def Packet7R0QuarticIncrementRate {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) : Prop :=
  ∃ d B : ℝ, 0 < d ∧ 0 ≤ B ∧
    ∀ i (j : ℕ) (g : ℂ), ‖g‖ < d →
      ‖packet7C3ComplexQuartic (D i) (j+1) g - packet7C3ComplexQuartic (D i) j g‖ ≤
        B * ‖g‖ * ((2 : ℝ) ^ (-(1 / 2 : ℝ)))^j

/-- The increment conjunct of the selected R0 export supplies the R1
premise on the same disc. -/
theorem packet7R0QuarticIncrementRate_of_ball
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {R : ℝ} (hR : 0 < R)
    (hRate : ∃ B : ℝ, ∀ i (j : ℕ), ∀ g ∈ Metric.ball (0 : ℂ) R,
      ‖packet7C3ComplexQuartic (D i) (j+1) g - packet7C3ComplexQuartic (D i) j g‖ ≤
        B * ‖g‖ * (2 : ℝ) ^ (-(j : ℝ) / 2)) :
    Packet7R0QuarticIncrementRate D := by
  obtain ⟨B, hB⟩ := hRate
  refine ⟨R, max B 0, hR, le_max_right _ _, ?_⟩
  intro i j g hg
  have hExponent : ((2 : ℝ) ^ (-(1 / 2 : ℝ)))^j = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hExponent]
  have hg' : g ∈ Metric.ball (0 : ℂ) R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hg
  exact (hB i j g hg').trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (by positivity))

/-- On the receiving modes the prepared ordinary input consists of the
actual normalized local quartic and a signed positive-field remainder.
The mass cap is for the Taylor-subtracted degrees two and four and the
full degrees six and higher. The plane coefficients are limits of the
finite-period coefficients. The ratio and the UV and earlier-shell
vacuum guards refer to the same native run (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.7.1 [`sec:sharp-source-flow`]). -/
@[expose] def SelectedOrdinaryInputBound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d κ ρ A : ℝ) (j : ℕ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    let r := ((2 : ℝ)^j)⁻¹
    let q := packet7C3ComplexQuartic D j g
    ‖nativeStepRatio D g j‖ ≤ 1/2 ∧
    ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 ∧
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0)) ∧
    ∃ (I : Type) (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
      (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (e : I → ℝ≥0∞),
      (∀ l, 0 < f l ∧ Even (f l)) ∧
      (∀ L l, IsFiniteMeasure (U L l).variation) ∧
      (∀ l, IsFiniteMeasure (V l).variation) ∧
      (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
      (∑' l, e l) ≤ ENNReal.ofReal (A * ‖g‖) ∧
      ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
        letI : Fact (0 < t*L) := ⟨hT⟩
        letI : Fact (0 < r*(t*L)) := ⟨mul_pos (by dsimp [r]; positivity) hT⟩
        (∀ l, ENNReal.ofReal (ρ^(f l) * (Real.sqrt r)^(f l) / r^2) *
          (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun k => r • x k)
            ∂(U L l).variation) ≤ e l) ∧
        ∃ J : Alg (irDim c L),
          nativeReceivingLowModeProjection c L j (q • localQuartic c L + J) =
            nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) ∧
          let Y l := nativeCenteredPairedWord c L (t*L) a (β l) (U L l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J))

/-- The signed remainder on the receiving mask is the field-rescaled
difference with the full limiting local polynomial. -/
theorem selectedOrdinaryInput_lowModes_split_of_localValuesConverge
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      ∀ j : ℕ,
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j
        let z := nativeStepRatio D g j
        LocalValuesConverge c V → 1 + z ≠ 0 →
        ∀ L : ℝ,
          let mask := nativeReceivingLowModeProjection c L j
          mask (nativeCenteredPositionInput D g L j) =
            mask (packet7C3ComplexQuartic D j g • localQuartic c L +
              rescaleEven (1+z)⁻¹ (V L - localValuesPolynomial c L (limitLocalValues c V))) := by
  obtain ⟨d, hd, H⟩ := selectedNativePrepared_eq_quartic_add_trimmed_of_localValuesConverge P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c Q j V z hV hz L mask
  rw [← nativeOrdinaryInput_lowModes_eq_localizedKinetic D g L j]
  exact congrArg mask (H i g hg j hV hz L)

/-- The R0 rate and the initial magnitude bound give a uniform quartic
budget and summability of the increments. -/
theorem selectedOrdinaryQuartic_budget_of_incrementRate
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData}
    (hRate : Packet7R0QuarticIncrementRate D)
    {d₀ C : ℝ} (hd₀ : 0 < d₀) (hC : 0 ≤ C)
    (hInitial : ∀ i (g : ℂ), ‖g‖ < d₀ → ‖packet7C3ComplexQuartic (D i) 0 g‖ ≤ C * ‖g‖) :
    ∃ d > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ i (g : ℂ), ‖g‖ < d →
      let q (j : ℕ) := packet7C3ComplexQuartic (D i) j g
      Summable (fun j => ‖q (j+1) - q j‖) ∧
      (∑' j, ‖q (j+1) - q j‖) ≤ M * ‖g‖ ∧
      (∀ j, ‖q j‖ ≤ M * ‖g‖) := by
  obtain ⟨d, B, hd, hB, hInc⟩ := hRate
  let a : ℝ := 2 ^ (-(1 / 2 : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let M := C + B * (1-a)⁻¹
  have hM : 0 ≤ M := add_nonneg hC (mul_nonneg hB (inv_nonneg.mpr (sub_nonneg.mpr ha'.le)))
  refine ⟨min d d₀, lt_min hd hd₀, M, hM, ?_⟩
  intro i g hg q
  have hbound (j : ℕ) : ‖q (j+1) - q j‖ ≤ (B * ‖g‖) * a^j :=
    hInc i j g (hg.trans_le (min_le_left _ _))
  have hs := (summable_geometric_of_lt_one ha ha').mul_left (B * ‖g‖)
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hs
  have htotal : C * ‖g‖ + (∑' k, (B * ‖g‖) * a^k) = M * ‖g‖ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one ha ha']
    dsimp [M]
    ring
  refine ⟨hsum, ?_, ?_⟩
  · calc
      _ ≤ ∑' k, (B * ‖g‖) * a^k := hsum.tsum_le_tsum hbound hs
      _ ≤ C * ‖g‖ + ∑' k, (B * ‖g‖) * a^k :=
        le_add_of_nonneg_left (mul_nonneg hC (norm_nonneg _))
      _ = M * ‖g‖ := htotal
  intro j
  have htel : q j = q 0 + ∑ k ∈ Finset.range j, (q (k+1) - q k) := by
    rw [Finset.sum_range_sub]
    ring
  calc
    ‖q j‖ ≤ ‖q 0‖ + ∑ k ∈ Finset.range j, ‖q (k+1) - q k‖ := by
      conv_lhs => rw [htel]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ C * ‖g‖ + ∑ k ∈ Finset.range j, (B * ‖g‖) * a^k :=
      add_le_add (hInitial i g (hg.trans_le (min_le_right _ _)))
        (Finset.sum_le_sum fun k _ => hbound k)
    _ ≤ C * ‖g‖ + ∑' k, (B * ‖g‖) * a^k :=
      add_le_add_right (hs.sum_le_tsum _ fun k _ => by positivity) _
    _ = M * ‖g‖ := htotal

/-- The compact-width restart controls the initial quartic on the same
selected member. R0's rate then gives one uniform running quartic budget. -/
theorem selectedOrdinaryRunningQuartic_budget_of_incrementRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P)) :
    ∃ d > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let q (j : ℕ) := packet7C3ComplexQuartic (packet7C3SelectedChart P i) j g
        Summable (fun j => ‖q (j+1) - q j‖) ∧
        (∑' j, ‖q (j+1) - q j‖) ≤ M * ‖g‖ ∧
        (∀ j, ‖q j‖ ≤ M * ‖g‖) := by
  let K := Set.Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Set.Ioi 0 := fun _ hw => (div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  obtain ⟨d₀,C,hd₀,hC,H⟩ :=
    packet7C3ComplexQuartic_zeroStop_on_compact K isCompact_Icc hpos (s.val^2) (pow_pos s.property 2)
  refine selectedOrdinaryQuartic_budget_of_incrementRate hRate hd₀ hC fun i g hg => ?_
  exact (H (packet7C3SelectedChart P i) (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    (selected_discriminant_ge P i)).2.2 g (by simpa only [Metric.mem_ball, dist_zero_right] using hg)

/-- A one-time disc shrink absorbs the trimmed nonlinear tail with the
local quartic included in its input budget. `K` is the tail constant
in the remainder norm after localization. -/
theorem selectedOrdinarySplitMass_cap_le
    {c K A Q d x M : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hx : 0 ≤ x) (hxd : x ≤ d) (hM : 0 ≤ M) (hcap : M ≤ A*x)
    (hdisc : K*(A+Q)^2*d ≤ (1-c)*A) :
    c*M + K*(M+Q*x)^2 ≤ A*x := by
  have hsum : M + Q*x ≤ (A+Q)*x := by linarith
  have hsq := pow_le_pow_left₀ (add_nonneg hM (mul_nonneg hQ hx)) hsum 2
  have hsmall : K*(A+Q)^2*x ≤ (1-c)*A :=
    (mul_le_mul_of_nonneg_left hxd (by positivity)).trans hdisc
  calc
    _ ≤ c*(A*x) + K*((A+Q)*x)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hcap hc)
        (mul_le_mul_of_nonneg_left hsq hK)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsmall hx]

/-- Once the projected step has a strict unary bound and a uniform tail
constant, a single disc satisfies the remainder, connected-order and
kinetic smallness inequalities. Here `Q` includes the weighted contact
contribution of the running quartic, and `θ` can bound both order constants. -/
theorem selectedOrdinarySplitMass_disc
    {d₀ c K θ A Q : ℝ} (hd₀ : 0 < d₀) (hc : 0 ≤ c) (hc' : c < 1)
    (hK : 0 ≤ K) (hθ : 0 < θ) (hA : 0 < A) (hQ : 0 ≤ Q) :
    ∃ d > (0 : ℝ), d ≤ d₀ ∧
      ∀ x M : ℝ, 0 ≤ x → x ≤ d → 0 ≤ M → M ≤ A*x →
        c*M + K*(M+Q*x)^2 ≤ A*x ∧
        θ*(M+Q*x) ≤ 1/2 ∧ 2*(M+Q*x) ≤ 1/17 := by
  have hB : 0 < A+Q := add_pos_of_pos_of_nonneg hA hQ
  have htail : 0 < (K+1)*(A+Q)^2 := by positivity
  let d := min d₀ (min (((1-c)*A)/((K+1)*(A+Q)^2))
    (min (1/(2*θ*(A+Q))) (1/(34*(A+Q)))))
  refine ⟨d, lt_min hd₀ (lt_min (div_pos (by positivity) htail)
    (lt_min (by positivity) (by positivity))), min_le_left _ _, ?_⟩
  intro x M hx hxd hM hcap
  have htailDisc : d ≤ ((1-c)*A)/((K+1)*(A+Q)^2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have horderDisc : d ≤ 1/(2*θ*(A+Q)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hkineticDisc : d ≤ 1/(34*(A+Q)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htailSmall := (le_div_iff₀ htail).mp htailDisc
  have horderSmall := (le_div_iff₀ (by positivity : 0 < 2*θ*(A+Q))).mp (hxd.trans horderDisc)
  have hkineticSmall := (le_div_iff₀ (by positivity : 0 < 34*(A+Q))).mp (hxd.trans hkineticDisc)
  have hfull : M+Q*x ≤ (A+Q)*x := by linarith
  refine ⟨selectedOrdinarySplitMass_cap_le hc hK hQ hx hxd hM hcap ?_, ?_, ?_⟩
  · calc
      K*(A+Q)^2*d ≤ (K+1)*(A+Q)^2*d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (A+Q))) (hx.trans hxd)
      _ ≤ (1-c)*A := by linarith only [htailSmall]
  · nlinarith only [horderSmall, mul_le_mul_of_nonneg_left hfull hθ.le]
  · nlinarith only [hkineticSmall, mul_le_mul_of_nonneg_left hfull (by norm_num : (0 : ℝ) ≤ 2)]

/-- Halving the spatial radius alone supplies no strict uniform
contraction of the ordinary variation weight for a subtracted pair of
atoms. The two summands count the contact and the separated position. -/
theorem selectedOrdinarySubtractedAtom_not_spatialContraction
    (κ c : ℝ) (hc : c < 1) :
    ∃ x : ℝ, 0 < x ∧
      c * (1 + referenceUV_steinerEdgeWeight κ x 0) <
        1 + referenceUV_steinerEdgeWeight κ (x/2) 0 := by
  let w (x : ℝ) := referenceUV_steinerEdgeWeight κ x 0
  have hw : Continuous w := by
    unfold w referenceUV_steinerEdgeWeight
    fun_prop
  have h0 : w 0 = 1 := by simp [w, referenceUV_steinerEdgeWeight]
  have hl : Continuous (fun x => c * (1 + w x)) :=
    continuous_const.mul (continuous_const.add hw)
  have hr : Continuous (fun x => 1 + w (x/2)) :=
    continuous_const.add (hw.comp (continuous_id.div_const 2))
  have h : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), c * (1 + w x) < 1 + w (x/2) :=
    hl.continuousAt.eventually_lt hr.continuousAt (by simp only [zero_div, h0]; linarith)
  have hp : ∀ᶠ x : ℝ in 𝓝[Set.Ioi 0] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have he := hp.and (h.filter_mono nhdsWithin_le_nhds)
  exact he.exists

/-- At any fixed nonzero coupling, the same-degree variation envelope of
a contact and a displaced atom leaves insufficient room for the quadratic
tail at large depth. The displacement is fixed in physical units; the
ratio is the mass at radius `2⁻¹` times the incoming radius divided by the
incoming mass. The formula gives the carry the unit field factor. -/
theorem selectedOrdinarySubtractedAtom_tail_exceeds_cap
    (κ u : ℝ) {K A Q x : ℝ} (hK : 0 < K) (hA : 0 < A)
    (hQ : 0 ≤ Q) (hx : 0 < x) :
    ∀ᶠ j : ℕ in atTop,
      let v := u * (1/2 : ℝ)^j
      let w (y : ℝ) := referenceUV_steinerEdgeWeight κ y 0
      A*x < ((1+w (v/2))/(1+w v))*(A*x) + K*((A+Q)*x)^2 := by
  let w (y : ℝ) := referenceUV_steinerEdgeWeight κ y 0
  have hw : Continuous w := by
    unfold w referenceUV_steinerEdgeWeight
    fun_prop
  have h0 : w 0 = 1 := by simp [w, referenceUV_steinerEdgeWeight]
  have hnum : Continuous (fun v => 1 + w (v/2)) :=
    continuous_const.add (hw.comp (continuous_id.div_const 2))
  have hden : Continuous (fun v => 1 + w v) := continuous_const.add hw
  have hquot : ContinuousAt (fun v => (1+w (v/2))/(1+w v)) (0 : ℝ) :=
    hnum.continuousAt.div hden.continuousAt (by simp [h0])
  have hcont : ContinuousAt
      (fun v => ((1+w (v/2))/(1+w v))*(A*x) + K*((A+Q)*x)^2) (0 : ℝ) :=
    (hquot.mul continuousAt_const).add continuousAt_const
  have htail : 0 < K*((A+Q)*x)^2 := by positivity
  have hstrict : A*x < ((1+w ((0 : ℝ)/2))/(1+w 0))*(A*x) + K*((A+Q)*x)^2 := by
    simp only [zero_div, h0]
    norm_num
    exact htail
  have he := continuousAt_const.eventually_lt hcont hstrict
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  have hv : Tendsto (fun j : ℕ => u*(1/2 : ℝ)^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hp
  exact hv.eventually he

/-- One disc suffices to absorb the nonlinear tail alongside a quarter
contraction on a contracting part of the incoming mass. -/
theorem selectedOrdinaryContractingMass_le
    {θ A d x M : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hxdisc : x < d) (hdisc : d ≤ (32 * θ * A)⁻¹)
    (hM : 0 ≤ M) (hbound : M ≤ A*x) :
    M/4 + 8*θ*M^2 ≤ M/2 := by
  have hscale : 0 < 32 * θ * A := by positivity
  have h := hxdisc.le.trans hdisc
  rw [← one_div, le_div_iff₀ hscale] at h
  have hsmall : 32 * θ * M ≤ 1 := calc
    _ ≤ 32 * θ * (A*x) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = x * (32 * θ * A) := by ring
    _ ≤ 1 := h
  nlinarith only [mul_le_mul_of_nonneg_right hsmall hM]

/-- The scalar bound obtained by summing an undamped marginal carry and
the quadratic tail does not close a positive mass cap, even at arbitrarily
small nonzero coupling. This tests the bounds used in the estimate,
independently of the signs of the actual quartic increment. -/
theorem selectedOrdinaryUncontractedMass_cap_lt
    {θ A d : ℝ} (hθ : 0 < θ) (hA : 0 < A) (hd : 0 < d) :
    ∃ x : ℝ, 0 < x ∧ x < d ∧ θ * (A*x) ≤ 1/2 ∧
      A*x < A*x + 8*θ*(A*x)^2 := by
  let x := min (d/2) (4*θ*A)⁻¹
  have hx : 0 < x := lt_min (by positivity) (by positivity)
  have hsmall : θ * (A*x) ≤ 1/2 := by
    have h : x ≤ (4*θ*A)⁻¹ := min_le_right _ _
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 4*θ*A)] at h
    nlinarith only [h]
  exact ⟨x, hx, (min_le_left _ _).trans_lt (by linarith), hsmall,
    lt_add_of_pos_right _ (by positivity)⟩

end TiltedIsing.Impl.Reference.Packet7R1
