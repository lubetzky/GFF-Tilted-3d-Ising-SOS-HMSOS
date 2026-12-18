-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroMeasureLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroPencil
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedSingle
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.Reference.SelectedCenteredConnectedLimit
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import all TiltedIsing.Impl.RG.O4ReferenceR1Candidate
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # The signed fixed-arity limit at the first absorbed shell -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem tendsto_tsum_of_enorm_bound {ι : Type*} (A : ℝ → ι → ℂ) (B : ι → ℝ≥0∞)
    (hB : (∑' i, B i) ≠ ⊤) (hb : ∀ᶠ L in atTop, ∀ i, ‖A L i‖ₑ ≤ B i)
    (hA : ∀ i, ∃ c, Tendsto (fun L => A L i) atTop (𝓝 c)) :
    ∃ q, Tendsto (fun L => ∑' i, A L i) atTop (𝓝 q) := by
  classical
  have hfinite (i : ι) : B i ≠ ⊤ :=
    ((ENNReal.le_tsum (f := B) i).trans_lt (lt_top_iff_ne_top.mpr hB)).ne
  have he (i : ι) : ‖(B i).toReal‖ₑ = B i := by
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfinite i)]
  have hs : (∑' i, ‖(B i).toReal‖ₑ) ≠ ⊤ := by simpa only [he] using hB
  have hsum : Summable (fun i => (B i).toReal) := by
    simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using
      (tsum_enorm_ne_top_iff_summable_norm.mp hs)
  choose c hc using hA
  refine ⟨_, tendsto_tsum_of_dominated_convergence hsum hc ?_⟩
  filter_upwards [hb] with L hL i
  simpa only [toReal_enorm] using ENNReal.toReal_mono (hfinite i) (hL i)

/-- The signed shell-zero centered pair has a plane limit in each
ordinary cumulant arity. The geometric bounds in incoming degree
and bare order allow the whole tuple sum to pass to the limit. -/
theorem selectedCenteredZeroLog_arity_limit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d κ : ℝ, 0 < d ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ), ‖g‖ < d →
      ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
      ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
      let D := packet7C3SelectedChart P i
      ∀ n : ℕ, ∃ v : ℂ, Tendsto (fun L : ℝ =>
        nativeOutgoingProbe D g w L 1 (nativeCenteredLogCoefficient D g w L 0 x τ n)) atTop (𝓝 v) := by
  classical
  obtain ⟨Γ₁, κ₁, hΓ₁, hκ₁, H₁⟩ := selectedCenteredZeroOccupiedPair_single_placements_le P
  obtain ⟨Γ₂, μ, κ₂, hΓ₂, hμ, hκ₂, H₂⟩ := selectedCenteredZeroOccupiedPair_placements_le P
  let ρ := max (1 + 4*Real.sqrt Γ₁) (1 + 4*Real.sqrt Γ₂)
  have hρ : 1 ≤ ρ := (le_add_of_nonneg_right (by positivity : 0 ≤ 4*Real.sqrt Γ₁)).trans
    (le_max_left _ _)
  obtain ⟨du,C,hdu,hC,H⟩ := selectedCenteredZeroInput_measureLimit P ρ hρ
  obtain ⟨dz,Cz,hdz,hCz,Hz⟩ := selectedNativeUV_kinetic_le P
  let κ := max κ₁ κ₂
  refine ⟨min du dz, κ, lt_min hdu hdz, hκ₁.trans_le (le_max_left _ _), ?_⟩
  intro i g w hg x τ hτ D n
  have hτmono {k : ℝ} (hk : k ≤ κ) :
      ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight k 1 x).toReal) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (centeredScaleOneWeight_mono hk x)
      (by positivity)) (norm_nonneg _)).trans hτ
  have hgU : ‖g‖ < du := hg.trans_le (min_le_left _ _)
  have hgZ : ‖g‖ < dz := hg.trans_le (min_le_right _ _)
  have hz : ‖nativeStepRatio D g 0‖ ≤ 1/2 := (Hz i g hgZ).2.1
  obtain ⟨U,V,hU,hV,hlimMeasure,hInput,hEnvelope,hTuple⟩ := H i g hgU
  letI finiteU (L : ℝ) (l : NativeCenteredZeroIndex) := hU L l
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s₀ := c/2
  let T (L : ℝ) := s₀*L
  let a : ℂ := (Real.sqrt (s₀^3 * Q.sqrtDisc) : ℂ)⁻¹
  have hs₀ : 0 < s₀ := half_pos (packet7Radius_pos D)
  have hT₀ : ∀ᶠ L : ℝ in atTop, 1 ≤ T L := (tendsto_id.const_mul_atTop hs₀).eventually_ge_atTop 1
  cases n with
  | zero =>
    refine ⟨0, tendsto_const_nhds.congr fun L => ?_⟩
    simp [nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  | succ n =>
    let I := Fin (n+1) → NativeCenteredZeroIndex
    let Cτ (L : ℝ) (l : Fin (irDim c L)) :=
      nativeReceivingCovariance D g L 0 l * (1 + τ * nativeCenteredCovarianceDirection D g w L 0 x l)
    let A (L : ℝ) (p : I) : ℂ := if hT : 0 < T L then
      letI : Fact (0 < T L) := ⟨hT⟩
      ∫ᵛ y, nativeOutgoingProbe D g w L 1
        (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (Cτ L))
          (fun j => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (nativeCenteredZeroDegree (p j))
            (fun l => packet7C3RetainedPositionProbe c L (T L) a (nativeCenteredZeroColors (p j) l)
              (y j (.inl l))))))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
          (fun j => referenceUV_restoreCoefficient (T L) (U L (p j)))]
      else 0
    have hlim (p : I) : ∃ v, Tendsto (fun L => A L p) atTop (𝓝 v) := hTuple w x τ n p
    let mass (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*‖g‖) * match l with
      | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
      | .inr _ => 1
    have hmass : (∑' l, mass l) < ⊤ :=
      (nativeCenteredZeroEnvelope_tsum_le (C*‖g‖)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))
    let E := ENNReal.ofReal (‖nativeCarry D 0 g‖ * (s₀*Q.sqrtDisc))
    let q (n : ℕ) : ℝ≥0∞ := match n with
      | 0 => 1
      | k+1 => ENNReal.ofReal (2 * (k.factorial : ℝ) / 4^(k+2) * (μ/Γ₂)^(k+1))
    have hq (n : ℕ) : q n < ⊤ := by cases n <;> simp [q]
    let B (p : I) := E * (∏ j, mass (p j)) * q n
    have hB : (∑' p, B p) ≠ ⊤ := by
      unfold B
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      rw [tsum_pi_product (fun _ : Fin (n+1) => mass), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top hmass.ne)) (hq n).ne
    have hA : ∀ᶠ L in atTop, ∀ p, ‖A L p‖ₑ ≤ B p := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, hT₀] with L hL hn hSide
      intro p
      have hT := zero_lt_one.trans_le hSide
      letI periodPositive : Fact (0 < T L) := ⟨hT⟩
      have hp : ‖adaptedMode L (0,0)‖ ≤ c :=
        (norm_le_planeNorm _).trans ((Finset.mem_filter.mp hn).2.le)
      have hEven (l : NativeCenteredZeroIndex) : Even (nativeCenteredZeroDegree l) := by
        cases l with
        | inl l => exact l.1.property.2
        | inr l => change Even 2; decide
      let f := nativeCenteredZeroDegree ∘ p
      let β (j : Fin (n+1)) := nativeCenteredZeroColors (p j)
      let U₀ (j : Fin (n+1)) := U L (p j)
      have hTerm := nativeCenteredPair_wordIntegral_le_occupied D g w L 0 x τ hn β
        (fun j => hEven (p j)) U₀
      dsimp only [A]
      rw [dite_eq_left hT]
      refine hTerm.trans ?_
      unfold B
      cases n with
      | zero =>
        refine (H₁ i g w hL x τ hz hp (hτmono (le_max_left _ _)) hn f β U₀ ρ
          (le_max_left _ _)).trans ?_
        simp only [q, mul_one]
        have hprod : (∏ j : Fin 1, mass (p j)) = mass (p 0) := Fin.prod_univ_one _
        rw [hprod]
        exact mul_le_mul' le_rfl (hEnvelope L hSide (p 0))
      | succ n =>
        refine (H₂ i g w hL x τ hz hp (hτmono (le_max_right _ _)) hn n f β U₀ ρ
          (le_max_right _ _)).trans ?_
        exact mul_le_mul' (mul_le_mul' le_rfl (Finset.prod_le_prod fun j _ =>
          hEnvelope L hSide (p j))) le_rfl
    obtain ⟨v,hv⟩ := tendsto_tsum_of_enorm_bound A B hB hA hlim
    refine ⟨_, (hv.const_mul ((↑(n+1).factorial : ℂ)⁻¹)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, hT₀] with L hL hn hSide
    have hT := zero_lt_one.trans_le hSide
    letI periodPositive : Fact (0 < T L) := ⟨hT⟩
    let z := nativeStepRatio D g 0
    let J := rescaleEven (1+z)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 z)
    obtain ⟨_,hs,hJ⟩ := hInput L hL hSide
    have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
      nativeCenteredZeroDegree c L (T L) a nativeCenteredZeroColors (U L) (Cτ L)
      (nativeOutgoingProbe D g w L 1) J (n+1) hs hJ
    have heq : HasSum (fun p : I => ((↑(n+1).factorial : ℂ)⁻¹) * A L p)
        (nativeOutgoingProbe D g w L 1 (stepLogCoefficient (Cτ L) (substitute J) (n+1))) := by
      simpa only [A, dite_eq_left hT] using hsum
    have hmesh : planeNorm (adaptedMode L (0,0)) ≤ packet7InitialRadius D / 2^0 := by
      simpa only [pow_zero, div_one] using (Finset.mem_filter.mp hn).2.le
    rw [(nativeCenteredLogCoefficient_eq_localizedKinetic D g w L 0 x τ (n+1) hmesh).2]
    rw [gmt20NativePotential]
    change ((↑(n+1).factorial : ℂ)⁻¹) * (∑' p : I, A L p) =
      nativeOutgoingProbe D g w L 1 (stepLogCoefficient (Cτ L) (substitute J) (n+1))
    rw [← heq.tsum_eq, tsum_mul_left]

end TiltedIsing.Impl.Reference.Packet7R1
