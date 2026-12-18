-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPeriodInputs
public import TiltedIsing.Impl.RG.RouteBCalibrationFiniteMarkedAtPrices
public import TiltedIsing.Impl.RG.RouteBUniformItem5ScalarExhaustion

import TiltedIsing.Impl.RG.RouteBCalibrationProductionAtPrices
import all TiltedIsing.Impl.RG.RouteBLowShell
import TiltedIsing.Impl.RG.SampledSourceMass
import TiltedIsing.Impl.RG.EdgeProfileRepresentation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SectorScale
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import Mathlib.Tactic

/-! # Low-shell period comparison at the admitted receiving prices -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open Item5PrescribedExpansion

/-- The two admitted runs give the low-shell period estimate at the prescribed
receiving weights when the reference shell limits hold on the transported
annular profiles above a common dilation floor. -/
theorem packet9RouteBLowShellBound_of_calibrationAtPrices_and_shellLimits
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    (AD : AdaptedInfraredCutoffData) {u : ℝ} {c : Fin 3 → Bool → ℂ}
    (hShellLimits : ∀ (m : ℕ), 3 ≤ m → ∀ ε R S, ∃ k₀ : ℕ+,
      ∀ (a : Fin m → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ (k : ℕ+), k₀ ≤ k →
        Packet9PlaneShellLimits (physicalNativeShellChart AD) u
          (fun i ω => packet9TransportedSourceR c (a i) k ω))
    {c₁ cΓ κ₀ rate τ b δ₀ B₀ CU : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hrate : 0 < rate)
    (hrateMax : rate ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose)
    (hτ : 0 ≤ τ) (hspace : rate + 12 * τ ≤ κ₀)
    (hGram : (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀)
    (hb : 1 ≤ b) (hB₀ : 1 ≤ B₀) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hUnit : Item5FiniteUnitBound (physicalKernelChart AD false)
      κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b (2 * b) δ₀ CU)
    (hPred : ∀ m, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
      Item5CommonPredecessorBounds (physicalKernelChart AD false)
        κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b δ₀ B₀ m E ET S ST)
    (hCal : ∀ m : ℕ, 3 ≤ m → ∀ ε R S,
      ∃ (k₀ : ℕ+) (lam Q δ : ℝ) (Y P : Item5PrescribedExpansion (physicalKernelChart AD false)),
        0 < lam ∧ 0 ≤ Q ∧
        Packet9RouteBLowShellCalibration B (physicalNativeShellChart AD) u c
          (physicalKernelChart AD false) Y P m ε R S k₀
          lam Q κ₀ (2 * b) δ₀ c₁ cΓ 1 1 1 1 δ) :
    Packet9RouteBLowShellBound B (physicalNativeShellChart AD) u c := by
  let G := physicalKernelChart AD false
  let D := physicalNativeShellChart AD
  have hValid (j : ℕ) : G.sampler.Valid G.shell (j + 1) := jetF54SamplingKernel_valid D (j + 1)
  let κ : ℝ := (rate / 12) / Real.sqrt 2
  let bTest : ℝ := b / (2 : ℝ) ^ (5 / 2 : ℝ)
  have hκpos : 0 < κ := by dsimp [κ]; positivity
  have hbTest : 0 ≤ bTest := div_nonneg (zero_le_one.trans hb) (by positivity)
  have hProduction {δ : ℝ} {j : ℕ} (Z : Item5PrescribedExpansion G) (hδ : 0 ≤ δ)
      (hδle : δ ≤ δ₀) (hZ : Z.Admissible κ₀ (2 * b) 1 1 1 1 c₁ cΓ 1 δ 0 j) :=
    physical_production_tendsto_of_calibrationPredecessors AD Z hrate hrateMax hτ hspace
      hGram hb hB₀ h₁ hΓ one_pos zero_le_one hδ hδle hdegree hZ hPred
  intro m hm ε R S
  obtain ⟨kCal, lam, Q, δ, Y, P, hlam, hQ, hcal⟩ := hCal m hm ε R S
  obtain ⟨hδ, hδle, hY, hP, hdiff, hRead⟩ := hcal
  obtain ⟨Cₘ, hCₘpos, hFinite⟩ := finiteMarkedBounds_of_calibrationPredecessors
    G hValid h₁ hΓ hrate hτ hspace hGram hb hB₀ hdegree hUnit hPred m (by omega)
  have hCₘ := hCₘpos.le
  obtain ⟨Cprof, hCprof, Hprof⟩ := packet9LatticeProfiles_sampledMass_and_pointwise (m := m) ε R S
  let r := decay (1/4)
  let t := decay (1/32)
  have hr : 0 < r := decay_pos _
  have ht : 0 < t := decay_pos _
  have hrt : r < t := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let H₀ := (2 : ℝ) ^ ((m : ℝ) - 2) * (Cₘ * Q * (1 + (1 - r / t)⁻¹))
  have hH₀ : 0 ≤ H₀ := by
    have := sub_nonneg.mpr ((div_lt_one ht).mpr hrt).le
    dsimp [H₀]
    positivity
  let v : ℝ := (lam ^ m)⁻¹
  have hv : 0 ≤ v := by dsimp [v]; positivity
  let C : ℝ := m.factorial * v * Cprof ^ m * H₀
  obtain ⟨kRef, href⟩ := hShellLimits m hm ε R S
  refine ⟨max kCal kRef, C, by dsimp [C]; positivity, ?_⟩
  intro a ha k hk K A Jp X J _ _ j _ η hη
  obtain ⟨hkCal, hkRef⟩ := max_le_iff.mp hk
  have hread := hRead a ha k hkCal
  have hlimits : Packet9PlaneShellLimits (physicalNativeShellChart AD) u Jp :=
    href a ha k hkRef
  have hscale (n : ℕ) : 0 < infraredScale D.shell n :=
    div_pos D.shell.dStar.property (by positivity)
  let U := item5Difference (Y.connectedOutput j) (P.connectedOutput j)
  have hPprod := hProduction P hδ hδle (hP j)
  have hYprod := hProduction Y hδ hδle (hY j)
  have hobs := (markedProduction_of_higherOrderLimits P Y hValid (by omega : 1 < m)
    (zero_lt_one.trans_le hb)
    (hFinite P Y δ Q j hδ hδle (hP j) (hY j) (hdiff j)) hPprod hYprod).2.1
  have hκEq : Real.sqrt 2 * κ = rate / 12 := by
    dsimp [κ]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have hbEq : (2 : ℝ) ^ (5/2 : ℝ) * bTest = b := by
    dsimp [bTest]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have hact : activities j (1/4) Q (fun n => Q * t ^ n) ≤ Q * (1 + (1 - r / t)⁻¹) * t ^ j := by
    unfold activities
    simp only [Packet3.memory, ← decay_pow, Nat.sub_zero]
    rw [show (∑ n ∈ Finset.range (j + 1), r ^ (j - n) * (Q * t ^ n)) =
        Q * ∑ n ∈ Finset.range (j + 1), r ^ (j - n) * t ^ n by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
    calc
      _ ≤ Q * t ^ j + Q * ((1 - r / t)⁻¹ * t ^ j) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrt.le _) hQ)
          (mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le hr.le ht hrt j) hQ)
      _ = _ := by ring
  have hm' : m - 1 + 1 = m := by omega
  have hsector : jointSectorMass U κ bTest (infraredScale D.shell j) 0 (m - 1) ≤
      ENNReal.ofReal (H₀ * t ^ j) := by
    have hd := item5JointSectorMass_double_le U κ bTest _ hbTest (hscale (j+1)) 0 (m-1)
    rw [show 2 * infraredScale D.shell (j+1) = infraredScale D.shell j by
      rw [infraredScale_succ]; ring, hm', hκEq, hbEq] at hd
    simp only [mul_zero, zero_mul, Real.rpow_zero, mul_one] at hobs
    refine hd.trans (le_trans (b := ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) - 2)) *
      ENNReal.ofReal (Cₘ * activities j (1/4) Q (fun n => Q * t ^ n))) ?_ ?_)
    · gcongr
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2 : ℝ) ^ ((m : ℝ) - 2) * (Cₘ * (Q * (1 + (1 - r / t)⁻¹) * t ^ j)) := by gcongr
        _ = _ := by dsimp [H₀]; ring
  have hK : 0 < K := by dsimp [K]; exact_mod_cast k.pos
  have hmnorm : 0 ≤ Cprof / K := div_nonneg hCprof hK.le
  have htest : ‖X j - packet9PlaneShell D u Jp j‖ ≤
      m.factorial * v * ((Cprof * K) * (Cprof / K) ^ (m - 1)) *
        (infraredScale D.shell j ^ (2 - (m : ℝ)) * (H₀ * t ^ j)) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    simp only [Nat.succ_sub_one] at *
    apply scalar_test_le U A hv hκpos.le (hscale j) hmnorm (by positivity)
    · exact packet9_latticeProfile_summable (a 0) k
    · exact (Hprof a ha k 0).1
    · intro i e
      exact (Hprof a ha k i).2 e
    · exact hsector
    · convert ((hread j).1.sub (hread j).2) using 1
      funext e
      dsimp [U, item5Difference, v]
      ring
  have hpower : K * K⁻¹ ^ (m - 1) = K ^ (2 - (m : ℝ)) := by
    calc
      _ = K ^ (1 : ℝ) * K ^ (-1 * ((m - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_one, Real.rpow_mul_natCast hK.le, Real.rpow_neg_one]
      _ = _ := by
        rw [← Real.rpow_add hK, Nat.cast_sub (by omega : 1 ≤ m)]
        congr 1
        push_cast
        ring
  have hnorm : (Cprof * K) * (Cprof / K) ^ (m - 1) =
      Cprof ^ m * K ^ (2 - (m : ℝ)) := by
    have he : Cprof ^ m = Cprof ^ (m - 1) * Cprof := by
      rw [← pow_succ, hm']
    rw [div_eq_mul_inv, mul_pow, ← hpower, he]
    ring
  have hplane : ‖X j - packet9PlaneShell D u Jp j‖ ≤
      C * (K * infraredScale D.shell j) ^ (2 - (m : ℝ)) * (2 : ℝ) ^ (-(1/128 : ℝ) * j) := by
    refine htest.trans ?_
    rw [hnorm, Real.mul_rpow hK.le (hscale j).le]
    have hrate : t ^ j ≤ (2 : ℝ) ^ (-(1/128 : ℝ) * j) := by
      rw [show t = decay (1/32) from rfl, decay_pow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : 0 ≤ (j : ℝ) := by positivity
      linarith
    calc
      _ = (m.factorial * v * Cprof ^ m * H₀ *
          (K ^ (2 - (m : ℝ)) * infraredScale D.shell j ^ (2 - (m : ℝ)))) * t ^ j := by ring
      _ ≤ _ := by
        have := hscale j
        exact mul_le_mul_of_nonneg_left hrate (by positivity)
  have hnear := Metric.tendsto_nhds.mp (hlimits j) η hη
  filter_upwards [hnear] with L hL
  have herror : ‖packet9PlaneShell D u Jp j - packet9ShellScalarAt D u Jp j L‖ ≤ η := by
    simpa [dist_eq_norm, norm_sub_rev] using hL.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hplane herror)

/-- The two admitted runs give the low-shell period estimate at the prescribed
receiving weights. The reference telescope supplies the period limit at the
same transported profiles. -/
theorem packet9RouteBLowShellBound_of_calibrationAtPrices
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    (AD : AdaptedInfraredCutoffData) {u : ℝ} {c : Fin 3 → Bool → ℂ}
    {W : GMT20WardTorusParameters} {χ : ReferenceLatticeProfile}
    {T : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {hT : ∀ i, (T i).det ≠ 0} {g : ℂ}
    (hRef : Packet9ReferenceTestedTelescope (physicalNativeShellChart AD) u W χ T hT c g)
    {c₁ cΓ κ₀ rate τ b δ₀ B₀ CU : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hrate : 0 < rate)
    (hrateMax : rate ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose)
    (hτ : 0 ≤ τ) (hspace : rate + 12 * τ ≤ κ₀)
    (hGram : (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀)
    (hb : 1 ≤ b) (hB₀ : 1 ≤ B₀) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    let G := physicalKernelChart AD false
    Item5FiniteUnitBound G κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b (2 * b) δ₀ CU →
    (∀ m, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
      Item5CommonPredecessorBounds G κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b δ₀ B₀ m E ET S ST) →
    (∀ m : ℕ, 3 ≤ m → ∀ ε R S,
      ∃ (k₀ : ℕ+) (lam Q δ : ℝ) (Y P : Item5PrescribedExpansion G),
        0 < lam ∧ 0 ≤ Q ∧
        Packet9RouteBLowShellCalibration B (physicalNativeShellChart AD) u c G Y P m ε R S k₀
          lam Q κ₀ (2 * b) δ₀ c₁ cΓ 1 1 1 1 δ) →
    Packet9RouteBLowShellBound B (physicalNativeShellChart AD) u c := by
  intro G hUnit hPred hCal
  refine packet9RouteBLowShellBound_of_calibrationAtPrices_and_shellLimits AD ?_
    h₁ hΓ hrate hrateMax hτ hspace hGram hb hB₀ hdegree hUnit hPred hCal
  intro m hm ε R S
  obtain ⟨k₀, hAt⟩ := hRef m hm ε R S
  exact ⟨k₀, fun a ha k hk => (hAt a ha k hk).2.2.2.2.1⟩

end TiltedIsing.Impl.RG.Weak51
end
