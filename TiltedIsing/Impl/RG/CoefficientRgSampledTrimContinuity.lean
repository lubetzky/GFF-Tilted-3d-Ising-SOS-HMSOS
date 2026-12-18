-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledTaylorContinuity
import all TiltedIsing.Impl.RG.CoefficientRgSampledReadoutEnvelope
import TiltedIsing.Impl.RG.JetKernelTrimLinearity
import TiltedIsing.Impl.RG.JetKernelTrimGeometry
import Mathlib.Tactic

/-! # Coefficientwise continuity of an trim -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ENNReal

private theorem sampledTaylorProduct_tsum_continuous
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p : X → Fin 2 → ℝ × ℝ) (U : ∀ x, JetKernel (p x))
    {κ ρ s B : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : ∀ x, (U x).normAt κ ρ s ≤ ENNReal.ofReal B)
    (a : Fin (n + 2) → JetLeg) (i : Fin (n + 2)) (m : JetMultiIndex)
    (hCoeff : ∀ z : RGAnchoredPositionTuple (n + 1),
      Continuous fun x => (U x).value (n + 2) a z.val)
    (f : X → RGAnchoredPositionTuple (n + 1) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z, Continuous fun x => f x z) (hF : ∀ x z, ‖f x z‖ ≤ C) :
    Continuous fun x => ∑' z : RGAnchoredPositionTuple (n + 1),
      (U x).value (n + 2) a z.val * jetTaylorMonomial (z.val i) m * f x z := by
  obtain ⟨b, hb, hBound⟩ := coefficientRgSampledReadout_row_bound p U hρ hs hU n a
  obtain ⟨M, hM, hMoment⟩ := jetPositionWeight_scale_moment κ hκ
  let t := s / 2
  have ht : 0 < t := half_pos hs
  have hb' : 0 ≤ b * C := mul_nonneg hb hC
  refine continuous_tsum (fun z => ((hCoeff z).mul_const _).mul (hf z))
    ((coefficientRgSampledReadout_inverseWeight_summable hκ ht (n + 1)).mul_left
      ((b * C) * M / t ^ m.order)) (fun z x => ?_)
  have hw : 0 < jetPositionWeight κ s z.val := Real.exp_pos _
  have hw' : 0 < jetPositionWeight κ t z.val := Real.exp_pos _
  have hP : 0 < t ^ m.order := pow_pos ht _
  have hm := hMoment s t hs ht.le (by dsimp [t]; linarith) (n + 2) z.val m.order m.property
  rw [mul_pow] at hm
  have hMon := jetTaylorMonomial_norm_le_diameter z i m
  rw [norm_mul, norm_mul]
  calc
    _ ≤ b * (jetPositionWeight κ s z.val)⁻¹ *
        (jetPositionDiameter z.val : ℝ) ^ m.order * C :=
      mul_le_mul (mul_le_mul (hBound x z) hMon (norm_nonneg _)
        (mul_nonneg hb (inv_nonneg.mpr hw.le))) (hF x z) (norm_nonneg _) (by positivity)
    _ ≤ ((b * C) * M / t ^ m.order) * (jetPositionWeight κ t z.val)⁻¹ := by
      have h := mul_le_mul_of_nonneg_left hm hb'
      field_simp
      nlinarith only [h]

/-- Coefficientwise continuity survives trimming at a fixed shell
when the incoming weighted norm has a common bound. Both the quadratic
second-moment and the quartic first-moment sums are dominated before
performing the finite exterior projection (§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgSampledTrim_continuous_of_normBound
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (D : X → AdaptedInfraredCutoffData) (U : ∀ x, JetKernel (D x).shell.p) (k : ℕ)
    (hScale : Continuous fun x => (D x).shell.dStar.val)
    (hInv : Continuous fun x => jetAdaptedMomentumInverse (D x))
    (hp : ∀ w, Continuous fun x => (D x).shell.p w)
    {κ ρ s B : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : ∀ x, (U x).normAt κ ρ s ≤ ENNReal.ofReal B)
    (hCoeff : ∀ n a z, Continuous fun x => (U x).value n a z)
    (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun x => (@JetKernel.trim (jetF54SamplingKernel (D x)) _ (U x) (D x).shell k).value n a z := by
  classical
  let T (x : X) (r : ℕ) (v w : ℤ × ℤ) :=
    @jetTaylorSampling (jetF54SamplingKernel (D x)) (D x).shell k r v w
  have hT (r : ℕ) (v w : ℤ × ℤ) : Continuous (fun x => T x r v w) :=
    coefficientRgSampledTaylorRow_continuous D k r v w hScale hInv
  -- Use the same radius-one sampler bound for all chart-specific instances.
  obtain ⟨C₀, c₀, hC₀, hc₀, hrow⟩ := jetCircularSampling_row_bound
  have hB (x : X) (r : ℕ) (v w : ℤ × ℤ) : ‖T x r v w‖ ≤ C₀ := by
    -- A single entry is bounded by the absolute row sum at exponent zero.
    let d := jetEnlargedSamplingRadius (D x) k
    have hs' : 0 < infraredScale (D x).shell k :=
      div_pos (D x).shell.dStar.property (by positivity)
    have hsd : infraredScale (D x).shell k ≤ d := by
      have h := mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) ‖jetAdaptedMomentumInverse (D x)‖) (by positivity : 0 ≤ 2 * infraredScale (D x).shell k)
      dsimp [d, jetEnlargedSamplingRadius]
      linarith
    have hd := hs'.trans_le hsd
    have hπ₂ : d ≤ Real.pi / 2 := by
      have h := jetF54SamplingKernel_valid (D x) k
      change 2 * d < Real.pi at h
      linarith
    have hb (p : ℝ × ℝ) :
        ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (p - rgIntegerDisplacement w)‖ ≤ C₀ := by
      have h := hrow _ d hs'.le hsd hd hπ₂ 0 le_rfl hc₀.le p
      simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h
      apply (ENNReal.ofReal_le_ofReal_iff hC₀.le).mp
      rw [ofReal_norm]
      exact (ENNReal.le_tsum w).trans h
    let f (u : ℝ) := ((1 - u) ^ (r - 1) : ℝ) •
      shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
        (u • rgIntegerDisplacement v - rgIntegerDisplacement w)
    change ‖∫ u in (0 : ℝ)..1, f u‖ ≤ C₀
    have hIntegrand (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) : ‖f u‖ ≤ C₀ := by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hu₀ : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      dsimp only [f]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu₀ _)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hu₀ (by linarith [hu.1]))
        (norm_nonneg _)).trans (by simpa using hb (u • rgIntegerDisplacement v))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (fun u hu => hIntegrand u (Set.uIoc_subset_uIcc hu))
  have hquad (a : Fin 2 → JetLeg) (w : ℤ × ℤ) :
      Continuous fun x => @JetKernel.quadraticTrimCoefficient (jetF54SamplingKernel (D x)) _
        (U x) (D x).shell k a w := by
    unfold JetKernel.quadraticTrimCoefficient
    apply continuous_finsetSum
    intro b _
    apply continuous_finsetSum
    intro m _
    split_ifs
    · have h := sampledTaylorProduct_tsum_continuous (fun x => (D x).shell.p) U hκ hρ hs hU
        (n := 0) (fun i => ((a i).1, b i)) 1 m (fun z => hCoeff 2 _ z.val)
        (fun x z => (Nat.factorial m.order : ℂ) * T x m.order (z.val 1) w)
        (mul_nonneg (norm_nonneg (Nat.factorial m.order : ℂ)) hC₀.le)
        (fun z => (hT m.order (z.val 1) w).const_mul _) (fun x z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hB x m.order (z.val 1) w) (norm_nonneg _))
      refine h.congr fun x => ?_
      rw [← jetQuadraticRelativeEquiv.symm.tsum_eq (fun z =>
        (U x).value 2 (fun i => ((a i).1, b i)) z.val * jetTaylorMonomial (z.val 1) m *
          ((Nat.factorial m.order : ℂ) * T x m.order (z.val 1) w))]
      apply tsum_congr
      intro z
      simp only [mul_assoc]
      rfl
    · exact continuous_const
  have hquartic (a : Fin 4 → JetLeg) (w : Fin 4 → ℤ × ℤ) :
      Continuous fun x => @JetKernel.quarticTrimCoefficient (jetF54SamplingKernel (D x)) _
        (U x) (D x).shell k a w := by
    unfold JetKernel.quarticTrimCoefficient
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro e _
    split_ifs
    · have h := sampledTaylorProduct_tsum_continuous (fun x => (D x).shell.p) U hκ hρ hs hU
        (n := 2) (fun i => ((a i).1, JetMultiIndex.zero)) j.succ (JetMultiIndex.unit e)
        (fun z => hCoeff 4 _ z.val)
        (fun x z => if jetQuarticTelescopeSupport j w z then T x 1 (z.val j.succ) (w j.succ) else 0)
        hC₀.le (fun z => by split_ifs <;> first | exact hT _ _ _ | exact continuous_const)
        (fun x z => by split_ifs <;> first | exact hB _ _ _ _ | simpa using hC₀.le)
      refine h.congr (fun x => tsum_congr fun z => ?_)
      split_ifs
      · rfl
      · simp
    · exact continuous_const
  have hRel (n : ℕ) (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) :
      Continuous fun x => @JetKernel.trimRelativeCoefficients (jetF54SamplingKernel (D x)) _
        (U x) (D x).shell k n a z := by
    rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
    · exact continuous_const
    · split_ifs <;> first | exact hquad _ _ | exact continuous_const
    · exact continuous_const
    · split_ifs <;> first | exact hquartic _ _ | exact continuous_const
    · exact continuous_const
  have hChar (n : ℕ) (a : Fin n → JetLeg) (w : ℤ × ℤ) :
      Continuous fun x => renormalizedLatticeCharacter (jetWordMomentum (D x).shell.p a) w := by
    have hM : Continuous fun x => jetWordMomentum (D x).shell.p a := by
      unfold jetWordMomentum
      exact continuous_finsetSum _ fun i _ => by
        unfold infraredSignedMomentum
        split_ifs <;> first | exact hp _ | exact (hp _).neg
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((by fun_prop [sourceMomentumDot] :
        Continuous (fun q => sourceMomentumDot q (rgIntegerDisplacement w))).comp hM)))
  have hKeep : Continuous fun x => (U x).retainIrrelevant.value n a z := by
    change Continuous fun x => if jetIrrelevantWord a then (U x).value n a z else 0
    split_ifs
    · exact hCoeff _ _ _
    · exact continuous_const
  apply hKeep.add
  change Continuous fun x => jetAntisymmetrize
    (jetRestoreRelative (D x).shell.p (@JetKernel.trimRelativeCoefficients
      (jetF54SamplingKernel (D x)) _ (U x) (D x).shell k)) n a z
  unfold jetAntisymmetrize
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro π _
  apply Continuous.const_mul
  cases n with
  | zero => exact continuous_const
  | succ n =>
    simp only [jetRestoreRelative]
    split_ifs
    · exact (hRel _ _ _).mul (hChar _ _ _)
    · exact continuous_const

end TiltedIsing.Impl.RG
