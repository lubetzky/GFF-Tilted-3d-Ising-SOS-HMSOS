-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.RG.JetKernelInitialMomentNorm
import TiltedIsing.Impl.RG.JetKernelWeights
import TiltedIsing.Impl.RG.JetKernelInitialTrimBound
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-! # Spatial and degree reserves for the corrected endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem physicalT2_initialWeight_le_reserve (κ : ℝ) (hκ : 0 < κ) :
    ∃ C > 0, ∀ (s : ℝ), 0 < s → ∀ {n : ℕ} (x : Fin n → Pt),
      jetInitialMomentWeight κ s x ≤ C * jetPositionWeight (2*κ) s x := by
  obtain ⟨C,hC,h⟩ := jetPositionWeight_scale_moment κ hκ
  refine ⟨4*C, by positivity, ?_⟩
  intro s hs n x
  have h₀ := h (4*s) s (by positivity) hs.le (by linarith) n x 0 (by decide)
  have h₁ := h (4*s) s (by positivity) hs.le (by linarith) n x 1 (by decide)
  have h₂ := h (4*s) s (by positivity) hs.le (by linarith) n x 2 le_rfl
  have he : jetPositionWeight κ (4*s) x = jetPositionWeight (2*κ) s x := by
    unfold jetPositionWeight
    rw [mul_assoc 4 s, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
    ring_nf
  rw [he, pow_zero, one_mul] at h₀
  rw [he, pow_one] at h₁
  rw [he] at h₂
  unfold jetInitialMomentWeight
  linarith only [h₀,h₁,h₂]

/-- The corrected endpoint's stronger spatial exponent pays the two
Taylor moments. Doubling the degree weight pays the nonroot factorial. -/
theorem physicalT2_initialMomentNorm_le_reserve (κ : ℝ) (hκ : 0 < κ) :
    ∃ C > 0, ∀ {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (ρ s : ℝ),
      0 ≤ ρ → 0 < s →
      K.initialMomentNorm κ ρ s ≤ ENNReal.ofReal C * K.normAt (2*κ) (2*ρ) s
    := by
  obtain ⟨C,hC,hweight⟩ := physicalT2_initialWeight_le_reserve κ hκ
  refine ⟨C,hC,?_⟩
  intro p K ρ s hρ hs
  unfold JetKernel.initialMomentNorm JetKernel.normAt
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have hmass : K.initialMomentMass κ s n ≤
      ENNReal.ofReal C * ∑' a : Fin (n+2) → JetLeg, K.sectorNorm (2*κ) s (n+1) a := by
    unfold JetKernel.initialMomentMass
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro a
    rw [K.sectorNorm_eq_at (2*κ) s (n+1) a 0, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    simp only [add_zero]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    have hw := hweight s hs x.val
    have ht : 0 ≤ ‖K.value (n+2) a x.val‖ * s ^ jetWordOrder a := by positivity
    calc
      _ = (‖K.value (n+2) a x.val‖ * s ^ jetWordOrder a) *
          jetInitialMomentWeight κ s x.val := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw ht).trans_eq (by ring)
  apply (mul_le_mul_right (mul_le_mul_right hmass _) _).trans
  unfold JetKernel.degreeNorm
  let v := s ^ ((n + 2 : ℝ) / 2 - 2)
  have hv : 0 ≤ v := Real.rpow_nonneg hs.le _
  have hfactor : (Nat.factorial (n+1) : ENNReal)⁻¹ =
      (n+2 : ENNReal) * (Nat.factorial (n+2) : ENNReal)⁻¹ := by
    have hcast : (Nat.factorial (n+2) : ENNReal) =
        (n+2 : ENNReal) * (Nat.factorial (n+1) : ENNReal) := by
      have he : (n+2).factorial = (n+2) * (n+1).factorial := Nat.factorial_succ (n+1)
      exact_mod_cast he
    have hn₀ : (n+2 : ENNReal) ≠ 0 := by positivity
    have hntop : (n+2 : ENNReal) ≠ ⊤ := by simp
    rw [hcast, ENNReal.mul_inv (Or.inl hn₀) (Or.inl hntop)]
    exact (ENNReal.mul_inv_cancel_left hn₀ hntop).symm
  have hn : (n + 2 : ℝ) ≤ 2^(n+2) := by exact_mod_cast (n+2).lt_two_pow_self.le
  have hl : ENNReal.ofReal (ρ^(n+2)*v) * (n+2 : ENNReal) ≤
      ENNReal.ofReal ((2*ρ)^(n+2)*v) := by
    rw [show (n+2 : ENNReal) = ENNReal.ofReal (n+2) by exact_mod_cast (ENNReal.ofReal_natCast (n+2)).symm,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]
    calc
      _ = (n+2 : ℝ) * (ρ^(n+2)*v) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)
  rw [hfactor]
  calc
    _ = ENNReal.ofReal C * ((ENNReal.ofReal (ρ^(n+2)*v) * (n+2 : ENNReal)) *
        ((Nat.factorial (n+2) : ENNReal)⁻¹ *
          ∑' a : Fin (n+2) → JetLeg, K.sectorNorm (2*κ) s (n+1) a)) := by dsimp only [v]; ac_rfl
    _ ≤ _ := mul_le_mul_right (mul_le_mul_left hl _) _

/-- The one-root normal-summation estimate gives an outgoing norm,
with the single outgoing field divisor included in the root. -/
theorem physicalT2_normalizedStep_norm_le
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ)
    (V : JetKernel D.shell.p) (ζ : ℂ)
    {κ ρ c₁ cΓ x : ℝ} (hρ : 0 < ρ)
    (hS : SourceRGShellBounds D j κ c₁ cΓ (g j))
    (hζ : ‖ζ - 1‖ ≤ 1/96)
    (hreserve : (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1)
    (hx : 0 ≤ x) (hsmall : (c₁/cΓ)*x ≤ 1)
    (hV : V.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x) :
    ((sourceRGGaussianStep D g j V).normalize ζ).normAt κ ρ (infraredScale D.shell (j+1)) ≤
      ENNReal.ofReal ((6+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2)*x)
    := by
  obtain ⟨P⟩ := hS.1.2
  let f := fun _ : Unit => V
  have hf : JetKernel.tsum f = V := by
    apply JetKernel.ext_value
    funext n a y
    simp [f, JetKernel.tsum]
  have hmass : (∑' i, rootNorm (f i) κ ρ (infraredScale D.shell j)) ≤ ENNReal.ofReal x := by
    simpa [f, rootNorm] using hV
  obtain ⟨hB,hE⟩ := untrimmedRootTerms_of_shellControl (sourceRGPairing D g)
    j P hρ ζ hζ hreserve f x hx hmass hsmall
  rw [hf] at hE
  change ((sourceRGIntegration D g).integration j V |>.normalize ζ).normAt κ ρ
    (infraredScale D.shell (j+1)) ≤ _
  rw [infraredScale_succ]
  have hn := (JetKernel.tsum_normAt_le (untrimmedRootTerms
    (jetKernelCanonicalIntegration (sourceRGPairing D g)) j f ζ) κ ρ
      (infraredScale D.shell j / 2)).trans hB
  rw [hE] at hn
  exact hn

private theorem physicalT2_normAt_le_initialMomentNorm {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    V.normAt κ ρ s ≤ V.initialMomentNorm κ ρ s := by
  unfold JetKernel.normAt JetKernel.initialMomentNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply (V.degreeNorm_le_initialMomentMass κ s hs n).trans
  apply mul_le_mul_left
  apply ENNReal.inv_le_inv.mpr
  exact_mod_cast Nat.factorial_le (show n + 1 ≤ n + 2 by omega)

/-- The corrected ordinary endpoint controls both representatives of
the first slow input. The local coefficient bound uses its actual
readout and the trim spends the stronger endpoint reserve. -/
theorem physicalT2_initialInputs_le (D : AdaptedInfraredCutoffData) :
    ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ C > 0, ∀ (V : JetKernel D.shell.p) (g : SourceRGNormalizedShells)
        (H : JetKernelPrescribedHistory) (x : ℝ), 0 ≤ x →
        let s := infraredScale D.shell 0
        H.localCoefficients 0 = V.localReadout s →
        V.normAt (2*κ) (2*ρ) s ≤ ENNReal.ofReal x →
        V.normAt κ ρ s ≤ ENNReal.ofReal (C*x) ∧
        (sourceRGSampledSourceFreeInput D g H V 0).normAt κ ρ s ≤ ENNReal.ofReal (C*x)
    := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨cS,κ₀,hcS,hκ₀,htrim⟩ := JetKernel.trim_initialMomentNorm_le
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hκsmall ρ hρ
  obtain ⟨M,hM,hMoment⟩ := physicalT2_initialMomentNorm_le_reserve κ hκ
  obtain ⟨L,hL,hRead⟩ := jetLocalReadout_norm_bound κ hκ
  let B := (6*ρ^2+ρ^4) * (L*ρ⁻¹^2)
  let C := (1 + 3*cS + B)*M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm : M ≤ C := by
    dsimp [C]
    exact le_mul_of_one_le_left hM.le (by linarith)
  refine ⟨C,hM.trans_le hm,?_⟩
  intro V g H x hx s hloc hV
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hmoment : V.initialMomentNorm κ ρ s ≤ ENNReal.ofReal (M*x) := by
    rw [ENNReal.ofReal_mul hM.le]
    exact (hMoment V ρ s (zero_le_one.trans hρ) hs).trans (mul_le_mul_right hV _)
  have hn := (physicalT2_normAt_le_initialMomentNorm V κ ρ s hs.le).trans hmoment
  refine ⟨hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm hx)),?_⟩
  let J := JetKernel.localize D.shell.p s (V.localReadout s)
  let R := V.trim D.shell 0
  have hR : R.normAt κ ρ s ≤ ENNReal.ofReal ((3*cS)*(M*x)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3*cS)]
    exact (htrim κ hκ.le hκsmall D.shell 0 (jetF54SamplingKernel_valid D 0) ρ D.shell.p V).trans
      (mul_le_mul_right hmoment _)
  have hJ : J.normAt κ ρ s ≤ ENNReal.ofReal (B*(M*x)) := by
    have hb := hRead D.shell.p V ρ s hρ hs (hn.trans_lt ENNReal.ofReal_lt_top)
    calc
      _ ≤ ENNReal.ofReal (6*ρ^2+ρ^4) * ENNReal.ofReal ((V.localReadout s).magnitude : ℝ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact JetKernel.localize_normAt_le _ κ ρ s hs _
      _ ≤ ENNReal.ofReal (6*ρ^2+ρ^4) * (ENNReal.ofReal (L*ρ⁻¹^2)*ENNReal.ofReal (M*x)) :=
        mul_le_mul_right (hb.trans (mul_le_mul_right hn _)) _
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB]
  have hi := sourceRGSampledSourceFreeInput_eq_add_trim D g H V 0
  dsimp only at hi
  rw [hloc] at hi
  change sourceRGSampledSourceFreeInput D g H V 0 = J.add R at hi
  rw [hi]
  calc
    _ ≤ _ := J.add_normAt_le R κ ρ s hs.le
    _ ≤ ENNReal.ofReal (B * (M*x)) + ENNReal.ofReal ((3*cS)*(M*x)) := add_le_add hJ hR
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      nlinarith only [mul_nonneg hM.le hx]

/-- The strong endpoint bound discharges both signed contraction masses
and the outgoing finiteness needed for comparison at depth one. -/
theorem physicalT2_firstAction_of_strongEndpoint (A : AdaptedInfraredCutoffData) :
    ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ C > 0, ∀ (V : JetKernel A.shell.p) (c₁ cΓ x : ℝ), 0 ≤ x →
        let D := physicalNativeShellChart A
        let H := PhysicalT2BulkHistory.prescription A V
        let g := PhysicalT2BulkHistory.shells A V
        let ζ := PhysicalT2BulkHistory.divisor A V 0
        SourceRGShellBounds D 0 κ c₁ cΓ (g 0) →
        ‖ζ - 1‖ ≤ 1/96 →
        (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 →
        (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 →
        (c₁/cΓ)*(C*x) ≤ 1 →
        V.normAt (2*κ) (2*ρ) (infraredScale D.shell 0) ≤ ENNReal.ofReal x →
        Quotient.mk (sourceRGActionSetoid D 1) (PhysicalT2BulkHistory.normalized A V 1) =
          coefficientRgSampledIntegratedAction D g H V 1
    := by
  let D := physicalNativeShellChart A
  obtain ⟨κ₀,hκ₀,hInit⟩ := physicalT2_initialInputs_le D
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hκ₀' ρ hρ
  obtain ⟨C,hC,hI⟩ := hInit κ hκ hκ₀' ρ hρ
  refine ⟨C,hC,?_⟩
  intro V c₁ cΓ x hx D' H g ζ hS hζ hReserve hReserve₀ hSmall hV
  have hρ' := zero_lt_one.trans_le hρ
  have hCx := mul_nonneg hC.le hx
  obtain ⟨hPhys,hSam⟩ := hI V g H x hx rfl hV
  have hP := physicalT2_normalizedStep_norm_le D' g 0 V ζ hρ' hS hζ hReserve hCx hSmall hPhys
  have hS' := physicalT2_normalizedStep_norm_le D' g 0 (sourceRGSampledSourceFreeInput D' g H V 0)
    ζ hρ' hS hζ hReserve hCx hSmall hSam
  have hN : PhysicalT2BulkHistory.normalized A V 1 =
      (sourceRGGaussianStep D' g 0 V).normalize ζ := by
    have hEq := PhysicalT2BulkHistory.raw_eq A V 0
    have hIn : PhysicalT2BulkHistory.input A V 0 = V :=
      physicalT2_firstInput A V _
    change PhysicalT2BulkHistory.raw A V 0 =
      sourceRGGaussianStep D' g 0 (PhysicalT2BulkHistory.input A V 0) at hEq
    rw [hIn] at hEq
    exact congrArg (fun K : JetKernel D'.shell.p => K.normalize ζ) hEq
  have hF : (coefficientRgSampledIntegratedKernel D' g H V 1).FiniteAt κ ρ
        (infraredScale D'.shell 1) := by
    have he := coefficientRgSampledIntegratedKernel_succ D' g H V 0
    rw [he]
    exact hS'.trans_lt ENNReal.ofReal_lt_top
  have hNF : (PhysicalT2BulkHistory.normalized A V 1).FiniteAt κ ρ
      (infraredScale D'.shell 1) := by
    rw [hN]
    exact hP.trans_lt ENNReal.ofReal_lt_top
  exact physicalT2_firstSampledAction_of_norms A V H g hκ hρ'
    rfl rfl rfl hS hReserve₀ hCx hSmall hPhys hSam hNF hF

end TiltedIsing.Impl.RG.Packet3
