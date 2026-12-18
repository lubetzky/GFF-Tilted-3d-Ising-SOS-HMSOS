-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVWordReconstruction
import TiltedIsing.Impl.Reference.NativeSeedProbeMass
import TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import Mathlib.Tactic

/-! # A period-uniform bound on the uncalibrated UV probe -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem rawProbe_hasSum_of_coordinates {ι : Type*} (c L : ℝ) (w : ℤˣ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L) (Y : ι → Alg (irDim c L)) (H : Alg (irDim c L))
    (hcoord : ∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u H)) :
    HasSum (fun l => nativeSourceProbe c L (0, 0) w w (Y l))
      (nativeSourceProbe c L (0, 0) w w H) := by
  classical
  simp only [nativeSourceProbe, hn, ↓reduceDIte, LinearMap.smul_apply, smul_eq_mul]
  exact (hcoord _).mul_left _

/-- The signed UV rows bound the raw probe uniformly for large period.
The observation uses the raw source probe at the actual coupling. -/
theorem selectedNativeUVInteraction_eventually_probe_le_uniform
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧
    ∀ i : W.weights × DressedSourceParameter s.val b,
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    ∀ g ∈ Metric.ball (0 : ℂ) d, ∀ w : ℤˣ,
      ∀ᶠ L : ℝ in atTop, ∃ H,
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g c L w H ∧
        ‖nativeSourceProbe c L (0, 0) w w H‖ ≤ A * ‖g‖ := by
  obtain ⟨κ, d, C, hκ, hd, hC, hWords⟩ :=
    selectedNativeUVInteraction_signedWords_eventually P 1 zero_lt_one
  refine ⟨d, s.val*C, hd, mul_pos s.property hC, ?_⟩
  intro i D c
  let σ := c / 2
  let Δ := (packet7C3Parameters D).sqrtDisc
  let a : ℂ := (Real.sqrt (σ^3 * Δ) : ℂ)⁻¹
  have hc : 0 < c := packet7InitialRadius_pos D
  have hσ : 0 < σ := half_pos hc
  have hΔ : 0 < Δ := (packet7C3Parameters D).sqrtDisc_pos
  let K := 2 * (σ⁻¹)^2 * ‖a‖⁻¹^2
  have hK : K = s.val := by
    have hD : D.shell.dStar.val = s.val / 2 :=
      congrArg (fun a => a.val / 2) (P.chart i.1 i.2).1
    have harea : σ * Δ = s.val / 2 := by
      dsimp only [σ, c]
      unfold packet7InitialRadius
      rw [hD, ← packet7C3_discriminant_eq]
      change 2 * (s.val / 2) / Δ / 2 * Δ = _
      field_simp [hΔ.ne']
    dsimp only [K, a]
    rw [norm_inv, inv_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity : 0 ≤ σ^3 * Δ)]
    calc
      2 * (σ⁻¹)^2 * (σ^3 * Δ) = 2 * (σ * Δ) := by field_simp
      _ = s.val := by rw [harea]; ring
  have hK₀ : 0 ≤ K := hK.symm ▸ s.property.le
  rw [← hK]
  intro g hg w
  have hmesh : Tendsto (fun L : ℝ => 2 * (Real.pi / L)^2) atTop (𝓝 0) := by
    have h : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h.pow 2).const_mul 2
  filter_upwards [hWords i g hg w, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (Real.pi / σ),
    hmesh.eventually (gt_mem_nhds (sq_pos_of_pos hc))] with L hWords' hL hπ hsmall
  let T := σ*L
  have hT : 0 < T := mul_pos hσ hL
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < (1 : ℝ)*T) := ⟨by simpa using hT⟩
  obtain ⟨H, μ, hUV, hM, _, hcoord⟩ := hWords'
  refine ⟨H, hUV, ?_⟩
  have hn := minimalModes_mem c hL hc hsmall (0, 0) (Or.inl rfl)
  let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)
  let M := nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ 1 1 1
    (fun _ _ => []) μ
  have hMt : M < ⊤ := hM.trans_lt ENNReal.ofReal_lt_top
  let finite (l : NativeUVMarkedIndex) : IsFiniteMeasure (μ l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ 1 1 1 hκ.le zero_lt_one zero_lt_one
      (by have := l.1.property.1; omega) (fun _ => []) (μ l) ((ENNReal.le_tsum l).trans_lt hMt)
  let read := nativeSourceProbe c L (0, 0) w w
  have hsum : HasSum (fun l => read (Y l)) (read H) :=
    rawProbe_hasSum_of_coordinates c L w hn Y H hcoord
  have hp : Real.pi / T ≤ 1 := by
    rw [div_le_iff₀ hT, one_mul]
    change Real.pi ≤ σ*L
    rw [mul_comm σ]
    exact (div_le_iff₀ hσ).mp hπ
  have hOut : nativeOutgoingProbe D 0 w L 0 = read := by
    rw [nativeOutgoingProbe, nativeDivisor_zero_coupling, inv_one, one_smul]
  have h := nativeOutgoingProbe_hasSum_enorm_le_familyMass D 0 w L T hn 0 a
    (fun l : NativeUVMarkedIndex => l.1.val) (fun l => l.2.2) (fun _ _ => []) μ
    T κ 1 1 1 hκ.le zero_lt_one zero_lt_one hp (hOut.symm ▸ hsum)
  have hratio : L / T = σ⁻¹ := by
    dsimp only [T]
    field_simp
  rw [hOut, nativeDivisor_zero_coupling, norm_one, inv_one, hratio, mul_one, one_pow, div_one] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K * C * ‖g‖)).mp
  rw [ofReal_norm]
  exact (h.trans (mul_le_mul' le_rfl hM)).trans_eq (by
    rw [← ENNReal.ofReal_mul hK₀]
    congr 1
    dsimp only [K]
    ring)

/-- The signed UV rows bound the raw probe uniformly for large period.
The observation uses the raw source probe at the actual coupling. -/
theorem selectedNativeUVInteraction_eventually_probe_le
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ g ∈ Metric.ball (0 : ℂ) d, ∀ w : ℤˣ,
      ∀ᶠ L : ℝ in atTop, ∃ H,
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g c L w H ∧
        ‖nativeSourceProbe c L (0, 0) w w H‖ ≤ A * ‖g‖ := by
  obtain ⟨d, A, hd, hA, h⟩ := selectedNativeUVInteraction_eventually_probe_le_uniform P
  exact ⟨d, A, hd, hA, h i⟩

end TiltedIsing.Impl.Reference.Packet7R1
