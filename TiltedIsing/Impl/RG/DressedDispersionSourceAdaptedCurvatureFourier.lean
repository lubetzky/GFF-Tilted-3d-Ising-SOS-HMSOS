-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedCurvatureShell
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffEstimates
import Mathlib.Tactic

/-! # Uniform Fourier transfer for adapted curvature errors

The denominator control is needed only on each closed elliptic support set, while the Gevrey
constants and the common compact ball are uniform over the parameter family and scale.
-/

public section
open MeasureTheory Filter
open scoped ContDiff Topology FourierTransform
namespace TiltedIsing.Impl.RG

theorem DressedSourceAdaptedCurvatureShellBounds.nonzero
    {D : AdaptedInfraredCutoffData} {δ A B Kc R : ℝ}
    {S : RunningCurvatureShell}
    (h : DressedSourceAdaptedCurvatureShellBounds D δ A B Kc R S)
    (hδ : 0 < δ) (q : ℝ × ℝ)
    (hq : q ∈ dressedSourceAdaptedCurvatureAnnulus D) :
    S.linear q ≠ 0 ∧ S.linear q + (S.ratio : ℂ) * S.quadratic q ≠ 0 := by
  obtain ⟨hlo, _, hje⟩ := h.denominator q hq
  have hlnz : S.linear q ≠ 0 := norm_pos_iff.mp (hδ.trans_le hlo)
  have he₀ := hje 0 0
  simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
    Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at he₀
  have hpert : ‖(S.ratio : ℂ) * S.quadratic q‖ ≤ ‖S.linear q‖ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.ratio_nonneg]
    exact (mul_le_mul_of_nonneg_left he₀ h.ratio_nonneg).trans
      (h.ratio_small.trans (by linarith))
  have hh := runningCurvature_denominator_lower (A := S.linear q)
    (E := (S.ratio : ℂ) * S.quadratic q) (t := 1) (by norm_num) (by norm_num) hpert
  simp only [Complex.ofReal_one, one_mul] at hh
  exact ⟨hlnz, norm_pos_iff.mp ((by positivity : 0 < ‖S.linear q‖ / 2).trans_le hh)⟩

/-- Uniform factorial-square jets for a family of reciprocal errors whose support regions may
vary with the index. The constants depend only on the common denominator and Gevrey bounds. -/
theorem runningCurvatureErrorSymbol_uniform_jets_family_of_closed_support
    {ι : Type*} (K : ι → Set (ℝ × ℝ)) (hclosed : ∀ i, IsClosed (K i))
    (cut linear quadratic : ι → ℝ × ℝ → ℂ) (ratio : ι → ℝ)
    (δ A B Kc R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hKc : 0 < Kc) (hR : 0 < R)
    (hcutSmooth : ∀ i, ContDiff ℝ ∞ (cut i))
    (hlinearSmooth : ∀ i, ContDiff ℝ ∞ (linear i))
    (hquadraticSmooth : ∀ i, ContDiff ℝ ∞ (quadratic i))
    (hsupp : ∀ i, Function.support (cut i) ⊆ K i)
    (hcutJets : ∀ i q a b, ‖shellMultiPartial (cut i) (a, b) q‖ ≤
      Kc * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2)
    (hden : ∀ i q, q ∈ K i → δ ≤ ‖linear i q‖ ∧
      (∀ a b, ‖shellMultiPartial (linear i) (a, b) q‖ ≤
        A * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
      (∀ a b, ‖shellMultiPartial (quadratic i) (a, b) q‖ ≤
        B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2))
    (hratio0 : ∀ i, 0 ≤ ratio i) (hratio1 : ∀ i, ratio i ≤ 1)
    (hratio : ∀ i, ratio i * B ≤ δ / 2) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ i q a b, ‖shellMultiPartial
        (runningCurvatureErrorSymbol (cut i) (linear i) (quadratic i) (ratio i))
        (a, b) q‖ ≤ C * T ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨I, U, hI, hU, hinv⟩ :=
    runningCurvature_inverse_uniform_jets δ A B R hδ hA hB hR
  let T := R + U
  have hT : 0 < T := add_pos hR hU
  refine ⟨((Kc * B) * I) * I, 8 * T, by positivity, by positivity, ?_⟩
  intro i q a b
  by_cases hq : q ∈ K i
  · obtain ⟨hlo, hjl, hje⟩ := hden i q hq
    have hinv' := hinv (linear i) (quadratic i) (hlinearSmooth i)
      (hquadraticSmooth i) (ratio i) (hratio0 i) (hratio1 i) (hratio i) q hlo hjl hje
    let f := fun y => linear i y + (ratio i : ℂ) * quadratic i y
    have hf : ContDiff ℝ ∞ f := (hlinearSmooth i).add
      (contDiff_const.mul (hquadraticSmooth i))
    have hlnz : linear i q ≠ 0 := norm_pos_iff.mp (hδ.trans_le hlo)
    have hfnz : f q ≠ 0 := by
      have he₀ := hje 0 0
      simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
        Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at he₀
      have hpert : ‖(ratio i : ℂ) * quadratic i q‖ ≤ ‖linear i q‖ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hratio0 i)]
        exact (mul_le_mul_of_nonneg_left he₀ (hratio0 i)).trans
          ((hratio i).trans (by linarith))
      have hh := runningCurvature_denominator_lower (A := linear i q)
        (E := (ratio i : ℂ) * quadratic i q) (t := 1) (by norm_num) (by norm_num) hpert
      simp only [Complex.ofReal_one, one_mul] at hh
      exact norm_pos_iff.mp ((by positivity : 0 < ‖linear i q‖ / 2).trans_le hh)
    let V := {y | linear i y ≠ 0 ∧ f y ≠ 0}
    have hV : IsOpen V := (isOpen_ne_fun (hlinearSmooth i).continuous continuous_const).inter
      (isOpen_ne_fun hf.continuous continuous_const)
    have hmem : q ∈ V := ⟨hlnz, hfnz⟩
    have hli : ContDiffOn ℝ ∞ (fun y => (linear i y)⁻¹) V :=
      (hlinearSmooth i).contDiffOn.inv (fun _ hy => hy.1)
    have hfi : ContDiffOn ℝ ∞ (fun y => (f y)⁻¹) V :=
      hf.contDiffOn.inv (fun _ hy => hy.2)
    have hce : ∀ u v, ‖shellMultiPartial (fun y => cut i y * quadratic i y)
        (u, v) q‖ ≤ (Kc * B) * (2 * T) ^ (u + v) *
          (Nat.factorial (u + v) : ℝ) ^ 2 := by
      intro u v
      exact shellMultiPartial_mul_gevreyTwo_bound hV (hcutSmooth i).contDiffOn
        (hquadraticSmooth i).contDiffOn q hmem Kc B T hKc.le hB.le hT.le
        (fun s t => (hcutJets i q s t).trans (by dsimp [T]; gcongr; linarith))
        (fun s t => ((hden i q hq).2.2 s t).trans
          (by dsimp [T]; gcongr; linarith)) u v
    have hcei : ∀ u v, ‖shellMultiPartial
        (fun y => cut i y * quadratic i y * (linear i y)⁻¹) (u, v) q‖ ≤
        ((Kc * B) * I) * (4 * T) ^ (u + v) *
          (Nat.factorial (u + v) : ℝ) ^ 2 := by
      intro u v
      convert shellMultiPartial_mul_gevreyTwo_bound hV
        ((hcutSmooth i).mul (hquadraticSmooth i)).contDiffOn hli q hmem
        (Kc * B) I (2 * T) (by positivity) hI.le (by positivity) hce
        (fun s t => (hinv' s t).1.trans (by dsimp [T]; gcongr; linarith)) u v
        using 1 <;> ring
    change ‖shellMultiPartial
      (fun y => cut i y * quadratic i y * (linear i y)⁻¹ * (f y)⁻¹)
      (a, b) q‖ ≤ _
    convert shellMultiPartial_mul_gevreyTwo_bound hV
      (((hcutSmooth i).mul (hquadraticSmooth i)).contDiffOn.mul hli) hfi q hmem
      ((Kc * B) * I) I (4 * T) (by positivity) hI.le (by positivity) hcei
      (fun s t => (hinv' s t).2.trans (by dsimp [T]; gcongr; linarith)) a b
      using 1 <;> ring
  · have hz : runningCurvatureErrorSymbol (cut i) (linear i) (quadratic i) (ratio i) =ᶠ[𝓝 q]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [(hclosed i).isOpen_compl.mem_nhds hq] with z hz
      have hcz : cut i z = 0 := by
        by_contra hn
        exact hz (hsupp i (Function.mem_support.mpr hn))
      simp [runningCurvatureErrorSymbol, hcz]
    have hzero : shellMultiPartial
        (runningCurvatureErrorSymbol (cut i) (linear i) (quadratic i) (ratio i))
        (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero, norm_zero]
    positivity

/-- Common Fourier decay for every momentum monomial times the adapted curvature error. -/
theorem dressedSourceAdaptedCurvatureError_uniform_fourier_decay
    (F : DressedDispersionSourceFamilySmall) (ρ : ℝ) (hρ : 0 < ρ)
    (δ A B Kc R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hKc : 0 < Kc) (hR : 0 < R) {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) (S : ι → RunningCurvatureShell)
    (hS : ∀ i, DressedSourceAdaptedCurvatureShellBounds (D i) δ A B Kc R (S i))
    (hball : ∀ i q, q ∈ dressedSourceAdaptedCurvatureAnnulus (D i) → ‖q‖ ≤ ρ)
    (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (fun q => infraredMomentumPower a b q * (S i).error q) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  let ann := fun i => dressedSourceAdaptedCurvatureAnnulus (D i)
  have hclosed : ∀ i, IsClosed (ann i) := fun i =>
    dressedSourceAdaptedCurvatureAnnulus_isClosed (D i)
  obtain ⟨E, Q, hE, hQ, hjE⟩ :=
    runningCurvatureErrorSymbol_uniform_jets_family_of_closed_support ann hclosed
      (fun i => (S i).cut) (fun i => (S i).linear) (fun i => (S i).quadratic)
      (fun i => (S i).ratio) δ A B Kc R hδ hA hB hKc hR
      (fun i => (hS i).cut_smooth) (fun i => (hS i).linear_smooth)
      (fun i => (hS i).quadratic_smooth) (fun i => (hS i).cut_support)
      (fun i q u v => (hS i).cut_jets q u v)
      (fun i q hq => (hS i).denominator q hq)
      (fun i => (hS i).ratio_nonneg) (fun i => (hS i).ratio_le_one)
      (fun i => (hS i).ratio_small)
  obtain ⟨P, T, hP, hT, hpow⟩ := adaptedInfraredMomentumPower_ballJets a b hρ.le
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) ρ) (isCompact_closedBall _ _)
    (P * E) (2 * (T + Q)) (mul_pos hP hE) (by positivity)
  refine ⟨C, c, hC, hc, ?_⟩
  intro i w
  let f := (S i).error
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (runningCurvatureErrorSymbol _ _ _ _)
    exact runningCurvatureErrorSymbol_contDiff_of_closed_support (hclosed i)
      (hS i).cut_smooth (hS i).linear_smooth (hS i).quadratic_smooth
      (S i).ratio (hS i).cut_support (fun q hq =>
      ((hS i).nonzero hδ q hq))
  have hfJets : AdaptedBallJets f E Q ρ := by
    intro q hq u v
    exact hjE i q u v
  have hprod := adaptedBallJets_mul (infraredMomentumPower_contDiff a b) hf
    hP hT hE hQ hpow hfJets
  have hsupp : Function.support (fun q => infraredMomentumPower a b q * f q) ⊆
      Metric.closedBall (0 : ℝ × ℝ) ρ := by
    intro q hq
    have hne : f q ≠ 0 := by
      intro hz
      exact hq (by simp [hz])
    have han := runningCurvatureErrorSymbol_support_subset_of_closed_support
      (S i).ratio (hS i).cut_support hne
    simpa only [Metric.mem_closedBall, dist_zero_right] using hball i q han
  have hjprod (u v : ℕ) (q : ℝ × ℝ) :
      ‖shellMultiPartial (fun q => infraredMomentumPower a b q * f q) (u, v) q‖ ≤
        (P * E) * (2 * (T + Q)) ^ (u + v) *
          (Nat.factorial (u + v) : ℝ) ^ 2 := by
    by_cases hq : ‖q‖ ≤ ρ
    · exact hprod q hq u v
    · have hq' : q ∉ Metric.closedBall (0 : ℝ × ℝ) ρ := by simpa using hq
      have hz : (fun q => infraredMomentumPower a b q * f q) =ᶠ[𝓝 q]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [(Metric.isClosed_closedBall :
          IsClosed (Metric.closedBall (0 : ℝ × ℝ) ρ)).isOpen_compl.mem_nhds hq'] with z hz
        exact Function.notMem_support.mp (fun h => hz (hsupp h))
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) u
        (infraredDirectionalJet_congr (0, 1) v hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
      positivity
  apply hdec _ ((infraredMomentumPower_contDiff a b).mul hf) hsupp
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjprod n 0 q
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjprod 0 n q

end TiltedIsing.Impl.RG
