-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShells
public import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter MeasureTheory
open scoped FourierTransform
open scoped Topology

/-- The physical shell cutoff at a dyadic scale for the chosen admissible profile. -/
noncomputable def referenceLatticeShellProfileCutoff
    (χ : ReferenceLatticeProfile) (h : ℤ) (q : ℝ × ℝ) : ℝ :=
  χ.chi ((2 : ℝ) ^ (-h) • q) - χ.chi ((2 : ℝ) ^ (-(h - 1)) • q)

/-- The physical shell propagator is independent of the period matrix. -/
noncomputable def referenceLatticeShellProfilePropagator
    (χ : ReferenceLatticeProfile) (h : ℤ) (ω : Bool) (q : ℝ × ℝ) : ℂ :=
  (referenceLatticeShellProfileCutoff χ h q : ℂ) / referenceDensityShellDispersion ω q

/-- Sampling the continuum shell cutoff gives the carrier shell cutoff. -/
theorem referenceLatticeShellProfileCutoff_sample (χ : ReferenceLatticeProfile)
    (h : ℤ) (q : ℤ × ℤ → ℝ × ℝ) (k : ℤ × ℤ) :
    referenceLatticeShellProfileCutoff χ h (q k) = referenceLatticeShellCutoff χ q h k := rfl

/-- Sampling the continuum shell propagator gives the carrier shell propagator. -/
theorem referenceLatticeShellProfilePropagator_sample (χ : ReferenceLatticeProfile)
    (h : ℤ) (ω : Bool) (q : ℤ × ℤ → ℝ × ℝ) (k : ℤ × ℤ) :
    referenceLatticeShellProfilePropagator χ h ω (q k) =
      referenceLatticeShellPropagator χ q h ω k := rfl

/-- Every admissible shell profile has Gevrey-two regularity. -/
theorem referenceLatticeShellProfileCutoff_gevreyTwo
    (χ : ReferenceLatticeProfile) (h : ℤ) :
    IsGevreyTwo (referenceLatticeShellProfileCutoff χ h) := by
  have h₁ := isGevreyTwo_translate_scale χ.chi χ.chi_gevreyTwo (0, 0)
    ((2 : ℝ) ^ (-h)) (zpow_pos (by norm_num) _)
  have h₂ := isGevreyTwo_translate_scale χ.chi χ.chi_gevreyTwo (0, 0)
    ((2 : ℝ) ^ (-(h - 1))) (zpow_pos (by norm_num) _)
  have hh := isGevreyTwo_sub h₁ h₂
  convert hh using 1
  funext q
  simp [referenceLatticeShellProfileCutoff, show ((0, 0) : ℝ × ℝ) = 0 from rfl]

/-- The honeycomb profile recovers the established square-shell definition. -/
theorem referenceLatticeShellProfileCutoff_honeycomb (h : ℤ) :
    referenceLatticeShellProfileCutoff referenceLatticeHoneycombProfile h =
      referenceDensityShellProfileCutoff h := rfl

/-- At unit scale the shell cutoff is the difference of two profile samples. -/
theorem referenceLatticeShellProfileCutoff_zeroScale (χ : ReferenceLatticeProfile)
    (q : ℝ × ℝ) :
    referenceLatticeShellProfileCutoff χ 0 q = χ.chi q - χ.chi ((2 : ℝ) • q) := by
  simp [referenceLatticeShellProfileCutoff]

/-- The unit shell cutoff vanishes below its inner annulus. -/
theorem referenceLatticeShellProfileCutoff_zero_below (χ : ReferenceLatticeProfile)
    (q : ℝ × ℝ) (hq : momentumNorm q ≤ 1 / 2) :
    referenceLatticeShellProfileCutoff χ 0 q = 0 := by
  rw [referenceLatticeShellProfileCutoff_zeroScale]
  have hq1 : momentumNorm q ≤ 1 := by linarith
  have h2q : momentumNorm ((2 : ℝ) • q) ≤ 1 := by
    change momentumNorm (2 * q.1, 2 * q.2) ≤ 1
    rw [momentumNorm_scale q 2 (by norm_num)]
    nlinarith [momentumNorm_nonneg q]
  rw [χ.chi_one q hq1, χ.chi_one ((2 : ℝ) • q) h2q]
  ring

/-- The unit shell cutoff vanishes beyond its outer annulus. -/
theorem referenceLatticeShellProfileCutoff_zero_above (χ : ReferenceLatticeProfile)
    (q : ℝ × ℝ) (hq : 2 ≤ momentumNorm q) :
    referenceLatticeShellProfileCutoff χ 0 q = 0 := by
  rw [referenceLatticeShellProfileCutoff_zeroScale]
  have h2q : 2 ≤ momentumNorm ((2 : ℝ) • q) := by
    change 2 ≤ momentumNorm (2 * q.1, 2 * q.2)
    rw [momentumNorm_scale q 2 (by norm_num)]
    nlinarith [momentumNorm_nonneg q]
  rw [χ.chi_zero q hq, χ.chi_zero ((2 : ℝ) • q) h2q]
  ring

/-- The shell cutoff is even for every admissible profile. -/
theorem referenceLatticeShellProfileCutoff_even (χ : ReferenceLatticeProfile)
    (h : ℤ) (q : ℝ × ℝ) :
    referenceLatticeShellProfileCutoff χ h (-q) =
      referenceLatticeShellProfileCutoff χ h q := by
  simp only [referenceLatticeShellProfileCutoff, smul_neg, χ.chi_even]

/-- The planar shell propagator is odd for every admissible profile. -/
theorem referenceLatticeShellProfilePropagator_odd (χ : ReferenceLatticeProfile)
    (h : ℤ) (ω : Bool) (q : ℝ × ℝ) :
    referenceLatticeShellProfilePropagator χ h ω (-q) =
      -referenceLatticeShellProfilePropagator χ h ω q := by
  have hd : referenceDensityShellDispersion ω (-q) =
      -referenceDensityShellDispersion ω q := by
    rw [referenceDensityShellDispersion_eq_linearMap ω]
    simp
  simp only [referenceLatticeShellProfilePropagator,
    referenceLatticeShellProfileCutoff_even, hd, div_neg]

/-- Dyadic scaling reduces every planar shell propagator to the unit shell. -/
theorem referenceLatticeShellProfilePropagator_rescale (χ : ReferenceLatticeProfile)
    (h : ℤ) (ω : Bool) (q : ℝ × ℝ) :
    referenceLatticeShellProfilePropagator χ h ω q =
      ((2 : ℝ) ^ (-h) : ℂ) * referenceLatticeShellProfilePropagator χ 0 ω
        ((2 : ℝ) ^ (-h) • q) := by
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hprev : (2 : ℝ) ^ (-(h - 1)) = 2 * s := by
    dsimp [s]
    have he : -(h - 1) = -h + 1 := by omega
    rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hcut : referenceLatticeShellProfileCutoff χ h q =
      referenceLatticeShellProfileCutoff χ 0 (s • q) := by
    rw [referenceLatticeShellProfileCutoff, referenceLatticeShellProfileCutoff]
    congr 1
    · simp [s]
    · have hz : (2 : ℝ) ^ (-((0 : ℤ) - 1)) = 2 := by norm_num
      rw [hprev, hz, smul_smul]
  have hd : referenceDensityShellDispersion ω (s • q) =
      (s : ℂ) * referenceDensityShellDispersion ω q := by
    cases ω <;>
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul] <;> ring
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [referenceLatticeShellProfilePropagator, referenceLatticeShellProfilePropagator,
    hcut, hd]
  by_cases hq : referenceDensityShellDispersion ω q = 0
  · simp [hq]
  · field_simp [hsC, hq]
    simp [s]
    ring

/-- The unit shell propagator is smooth across the Dirac singularity. -/
theorem referenceLatticeShellProfilePropagator_zero_contDiff
    (χ : ReferenceLatticeProfile) (chirality : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (referenceLatticeShellProfilePropagator χ 0 chirality) := by
  let D := referenceDensityShellDispersionLinearMap chirality
  let U : Set (ℝ × ℝ) := {q | 0 < momentumNorm q}
  let V : Set (ℝ × ℝ) := {q | momentumNorm q < 1 / 2} ∪
    {q | 2 < momentumNorm q}
  have hnorm : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_Ioi.preimage hnorm
  have hVopen : IsOpen V := by
    dsimp [V]
    exact (isOpen_Iio.preimage hnorm).union (isOpen_Ioi.preimage hnorm)
  have hcover : U ∪ V = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      by_cases hq : 0 < momentumNorm q
      · exact Or.inl hq
      · right
        left
        have hz : momentumNorm q = 0 := by
          exact le_antisymm (le_of_not_gt hq) (momentumNorm_nonneg q)
        change momentumNorm q < 1 / 2
        rw [hz]
        norm_num
  have hDne : ∀ q ∈ U, D q ≠ 0 := by
    intro q hq
    change D q ≠ 0
    have hDnorm : ‖D q‖ = momentumNorm q := by
      change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
      rw [← referenceDensityShellDispersion_eq_linearMap chirality]
      exact referenceDensityShellDispersion_norm chirality q
    apply norm_ne_zero_iff.mp
    rw [hDnorm]
    exact ne_of_gt hq
  have hcutR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (referenceLatticeShellProfileCutoff χ 0) :=
    (referenceLatticeShellProfileCutoff_gevreyTwo χ 0).1
  have hcut : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q => (referenceLatticeShellProfileCutoff χ 0 q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hcutR
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) D := D.contDiff
  let quotient : ℝ × ℝ → ℂ := fun q =>
    (referenceLatticeShellProfileCutoff χ 0 q : ℂ) * (D q)⁻¹
  have hquotient : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) quotient U := by
    have hcutU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q => (referenceLatticeShellProfileCutoff χ 0 q : ℂ)) U :=
      hcut.contDiffOn.mono (Set.subset_univ U)
    have hDU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) D U := hD.contDiffOn.mono (Set.subset_univ U)
    exact hcutU.mul (hDU.inv (fun q hq => hDne q hq))
  have hOnU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (referenceLatticeShellProfilePropagator χ 0 chirality) U := by
    apply hquotient.congr
    intro q hq
    rw [referenceLatticeShellProfilePropagator,
      referenceDensityShellDispersion_eq_linearMap]
    exact div_eq_mul_inv _ _
  have hzeroOnV : ∀ q ∈ V,
      referenceLatticeShellProfilePropagator χ 0 chirality q = 0 := by
    intro q hq
    rcases hq with hlow | hhigh
    · have hcut0 := referenceLatticeShellProfileCutoff_zero_below χ q hlow.le
      simp [referenceLatticeShellProfilePropagator, hcut0]
    · have hcut0 := referenceLatticeShellProfileCutoff_zero_above χ q hhigh.le
      simp [referenceLatticeShellProfilePropagator, hcut0]
  have hOnV : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (referenceLatticeShellProfilePropagator χ 0 chirality) V := by
    apply (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro q hq
    exact hzeroOnV q hq
  exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hUopen hVopen

/-- Gevrey-two coordinate bounds for the unit shell propagator. -/
theorem referenceLatticeShellProfilePropagator_zero_coordinate_jets
    (χ : ReferenceLatticeProfile) (chirality : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ q a b,
      ‖shellMultiPartial (referenceLatticeShellProfilePropagator χ 0 chirality) (a, b) q‖ ≤
        A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hcutjet⟩ :=
    (isGevreyTwo_ofReal (referenceLatticeShellProfileCutoff_gevreyTwo χ 0)).2
  let D := referenceDensityShellDispersionLinearMap chirality
  let U : Set (ℝ × ℝ) := {q | D q ≠ 0}
  have hnorm : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hUopen : IsOpen U :=
    isOpen_ne_fun D.continuous continuous_const
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) D := D.contDiff
  have hcut : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q => (referenceLatticeShellProfileCutoff χ 0 q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (referenceLatticeShellProfileCutoff_gevreyTwo χ 0).1
  let A₁ : ℝ := 2 * ‖D‖ + 1
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  let R₁ : ℝ := 4 * (1 + 2 * A₁)
  have hR₁ : 0 < R₁ := by dsimp [R₁]; positivity
  let S : ℝ := max B₀ R₁
  have hS : 0 < S := lt_of_lt_of_le hB₀ (le_max_left _ _)
  refine ⟨A₀ * 2, 2 * S, mul_pos hA₀ (by norm_num), mul_pos (by norm_num) hS, ?_⟩
  intro q a b
  by_cases hann : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2
  · have hqnorm : ‖q‖ ≤ 2 := (momentumProductNorm_le q).trans hann.2
    have hqU : q ∈ U := by
      change D q ≠ 0
      have hDnorm : ‖D q‖ = momentumNorm q := by
        change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
        rw [← referenceDensityShellDispersion_eq_linearMap chirality]
        exact referenceDensityShellDispersion_norm chirality q
      apply norm_ne_zero_iff.mp
      rw [hDnorm]
      exact ne_of_gt (by linarith [hann.1])
    have hcutJet : ∀ i j,
        ‖shellMultiPartial (fun y =>
          (referenceLatticeShellProfileCutoff χ 0 y : ℂ)) (i, j) q‖ ≤
          A₀ * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      have h := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        hcut.contDiffOn q (Set.mem_univ q) i j).trans (hcutjet (i + j) q)
      exact h.trans (by gcongr; exact le_max_left B₀ R₁)
    have hDjet : ∀ i j,
        ‖shellMultiPartial D (i, j) q‖ ≤
          A₁ * 1 ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      simpa [A₁] using infrared_linear_coordinate_jets D q hqnorm i j
    have hDlower : (1 / 2 : ℝ) ≤ ‖D q‖ := by
      have hDnorm : ‖D q‖ = momentumNorm q := by
        change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
        rw [← referenceDensityShellDispersion_eq_linearMap chirality]
        exact referenceDensityShellDispersion_norm chirality q
      rw [hDnorm]
      exact hann.1
    have hinv := shellMultiPartial_inverse_gevreyTwo hUopen D.contDiff.contDiffOn
      (fun x hx => hx) q hqU (1 / 2) A₁ 1 (by norm_num) hA₁ (by norm_num)
      hDlower hDjet
    have hinvJet : ∀ i j,
        ‖shellMultiPartial (fun y => (D y)⁻¹) (i, j) q‖ ≤
          2 * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      have h := hinv i j
      have hR : R₁ = 4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁) := by
        norm_num [R₁, A₁]
      have hscale : 4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁) ≤ S := by
        rw [← hR]
        exact le_max_right B₀ R₁
      have hscale' : (1 / 2 : ℝ)⁻¹ ≤ 2 := by norm_num
      have hpow : (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) ≤
          S ^ (i + j) := pow_le_pow_left₀ (by positivity) hscale (i + j)
      have hinner : (1 / 2 : ℝ)⁻¹ *
          (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) ≤
          2 * S ^ (i + j) := by
        calc
          _ ≤ (1 / 2 : ℝ)⁻¹ * S ^ (i + j) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 2 * S ^ (i + j) :=
            mul_le_mul_of_nonneg_right hscale' (pow_nonneg hS.le _)
      have h' : (1 / 2 : ℝ)⁻¹ *
          (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) *
          (Nat.factorial (i + j) : ℝ) ^ 2 ≤
          2 * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right hinner (by positivity)
      exact h.trans h'
    have hmul := shellMultiPartial_mul_gevreyTwo_bound hUopen
      (hcut.contDiffOn.mono (Set.subset_univ U))
      (D.contDiff.contDiffOn.inv (fun x hx => hx)) q hqU A₀ 2 S
      hA₀.le (by norm_num) hS.le hcutJet hinvJet a b
    have hEq : referenceLatticeShellProfilePropagator χ 0 chirality =
        (fun y => (referenceLatticeShellProfileCutoff χ 0 y : ℂ) * (D y)⁻¹) := by
      funext y
      change (referenceLatticeShellProfileCutoff χ 0 y : ℂ) /
        referenceDensityShellDispersion chirality y =
          (referenceLatticeShellProfileCutoff χ 0 y : ℂ) * (D y)⁻¹
      rw [referenceDensityShellDispersion_eq_linearMap chirality]
      rfl
    rw [hEq]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  · have houtside : momentumNorm q < 1 / 2 ∨ 2 < momentumNorm q := by
      rcases not_and_or.mp hann with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    have hzero : referenceLatticeShellProfilePropagator χ 0 chirality =ᶠ[𝓝 q]
        fun _ => (0 : ℂ) := by
      rcases houtside with hlow | hhigh
      · have hevent : {y : ℝ × ℝ | momentumNorm y < 1 / 2} ∈ 𝓝 q :=
          (isOpen_Iio.preimage hnorm).mem_nhds hlow
        filter_upwards [hevent] with y hy
        simp [referenceLatticeShellProfilePropagator,
          referenceLatticeShellProfileCutoff_zero_below χ y hy.le]
      · have hevent : {y : ℝ × ℝ | 2 < momentumNorm y} ∈ 𝓝 q :=
          (isOpen_Ioi.preimage hnorm).mem_nhds hhigh
        filter_upwards [hevent] with y hy
        simp [referenceLatticeShellProfilePropagator,
          referenceLatticeShellProfileCutoff_zero_above χ y hy.le]
    have hzeroJet :
        shellMultiPartial (referenceLatticeShellProfilePropagator χ 0 chirality) (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hzero)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzeroJet, norm_zero]
    positivity

/-- Fourier decay for the unit shell with a fixed admissible profile. -/
theorem referenceLatticeShellProfilePropagator_zero_fourier_decay_chirality
    (χ : ReferenceLatticeProfile) (chirality : Bool) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (referenceLatticeShellProfilePropagator χ 0 chirality) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨A, B, hA, hB, hjet⟩ :=
    referenceLatticeShellProfilePropagator_zero_coordinate_jets χ chirality
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 2) (isCompact_closedBall _ _) A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro w
  apply hdec _ (referenceLatticeShellProfilePropagator_zero_contDiff χ chirality)
  · intro q hq
    by_contra hball
    have hrad : 2 < momentumNorm q := by
      have hnorm : 2 < ‖q‖ := lt_of_not_ge (by
        intro hnorm
        exact hball (by
          simpa [Metric.mem_closedBall, dist_zero_right] using hnorm))
      exact lt_of_lt_of_le hnorm (momentumProductNorm_le q)
    have hzero := referenceLatticeShellProfileCutoff_zero_above χ q hrad.le
    apply hq
    simp [referenceLatticeShellProfilePropagator, hzero]
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjet q n 0
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjet q 0 n

/-- Fourier transforms of both unit shell profiles have a common Gevrey-two stretched exponential
bound. This is the continuous estimate used before torus periodization. -/
theorem referenceLatticeShellProfilePropagator_zero_fourier_decay (χ : ReferenceLatticeProfile) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ chirality w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (referenceLatticeShellProfilePropagator χ 0 chirality) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨Ctrue, ctrue, hCtrue, hctrue, hdecTrue⟩ :=
    referenceLatticeShellProfilePropagator_zero_fourier_decay_chirality χ true
  obtain ⟨Cfalse, cfalse, hCfalse, hcfalse, hdecFalse⟩ :=
    referenceLatticeShellProfilePropagator_zero_fourier_decay_chirality χ false
  refine ⟨max Ctrue Cfalse, min ctrue cfalse,
    lt_of_lt_of_le hCtrue (le_max_left _ _), lt_min hctrue hcfalse, ?_⟩
  intro chirality w
  cases chirality
  · have h := hdecFalse w
    have hc : min ctrue cfalse ≤ cfalse := min_le_right _ _
    have he : Real.exp (-cfalse * Real.sqrt ‖w‖) ≤
        Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg ‖w‖]
    calc
      _ ≤ Cfalse * Real.exp (-cfalse * Real.sqrt ‖w‖) := h
      _ ≤ max Ctrue Cfalse * Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
        exact mul_le_mul (le_max_right _ _) he (Real.exp_nonneg _) (by positivity)
  · have h := hdecTrue w
    have hc : min ctrue cfalse ≤ ctrue := min_le_left _ _
    have he : Real.exp (-ctrue * Real.sqrt ‖w‖) ≤
        Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg ‖w‖]
    calc
      _ ≤ Ctrue * Real.exp (-ctrue * Real.sqrt ‖w‖) := h
      _ ≤ max Ctrue Cfalse * Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
        exact mul_le_mul (le_max_left _ _) he (Real.exp_nonneg _) (by positivity)

/-- The inverse Fourier transform of a unit shell propagator has stretched-exponential decay.
This is the continuous kernel estimate preceding the torus image sum. -/
theorem referenceLatticeShellProfilePropagator_zero_inverse_fourier_decay (χ : ReferenceLatticeProfile) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ chirality x,
      ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ 0 chirality) x‖ ≤
          C * Real.exp (-c * Real.sqrt (momentumNorm x)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ :=
    referenceLatticeShellProfilePropagator_zero_fourier_decay χ
  let B : ℝ := 2 * Real.pi * Real.sqrt 2
  let C : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * C₀
  let c : ℝ := c₀ / Real.sqrt B
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, hC, hc, ?_⟩
  intro chirality x
  have h := infrared_scaledInverse_bound hC₀ hc₀ (hdec chirality) 1
    (by norm_num) 0 x
  simpa [C, c, B] using h

/-- The planar shell kernel has stretched exponential decay at every dyadic scale. -/
theorem referenceLatticeShellProfilePropagator_inverse_fourier_decay
    (χ : ReferenceLatticeProfile) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h chirality x,
      ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h chirality) x‖ ≤
          C * (2 : ℝ) ^ h * Real.exp
            (-c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ :=
    referenceLatticeShellProfilePropagator_zero_inverse_fourier_decay χ
  refine ⟨C₀, c₀, hC₀, hc₀, ?_⟩
  intro h chirality x
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsinvpos : 0 < s⁻¹ := inv_pos.mpr hs
  have hres := shellInverseFourierInterpolation_rescale
    (referenceLatticeShellProfilePropagator χ 0 chirality) s hs (s⁻¹ • x)
  have hsymbol : (fun q => (s : ℂ) *
      referenceLatticeShellProfilePropagator χ 0 chirality (s • q)) =
      referenceLatticeShellProfilePropagator χ h chirality := by
    funext q
    simpa [s] using
      (referenceLatticeShellProfilePropagator_rescale χ h chirality q).symm
  have harg : s • (s⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hsymbol, harg] at hres
  have hnorm : momentumNorm (s⁻¹ • x) = s⁻¹ * momentumNorm x := by
    change momentumNorm (s⁻¹ * x.1, s⁻¹ * x.2) = _
    exact momentumNorm_scale x s⁻¹ hsinvpos
  have hscale : s⁻¹ = (2 : ℝ) ^ h := by
    dsimp [s]
    rw [← zpow_neg]
    congr 1
    omega
  have hcomplexNorm : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hnormEq : ‖shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator χ 0 chirality) (s⁻¹ • x)‖ =
      s * ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h chirality) x‖ := by
    rw [hres, norm_mul, hcomplexNorm]
  have hbase := hdec chirality (s⁻¹ • x)
  rw [hnorm] at hbase
  rw [hnormEq] at hbase
  have hbound : ‖shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator χ h chirality) x‖ ≤
      C₀ * s⁻¹ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x)) := by
    have hdiv : ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h chirality) x‖ ≤
        (C₀ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x))) / s :=
      (le_div_iff₀ hs).2 (by simpa [mul_comm] using hbase)
    calc
      _ ≤ _ := hdiv
      _ = C₀ * s⁻¹ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x)) := by ring
  simpa [hscale] using hbound

end TiltedIsing.Impl.RG
