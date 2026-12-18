-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellRunningPeriodization
import Mathlib.Tactic

/-! # Full mass of the actual sampled planar child on the quotient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped ENNReal

private theorem sampledRunning_positionWeight_cast
    {n m : ℕ} (h : n = m) (κ s : ℝ) (x : Fin m → ℤ × ℤ) :
    jetPositionWeight κ s (x ∘ Fin.cast h) = jetPositionWeight κ s x := by
  cases h
  rfl

private theorem sampledRunning_quotientWeight_cast
    (Γ : AddSubgroup (ℤ × ℤ)) {n m : ℕ} (h : n = m) (κ s : ℝ)
    (x : Fin m → (ℤ × ℤ) ⧸ Γ) :
    finiteVolumeJetBBFPositionWeight Γ κ s (x ∘ Fin.cast h) =
      finiteVolumeJetBBFPositionWeight Γ κ s x := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A fixed-tuple estimate for the actual running field gives a normally
summed planar child in the physical comparison units, then the same
three-quarter scale bound after full periodization. The evaluation uses
the support's source disc and the signed fibre includes the physical leg
phases (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_periodizedRunningMass_of_fixedMarkGrowth
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ)
    {g B R : ℝ} (hg : 0 ≤ g) (hg' : g ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (hB : 0 ≤ B) (hR : 0 < R)
    (r : Finset CoefficientRgEdge → ℝ) (hr : ∀ E, 0 < r E)
    (hpack : ∀ E, (E.card : ℝ) * r E ≤ R / 2) :
    let X := Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)
    let s := infraredScale D.shell
    let F (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (z : X) :=
      sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField kernel D.shell.p) j A z.1.val
          (fun i => (z.2 i).1) (fun i => (z.2 i).2)
    let K (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (z : X) :=
      hmsosSampledShell_runningChild D shells H V₀ kernel j z.1.val ρ A z.2
    let W (j : ℕ) (z : X) := jetPositionWeight κ (s j) (fun i => (z.2 i).2)
    let w (j : ℕ) (z : X) {m : ℕ} (e : Fin m → CoefficientRgEdge) :=
      let α := fun i => (z.2 i).1
      let x := fun i => (z.2 i).2
      let src := fun i => selectedPatchFourierCoord (e i).1
      (ρ ^ z.1.val * (s j) ^ ((z.1.val : ℝ) / 2 - 1) *
        ((s j) ^ jetWordOrder α *
          Real.exp (κ * Real.sqrt (s j *
            Metric.diam (Set.range (fun k => rgIntegerDisplacement (x k)) ∪
              Set.range (fun k => rgIntegerDisplacement (src k)))))) /
        (z.1.val.factorial : ℝ)) * ‖coefficientRgSourceTupleReadout (fun E A => F j E A z) e‖
    (∀ j E z, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => F j E A z) p 0
      (ENNReal.ofReal (r E))) →
    (∀ j m, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      Summable (fun z => w j z e) ∧ (∑' z, w j z e) * R ^ m ≤ g ^ j * B) →
    ∀ j E (A : CoefficientRgFiniteSource E), ‖A‖ < r E →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) (χ : X → ℂ), (∀ z, ‖χ z‖ = 1) →
      let Y := Σ n : {n : ℕ // 2 ≤ n}, Fin n.val → JetLeg × ((ℤ × ℤ) ⧸ Γ)
      let project : X → Y := hmsosSampledShell_projectRunningWord Γ
      let P (q : Y) := ∑' z : project ⁻¹' {q}, χ z.val * K j E A z.val
      let Q (q : Y) := finiteVolumeJetBBFPositionWeight Γ κ (s j) (fun i => (q.2 i).2)
      Summable (fun z => W j z * ‖K j E A z‖) ∧
      (∀ q : Y, Summable (fun z : project ⁻¹' {q} => ‖χ z.val * K j E A z.val‖)) ∧
      Summable (fun q => Q q * ‖P q‖) ∧
      (∑' q, Q q * ‖P q‖) ≤ 2 * (D.shell.dStar.val * B) * dyadicWeight (3 / 4) j := by
  intro X s F K W w hAnalytic hMass j E A hA Γ χ hχ Y project P Q
  obtain ⟨p, hp, hsum, hbound⟩ := hmsosSampledShell_runningDegreeReserve_of_fixedMarkGrowth
    D shells H V₀ kernel hρ hκ hg hg' hB hR r hr hpack hAnalytic hMass j E
  let m (z : X) (n : ℕ) := p z n (fun _ => A)
  let major (zn : X × ℕ) := W j zn.1 * ‖p zn.1 zn.2‖ * (r E) ^ zn.2
  have hW (z : X) : 0 ≤ W j z := (Real.exp_pos _).le
  have hm (z : X) (n : ℕ) : W j z * ‖m z n‖ ≤ major (z, n) := by
    have h := (p z n).le_opNorm (fun _ => A)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    unfold major
    exact (mul_le_mul_of_nonneg_left h (hW z)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA.le _)
        (mul_nonneg (hW z) (norm_nonneg _)))
  have hball : A ∈ Metric.eball 0 (ENNReal.ofReal (r E)) := by
    simpa only [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hA
  have hK (z : X) : HasSum (m z) (K j E A z) := by
    simpa only [m, zero_add] using (hp z).hasSum hball
  have hN (z : X) : Summable (fun n => ‖m z n‖) := by
    have hz : 1 ≤ W j z := Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    exact (hsum.prod_factor z).of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
      (le_mul_of_one_le_left (norm_nonneg _) hz).trans (hm z n)
  have hMaj (z : X) : W j z * ‖K j E A z‖ ≤ ∑' n, major (z, n) := by
    rw [← (hK z).tsum_eq]
    calc
      _ ≤ W j z * ∑' n, ‖m z n‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hN z)) (hW z)
      _ ≤ _ := by
        rw [← tsum_mul_left]
        exact ((hN z).mul_left _).tsum_le_tsum (hm z) (hsum.prod_factor z)
  have hweighted : Summable (fun z => W j z * ‖K j E A z‖) :=
    hsum.prod.of_nonneg_of_le (fun z => mul_nonneg (hW z) (norm_nonneg _)) hMaj
  have hJ : 0 ≤ s j := (div_pos D.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ j)).le
  let empty : Fin 0 → ℤ × ℤ := Fin.elim0
  have hempty : (fun i => (empty i : (ℤ × ℤ) ⧸ Γ)) = Fin.elim0 := funext (fun i => i.elim0)
  have hperiod := hmsosSampledShell_runningPeriodization_mass_le Γ empty
    hκ hJ (K j E A) χ hχ
      (by simpa only [empty, Fin.elim0_append, sampledRunning_positionWeight_cast, W] using hweighted)
  refine ⟨hweighted, hperiod.1, ?_, ?_⟩
  · simpa only [hempty, Fin.elim0_append, sampledRunning_quotientWeight_cast, Q] using hperiod.2.1
  · calc
      _ ≤ ∑' z, W j z * ‖K j E A z‖ := by
        simpa only [hempty, empty, Fin.elim0_append, sampledRunning_positionWeight_cast,
          sampledRunning_quotientWeight_cast, Q, W] using hperiod.2.2
      _ ≤ ∑' z, ∑' n, major (z, n) := hweighted.tsum_le_tsum hMaj hsum.prod
      _ ≤ _ := hsum.tsum_prod.symm.trans_le hbound

end TiltedIsing.Impl.Transfer

end
