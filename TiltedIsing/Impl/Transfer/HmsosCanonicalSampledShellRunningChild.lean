-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellChildSeries
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellFixedSourceMass
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import Mathlib.Tactic

/-! # Analytic masses of the running physical source child -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped ENNReal

/-- The complete, degree-normalized incoming mixed coefficient of the
actual sampled recursion. The derivative-field powers belong to the
word mass. The ordinary translation-invariant endpoint is separate
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_runningChild
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j f : ℕ) (ρ : ℝ) {E : Finset CoefficientRgEdge}
    (A : CoefficientRgFiniteSource E) (z : Fin f → JetLeg × (ℤ × ℤ)) : ℂ :=
  let s := infraredScale D.shell j
  let α := fun i => (z i).1
  (((ρ ^ f * (Real.sqrt s) ^ f / (f.factorial : ℝ) : ℝ) : ℂ) *
    (s : ℂ) ^ jetWordOrder α) *
      sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField kernel D.shell.p) j A f α (fun i => (z i).2)

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-tuple mixed estimate for the actual running planar
coefficient supplies a joint analytic majorant at every degree and
scale. Each fixed-tuple input includes its physical source locations.
The normal convergence uses the field diameter that is dominated by
every such marked diameter, and the coefficients still retain their
signs. The radius choice only depends on the selected support and
Taylor constant (the proof of Theorem 5.34 [`thm:bulk-source-functional`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_runningChildSeries_of_markedMass
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j f : ℕ) (ρ : ℝ) {E : Finset CoefficientRgEdge} {C B R κ : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R) (hκ : 0 ≤ κ)
    (hRate : ((E.card : ℝ) * C) * R ≤ 1 / 2) :
    let K := hmsosSampledShell_runningChild D shells H V₀ kernel j f ρ (E := E)
    let s := infraredScale D.shell j
    let X := Fin f → JetLeg × (ℤ × ℤ)
    let W (z : X) := jetPositionWeight κ s (fun i => (z i).2)
    (∀ z : X, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => K A z) p 0 (ENNReal.ofReal R)) →
    (∀ m (e : Fin m → E),
      let src i := selectedPatchFourierCoord (e i).val.1
      let a (z : X) := jetPositionWeight κ s (Fin.append src (fun i => (z i).2)) *
        ‖coefficientRgSourceTaylorReadout (fun A => K A z) e‖
      Summable a ∧ ∑' z, a z ≤ B * C ^ m) →
    ∃ p : X → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      (∀ z, HasFPowerSeriesOnBall (fun A => K A z) (p z) 0 (ENNReal.ofReal R)) ∧
      (Summable fun zm : X × ℕ => W zm.1 * ‖p zm.1 zm.2‖ * R ^ zm.2) ∧
      (∑' zm : X × ℕ, W zm.1 * ‖p zm.1 zm.2‖ * R ^ zm.2) ≤ 2 * B := by
  intro K s X W hrows hmass
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ j)).le
  have hW (z : X) : 1 ≤ W z :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hmono (m : ℕ) (e : Fin m → E) (z : X) :
      W z ≤ jetPositionWeight κ s
        (Fin.append (fun i => selectedPatchFourierCoord (e i).val.1) (fun i => (z i).2)) := by
    let y := Fin.append (fun i => selectedPatchFourierCoord (e i).val.1) (fun i => (z i).2)
    simpa only [W, y, Function.comp_def, Fin.append_right] using
      (jetPositionWeight_comap_le y (Fin.natAdd m) hκ hs)
  refine ⟨_, hmsosSampledShell_childSeries_of_fixedTupleMass K W hW hC hB hR hRate hrows ?_⟩
  intro m e
  let a (z : X) := W z * ‖coefficientRgSourceTaylorReadout (fun A => K A z) e‖
  obtain ⟨hsum, hbound⟩ := hmass m e
  have hle (z : X) := mul_le_mul_of_nonneg_right (hmono m e z)
    (norm_nonneg (coefficientRgSourceTaylorReadout (fun A => K A z) e))
  have ha : Summable a := hsum.of_nonneg_of_le (fun z =>
    mul_nonneg (zero_le_one.trans (hW z)) (norm_nonneg _)) hle
  exact ⟨ha, (ha.tsum_le_tsum hle hsum).trans hbound⟩

set_option backward.isDefEq.respectTransparency false in
/-- The running child mass equals one power of the shell scale times the
inverse-length coefficient mass in the bulk marked-word budget. Both
weights use the same reflected physical source sites, jet factors and
fermion factorial (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_runningChildMass_eq_scale_mul_dimensional
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j f : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) {E : Finset CoefficientRgEdge}
    (κ : ℝ) {m : ℕ} (e : Fin m → E) (z : Fin f → JetLeg × (ℤ × ℤ)) :
    let s := infraredScale D.shell j
    let α := fun i => (z i).1
    let x := fun i => (z i).2
    let src := fun i => selectedPatchFourierCoord (e i).val.1
    let F (A : CoefficientRgFiniteSource E) :=
      sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField kernel D.shell.p) j A f α x
    AnalyticAt ℂ F 0 →
    jetPositionWeight κ s (Fin.append src x) *
        ‖coefficientRgSourceTaylorReadout
          (fun A => hmsosSampledShell_runningChild D shells H V₀ kernel j f ρ A z) e‖ =
      s * (ρ ^ f * s ^ ((f : ℝ) / 2 - 1) *
        (s ^ jetWordOrder α *
          Real.exp (κ * Real.sqrt (s *
            Metric.diam (Set.range (fun k => rgIntegerDisplacement (x k)) ∪
              Set.range (fun k => rgIntegerDisplacement (src k)))))) /
        (f.factorial : ℝ) * ‖coefficientRgSourceTaylorReadout F e‖) := by
  intro s α x src F hF
  let a := (ρ ^ f * (Real.sqrt s) ^ f / (f.factorial : ℝ) : ℝ) * s ^ jetWordOrder α
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have he : (fun A => hmsosSampledShell_runningChild D shells H V₀ kernel j f ρ A z) =
      fun A => (a : ℂ) • F A := by
    funext A
    simp [hmsosSampledShell_runningChild, a, s, α, x, F, smul_eq_mul]
  have hread : coefficientRgSourceTaylorReadout (fun A => (a : ℂ) • F A) e =
      (a : ℂ) * coefficientRgSourceTaylorReadout F e := by
    unfold coefficientRgSourceTaylorReadout
    rw [iteratedFDeriv_const_smul_apply' hF.contDiffAt]
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [he, hread, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, jetPositionWeight,
    shell_fixedSources_diameter_eq x src]
  have hpow : (Real.sqrt s) ^ f = s * s ^ ((f : ℝ) / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le]
    calc
      _ = s ^ (1 + ((f : ℝ) / 2 - 1)) := by
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hs, Real.rpow_one]
  simp only [a, hpow, Function.comp_def]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem sampledRunningChild_tupleReadout_eq
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j f : ℕ) (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ)
    {E : Finset CoefficientRgEdge} {R : ℝ≥0∞}
    {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ}
    {m : ℕ} (e : Fin m → E) :
    let G (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F) :=
      sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField kernel D.shell.p) j A f α x
    HasFPowerSeriesOnBall (G E) p 0 R →
    coefficientRgSourceTupleReadout G (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (G E) e := by
  intro G hG
  let F := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  have hF : F ⊆ E := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (e i).property
  let u (i : Fin m) : F := ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let L := coefficientRgSourceExtendTo F E
  have hCompat (A : CoefficientRgFiniteSource F) : G F A = G E (L A) := by
    have h := sourceRGSourceFieldDifference_comp D shells H V₀ _ _
      (coefficientRgSourceExtend hF) (coefficientRgFirstStepSourceField_extend kernel D.shell.p hF) j A
    exact (congrFun (congrFun (congrFun h f) α) x).symm
  exact coefficientRgSourceTaylorReadout_eq_of_extension L Metric.isOpen_eball
    (Metric.mem_eball_self hG.r_pos) hG.analyticOnNhd.contDiffOn_of_completeSpace
    (Filter.Eventually.of_forall hCompat) u e (fun i => coefficientRgSourceExtendTo_single hF (u i))

set_option backward.isDefEq.respectTransparency false in
/-- From an inverse-length bound at each fixed physical source tuple,
obtain one joint majorant over all fermion degrees, positions and Taylor
orders on the support's disc. This applies at any sampled scale with
the same constants and yields the additional root factor (s_j)
from the engineering normalization (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_runningDegreeSeries_of_dimensionalMass
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) {E : Finset CoefficientRgEdge} {C B R κ : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R) (hκ : 0 ≤ κ)
    (hRate : ((E.card : ℝ) * C) * R ≤ 1 / 2) :
    let X := Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)
    let s := infraredScale D.shell j
    let F (E' : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E') (z : X) :=
      sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField kernel D.shell.p) j A z.1.val
          (fun i => (z.2 i).1) (fun i => (z.2 i).2)
    let K (A : CoefficientRgFiniteSource E) (z : X) :=
      hmsosSampledShell_runningChild D shells H V₀ kernel j z.1.val ρ A z.2
    let W (z : X) := jetPositionWeight κ s (fun i => (z.2 i).2)
    let w (z : X) m (e : Fin m → E) :=
      let α := fun i => (z.2 i).1
      let x := fun i => (z.2 i).2
      let src := fun i => selectedPatchFourierCoord (e i).val.1
      (ρ ^ z.1.val * s ^ ((z.1.val : ℝ) / 2 - 1) *
        (s ^ jetWordOrder α *
          Real.exp (κ * Real.sqrt (s *
            Metric.diam (Set.range (fun k => rgIntegerDisplacement (x k)) ∪
              Set.range (fun k => rgIntegerDisplacement (src k)))))) /
        (z.1.val.factorial : ℝ)) * ‖coefficientRgSourceTupleReadout (fun E' A => F E' A z) (Subtype.val ∘ e)‖
    (∀ z : X, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => F E A z) p 0 (ENNReal.ofReal R)) →
    (∀ m, 0 < m → ∀ e : Fin m → E, Summable (fun z => w z m e) ∧ ∑' z, w z m e ≤ B * C ^ m) →
    ∃ p : X → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      (∀ z, HasFPowerSeriesOnBall (fun A => K A z) (p z) 0 (ENNReal.ofReal R)) ∧
      (Summable fun zm : X × ℕ => W zm.1 * ‖p zm.1 zm.2‖ * R ^ zm.2) ∧
      (∑' zm : X × ℕ, W zm.1 * ‖p zm.1 zm.2‖ * R ^ zm.2) ≤ 2 * (s * B) := by
  intro X s F K W w hAnalytic hMass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hW (z : X) : 1 ≤ W z :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hK (z : X) : ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => K A z) p 0 (ENNReal.ofReal R) := by
    obtain ⟨p, hp⟩ := hAnalytic z
    let c : ℂ := ((ρ ^ z.1.val * (Real.sqrt s) ^ z.1.val / (z.1.val.factorial : ℝ) : ℝ) : ℂ) *
      (s : ℂ) ^ jetWordOrder (fun i => (z.2 i).1)
    exact ⟨c • p, hp.const_smul (c := c)⟩
  refine ⟨_, hmsosSampledShell_childSeries_of_fixedTupleMass K W hW hC
    (mul_nonneg hs.le hB) hR hRate hK ?_⟩
  intro m e
  let a (z : X) := W z * ‖coefficientRgSourceTaylorReadout (fun A => K A z) e‖
  have hReadout (z : X) :
      coefficientRgSourceTupleReadout (fun E' A => F E' A z) (Subtype.val ∘ e) =
        coefficientRgSourceTaylorReadout (fun A => F E A z) e := by
    obtain ⟨p, hp⟩ := hAnalytic z
    exact sampledRunningChild_tupleReadout_eq D shells H V₀ kernel j z.1.val
      (fun i => (z.2 i).1) (fun i => (z.2 i).2) e hp
  have hAll : Summable (fun z => w z m e) ∧ ∑' z, w z m e ≤ B * C ^ m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst m
      have hzero (z : X) : w z 0 e = 0 := by
        have hF₀ := sourceRGSourceFieldDifference_zero D shells H V₀
          (coefficientRgFirstStepSourceField kernel D.shell.p (F := E))
          (coefficientRgFirstStepSourceField_zero kernel D.shell.p E) j
        simp [w, hReadout, F, coefficientRgSourceTaylorReadout, iteratedFDeriv_zero_apply, hF₀]
      simp_rw [hzero]
      exact ⟨summable_zero, by simpa using hB⟩
    · exact hMass m hm e
  obtain ⟨hSum, hBound⟩ := hAll
  have hle (z : X) : a z ≤ s * w z m e := by
    obtain ⟨p, hp⟩ := hAnalytic z
    have hAnal := hp.analyticAt_of_mem (Metric.mem_eball_self hp.r_pos)
    let src := fun i => selectedPatchFourierCoord (e i).val.1
    let x := fun i => (z.2 i).2
    have hWle : W z ≤ jetPositionWeight κ s (Fin.append src x) := by
      simpa only [W, x, Function.comp_def, Fin.append_right] using
        (jetPositionWeight_comap_le (Fin.append src x) (Fin.natAdd m) hκ hs.le)
    refine (mul_le_mul_of_nonneg_right hWle (norm_nonneg _)).trans_eq ?_
    dsimp only [w]
    rw [hReadout]
    exact hmsosSampledShell_runningChildMass_eq_scale_mul_dimensional D shells H V₀ kernel
      j z.1.val hρ κ e z.2 hAnal
  have ha : Summable a := (hSum.mul_left s).of_nonneg_of_le
    (fun z => mul_nonneg (zero_le_one.trans (hW z)) (norm_nonneg _)) hle
  refine ⟨ha, (ha.tsum_le_tsum hle (hSum.mul_left s)).trans ?_⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left hBound hs.le

end TiltedIsing.Impl.Transfer

end
