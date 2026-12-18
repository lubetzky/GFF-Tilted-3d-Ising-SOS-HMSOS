-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrderSum
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellDegreeTail
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
import Mathlib.Tactic

/-! # The signed planar child on the finite mixed word chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Include the finite chart into the all-degree quotient chart.
This map retains all ordered positions, even on a repeated site. -/
@[expose] def hmsosSampledFiniteMixed_toQuotientWord
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} :
    HmsosSampledShellAbsoluteWord Γ d ↪
      (Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ]) where
  toFun q := ⟨⟨2 * (q.1.val + 1), by omega⟩, q.2⟩
  inj' := by
    rintro ⟨k, q⟩ ⟨l, t⟩ h
    have hkl := congrArg (fun x => x.1.val) h
    have he : k = l := Fin.ext (by dsimp only at hkl; omega)
    subst l
    exact congrArg (Sigma.mk k) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

/-- The signed periodized planar running coefficient in the ordered
polynomial convention. The complete factorial divides the raw field
once and every lift carries its own leg phase (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledFiniteMixed_planarWord
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ))
    (χ : (Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) → ℂ)
    (q : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ]) : ℂ :=
  ∑' z : hmsosSampledShell_projectRunningWord Γ ⁻¹' {q}, χ z.val *
    ((z.val.1.val.factorial : ℂ)⁻¹ * sourceRGSourceFieldDifference D shells H V₀
      (coefficientRgFirstStepSourceField kernel D.shell.p) j A z.val.1.val
        (fun i => (z.val.2 i).1) (fun i => (z.val.2 i).2))

/-- The spatially weighted complete engineering factor in the
incoming finite chart, evaluated at the planar shell scale. -/
@[expose] noncomputable def hmsosSampledFiniteMixed_spatialWeight
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (κ ρ s : ℝ)
    (q : HmsosSampledShellAbsoluteWord Γ d) : ℝ :=
  finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (q.2 i).2) *
    hmsosSampledFiniteMixedWeight Γ s ρ q

theorem hmsosSampledFiniteMixed_spatialWeight_perm
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (κ ρ s : ℝ) (k : Fin d)
    (q : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ])
    (σ : Equiv.Perm (Fin (2 * (k.val + 1)))) :
    hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s ⟨k, q ∘ σ⟩ =
      hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s ⟨k, q⟩ := by
  unfold hmsosSampledFiniteMixed_spatialWeight
  rw [hmsosSampledFiniteMixedWeight_perm Γ s ρ k q σ]
  congr 1
  unfold finiteVolumeJetBBFPositionWeight
  rw [finiteVolumeJetDiameter_eq_diam, finiteVolumeJetDiameter_eq_diam]
  let x := fun i => (q i).2
  have h : Set.range (x ∘ σ) = Set.range x := by
    rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]
  exact congrArg (fun S => Real.exp (κ * Real.sqrt (s *
    @Metric.diam Q[Γ] (finiteVolumeJetPseudoMetric Γ) S))) h

set_option backward.isDefEq.respectTransparency false in
/-- Engineering factors commute with periodization. The identity
holds on each degree fibre, so the positive norm of the restricted
planar word comes directly from the all-degree quotient estimate. -/
theorem hmsosSampledFiniteMixed_planarWord_weight
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ)) (ρ : ℝ)
    (χ : (Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) → ℂ)
    {d : ℕ} (q : HmsosSampledShellAbsoluteWord Γ d) :
    let s := infraredScale D.shell j
    let F := hmsosSampledShell_projectRunningWord Γ ⁻¹'
      {hmsosSampledFiniteMixed_toQuotientWord Γ q}
    ∑' z : F, χ z.val * hmsosSampledShell_runningChild D shells H V₀ kernel j z.val.1.val ρ A z.val.2 =
      (hmsosSampledFiniteMixedWeight Γ s ρ q : ℂ) *
        hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j A Γ χ
          (hmsosSampledFiniteMixed_toQuotientWord Γ q) := by
  intro s F
  unfold hmsosSampledFiniteMixed_planarWord
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  let w (x : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ]) :=
    ρ ^ x.1.val * (Real.sqrt s) ^ x.1.val * s ^ jetWordOrder (fun i => (x.2 i).1)
  have hq : hmsosSampledShell_projectRunningWord Γ z.val =
      hmsosSampledFiniteMixed_toQuotientWord Γ q := z.property
  have hw := congrArg w hq
  have hw' : ρ ^ z.val.1.val * (Real.sqrt s) ^ z.val.1.val *
      s ^ jetWordOrder (fun i => (z.val.2 i).1) = hmsosSampledFiniteMixedWeight Γ s ρ q := hw
  rw [← hw']
  simp only [hmsosSampledShell_runningChild, s, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  ring

/-- The three-quarter reserve on the whole quotient word space
bounds its finite restriction at the smaller degree weight. The
bound uses an injective inclusion of all retained ordered words
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixed_planarMass_le
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ} (κ ρ : ℝ) (hρ : 0 ≤ ρ)
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (χ : (Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) → ℂ) :
    let s := infraredScale D.shell j
    let Y := Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ]
    let F (r : ℝ) (q : Y) :=
      ∑' z : hmsosSampledShell_projectRunningWord Γ ⁻¹' {q}, χ z.val *
        hmsosSampledShell_runningChild D shells H V₀ kernel j z.val.1.val r A z.val.2
    let Q (q : Y) := finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (q.2 i).2)
    let P (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j A Γ χ
        (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    Summable (fun q => Q q * ‖F ρ q‖) →
    (∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ (η * ρ) s q * ‖P q‖) ≤
      ∑' q, Q q * ‖F ρ q‖ := by
  classical
  intro s Y F Q P hF
  let e := hmsosSampledFiniteMixed_toQuotientWord Γ (d := d)
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ j)).le
  have heq (q : HmsosSampledShellAbsoluteWord Γ d) :
      hmsosSampledFiniteMixed_spatialWeight Γ κ (η * ρ) s q * ‖P q‖ =
        Q (e q) * ‖F (η * ρ) (e q)‖ := by
    have h := hmsosSampledFiniteMixed_planarWord_weight D shells H V₀ kernel j A Γ (η * ρ) χ q
    change F (η * ρ) (e q) = (hmsosSampledFiniteMixedWeight Γ s (η * ρ) q : ℂ) * P q at h
    rw [h,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (hmsosSampledFiniteMixedWeight_nonneg Γ hs (mul_nonneg hη hρ) q)]
    exact mul_assoc _ _ _
  calc
    _ = ∑ q, Q (e q) * ‖F (η * ρ) (e q)‖ := Finset.sum_congr rfl (fun q _ => heq q)
    _ ≤ ∑ q, Q (e q) * ‖F ρ (e q)‖ := by
      apply Finset.sum_le_sum
      intro q _
      have h := hmsosSampledShell_periodizedRunning_reweight D shells H V₀ kernel j A Γ ρ η χ (e q)
      change F (η * ρ) (e q) = (η : ℂ) ^ (e q).1.val * F ρ (e q) at h
      rw [h, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hη hη₁)
    _ ≤ ∑' q, Q q * ‖F ρ q‖ := by
      let mass (q : Y) := Q q * ‖F ρ q‖
      change (∑ q, mass (e q)) ≤ ∑' q, mass q
      rw [← Finset.sum_map]
      exact hF.sum_le_tsum (Finset.univ.map e) (fun q _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))

end TiltedIsing.Impl.Transfer

end
