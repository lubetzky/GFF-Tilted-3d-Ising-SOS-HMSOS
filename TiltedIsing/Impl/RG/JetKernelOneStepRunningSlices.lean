-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
public import TiltedIsing.Impl.RG.JetKernelSharpCanonical
import Mathlib.Tactic

/-!
# Shell slices for the source running multipliers

The weighted (G1) sum is taken on the pairing of the actual multiplier.
The (G3) support comes from the cutoff of each normalized quotient.
-/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The weighted (G1) hypothesis implies lattice summability of
each differentiated Fourier shell of the same pairing. -/
theorem jetShellMultiplierJets_summable_of_shellBounds
    {p : Fin 2 → ℝ × ℝ} (f : Fin 2 → ℂ → ℂ)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {κ s c₁ cΓ : ℝ} (hκ : 0 ≤ κ)
    (h : JetCanonicalShellBounds E
      (jetKernelOneStepShellPairingData p (jetShellMultiplierJets f)) κ s c₁ cΓ)
    (m m' : JetMultiIndex) (w : Fin 2) :
    Summable (fun x => ‖jetShellMultiplierJets f m m' w x‖) := by
  obtain ⟨_, _, _, _, _, hsum, _⟩ := h
  have hw := hsum (jetBlackLabel w, m) (jetWhiteLabel w, m')
  have hpair (x : ℤ × ℤ) :
      (jetKernelOneStepShellPairingData p (jetShellMultiplierJets f)).value
          ((jetBlackLabel w, m), x) ((jetWhiteLabel w, m'), 0) =
        jetShellMultiplierJets f m m' w x := by
    change jetKernelOneStepShellPairing (jetShellMultiplierJets f)
      ((jetBlackLabel w, m), x) ((jetWhiteLabel w, m'), 0) = _
    fin_cases w <;>
      simp [jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
  simp_rw [hpair] at hw
  apply hw.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  apply le_mul_of_one_le_right (norm_nonneg _)
  exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))

/-- Both circular source quotients satisfy (G3) at every earlier scale. -/
theorem jetShellRunningInverseDensity_support
    (D : InfraredShellData) {h k : ℕ} (hhk : h ≤ k) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z : ℝ) (c : ℂ) (q : ℂ) :
    (jetShellInverseDensity c (runningCurvatureFullMultiplier D k w a Z) q ≠ 0 →
      ‖q‖ ≤ 2 * infraredScale D h) ∧
    (jetShellInverseDensity c (runningCurvatureReferenceMultiplier D k w a) q ≠ 0 →
      ‖q‖ ≤ 2 * infraredScale D h) := by
  have hscale := mul_le_mul_of_nonneg_left (jetKernelOneStep_scale_antitone D hhk)
    (by norm_num : (0 : ℝ) ≤ 2)
  have hs {g : ℝ × ℝ → ℂ}
      (hG3 : Function.support g ⊆ infraredMomentumAnnulus D k)
      (hn : jetShellInverseDensity c g q ≠ 0) : ‖q‖ ≤ 2 * infraredScale D h := by
    have hg : (q.re, q.im) ∈ Function.support g := by
      intro hz
      exact hn (by simp [jetShellInverseDensity, hz])
    have hr := (hG3 hg).2
    rw [jetKernelOneStep_momentumNorm] at hr
    exact hr.trans hscale
  exact ⟨hs (jetRunningShell_G3 D k w a Z).1, hs (jetRunningShell_G3 D k w a Z).2⟩

/-- The inverse adaptation expressed in Euclidean complex coordinates. -/
@[expose] noncomputable def jetAdaptedMomentumInverse
    (D : AdaptedInfraredCutoffData) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (D.A.symm.toContinuousLinearMap.comp Complex.equivRealProdCLM.toContinuousLinearMap)

/-- The exact Euclidean comparison for inverse adaptation. -/
theorem jetShell_norm_le_adaptedMomentumInverse
    (D : AdaptedInfraredCutoffData) (q : ℂ) :
    ‖q‖ ≤ ‖jetAdaptedMomentumInverse D‖ * momentumNorm (D.A (q.re, q.im)) := by
  let e := Complex.equivRealProdCLM
  let z := e.symm (D.A (e q))
  have hqz : jetAdaptedMomentumInverse D z = q := by
    change e.symm (D.A.symm (e (e.symm (D.A (e q))))) = q
    simp
  have hz : (z.re, z.im) = D.A (q.re, q.im) := e.apply_symm_apply _
  calc
    ‖q‖ = ‖jetAdaptedMomentumInverse D z‖ := congrArg norm hqz.symm
    _ ≤ ‖jetAdaptedMomentumInverse D‖ * ‖z‖ := (jetAdaptedMomentumInverse D).le_opNorm z
    _ = _ := by rw [← hz, jetKernelOneStep_momentumNorm]

/-- The adapted ellipse lies in the physical low ball of radius
twice the shell scale times the Euclidean norm of inverse adaptation. -/
theorem jetShell_adaptedAnnulus_le_lowRadius
    (D : AdaptedInfraredCutoffData) {h k : ℕ} (hhk : h ≤ k) (q : ℂ)
    (hq : (q.re, q.im) ∈ adaptedInfraredMomentumAnnulus D k) :
    ‖q‖ ≤ ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h) :=
  (jetShell_norm_le_adaptedMomentumInverse D q).trans
    (mul_le_mul_of_nonneg_left
      (hq.2.trans (mul_le_mul_of_nonneg_left
        (jetKernelOneStep_scale_antitone D.shell hhk) (by norm_num))) (norm_nonneg _))

/-- Both adapted source quotients obey (G3) inside the earlier low ball. -/
theorem jetShellAdaptedRunningInverseDensity_support
    (D : AdaptedInfraredCutoffData) {h k : ℕ} (hhk : h ≤ k) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (q : ℂ) :
    (jetShellInverseDensity c (fun t => (adaptedInfraredShellCutoff D k t : ℂ) /
      (a t * linearDispersion D.shell w t +
        (localDispersion D.shell w t - linearDispersion D.shell w t) / Z)) q ≠ 0 →
      ‖q‖ ≤ ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h)) ∧
    (jetShellInverseDensity c (fun t => (adaptedInfraredShellCutoff D k t : ℂ) /
      (a t * linearDispersion D.shell w t)) q ≠ 0 →
      ‖q‖ ≤ ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h)) := by
  have hs {g : ℝ × ℝ → ℂ}
      (hG3 : Function.support g ⊆ adaptedInfraredMomentumAnnulus D k)
      (hn : jetShellInverseDensity c g q ≠ 0) :
      ‖q‖ ≤ ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h) := by
    apply jetShell_adaptedAnnulus_le_lowRadius D hhk q
    apply hG3
    intro hz
    exact hn (by simp [jetShellInverseDensity, hz])
  exact ⟨hs (jetAdaptedRunningShell_G3 D k w a Z).1,
    hs (jetAdaptedRunningShell_G3 D k w a Z).2⟩

/-- Combine support in the low ball with the bounds for this same
multiplier pairing. -/
theorem jetKernelOneStep_multiplier_pairing_low_of_shellBounds
    {p : Fin 2 → ℝ × ℝ} (R : ℝ) (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ w, Continuous (f w)) (hsupp : ∀ w q, f w q ≠ 0 → ‖q‖ ≤ R)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {κ s c₁ cΓ : ℝ} (hκ : 0 ≤ κ)
    (h : JetCanonicalShellBounds E
      (jetKernelOneStepShellPairingData p (jetShellMultiplierJets f)) κ s c₁ cΓ)
    (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) :
    ∃ φ : JetLowFunction R α,
      (∀ (m : JetMultiIndex) (x : ℤ × ℤ), (φ.jet m).value (jetShellSite x) =
        if α.val % 2 = 0 then
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
        else
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x)) ∧
      (∀ m : JetMultiIndex, Summable (fun x => ‖(φ.jet m).value (jetShellSite x)‖)) :=
  jetKernelOneStep_multiplier_pairing_low R f hf hsupp
    (jetShellMultiplierJets_summable_of_shellBounds f E hκ h) α β m' y

/-- All labelled frozen-leg tests of a given differentiated pairing,
with the single spectral representative quantified before its jets. -/
@[expose] def JetShellSlicesAt (R : ℝ) (f : Fin 2 → ℂ → ℂ) : Prop :=
  ∀ (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ),
    ∃ φ : JetLowFunction R α,
      (∀ (m : JetMultiIndex) (x : ℤ × ℤ), (φ.jet m).value (jetShellSite x) =
        if α.val % 2 = 0 then
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
        else
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x)) ∧
      (∀ m : JetMultiIndex, Summable (fun x => ‖(φ.jet m).value (jetShellSite x)‖))

/-- Actual circular full and reference quotients of Lemma 5.20 [`lem:running-curvature`], with the
original cutoff and normalization. The Boolean selects the reference
quotient when true. The shell-bound input concerns this exact pairing. -/
theorem jetKernelOneStep_runningSlices_of_shellBounds
    (p : Fin 2 → ℝ × ℝ) (D : InfraredShellData) {h k : ℕ} (hhk : h ≤ k)
    (a : Fin 2 → ℝ × ℝ → ℂ) (Z : ℝ) (c : ℂ) (reference : Bool)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) :
    let f := fun w => jetShellInverseDensity c (if reference then
      runningCurvatureReferenceMultiplier D k w (a w)
      else runningCurvatureFullMultiplier D k w (a w) Z)
    (∀ w, Continuous (f w)) →
    JetCanonicalShellBounds E
      (jetKernelOneStepShellPairingData p (jetShellMultiplierJets f))
      κ (infraredScale D k) c₁ cΓ →
    JetShellSlicesAt (2 * infraredScale D h) f := by
  intro f hf hg α β m y
  apply jetKernelOneStep_multiplier_pairing_low_of_shellBounds _ f hf _ E hκ hg
  intro w q
  dsimp only [f]
  cases reference
  · exact (jetShellRunningInverseDensity_support D hhk w (a w) Z c q).1
  · exact (jetShellRunningInverseDensity_support D hhk w (a w) Z c q).2

/-- Actual adapted full and reference quotients of Lemma 5.20 [`lem:running-curvature`]. The earlier
physical ball encloses the elliptical shell by inverse adaptation. -/
theorem jetKernelOneStep_adaptedRunningSlices_of_shellBounds
    (p : Fin 2 → ℝ × ℝ) (D : AdaptedInfraredCutoffData) {h k : ℕ} (hhk : h ≤ k)
    (a : Fin 2 → ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) :
    let f := fun w => jetShellInverseDensity c (fun q => (adaptedInfraredShellCutoff D k q : ℂ) /
      (if reference then a w q * linearDispersion D.shell w q
       else a w q * linearDispersion D.shell w q +
        (localDispersion D.shell w q - linearDispersion D.shell w q) / Z))
    (∀ w, Continuous (f w)) →
    JetCanonicalShellBounds E
      (jetKernelOneStepShellPairingData p (jetShellMultiplierJets f))
      κ (infraredScale D.shell k) c₁ cΓ →
    JetShellSlicesAt (‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h)) f := by
  intro f hf hg α β m y
  apply jetKernelOneStep_multiplier_pairing_low_of_shellBounds _ f hf _ E hκ hg
  intro w q
  dsimp only [f]
  cases reference
  · exact (jetShellAdaptedRunningInverseDensity_support D hhk w (a w) Z c q).1
  · exact (jetShellAdaptedRunningInverseDensity_support D hhk w (a w) Z c q).2

/-- The exact physical low region of the adapted cutoff, expressed
in the complex momentum plane used by the spectral test. -/
@[expose] def jetAdaptedLowRegion (D : AdaptedInfraredCutoffData) (h : ℕ) : Set ℂ :=
  {q | momentumNorm (D.A (q.re, q.im)) ≤ 2 * infraredScale D.shell h}

/-- The exact adapted low region is compact, including its boundary. -/
theorem isCompact_jetAdaptedLowRegion (D : AdaptedInfraredCutoffData) (h : ℕ) :
    IsCompact (jetAdaptedLowRegion D h) := by
  apply (isCompact_closedBall (0 : ℂ)
    (‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h))).of_isClosed_subset
  · have hc : Continuous (fun q : ℂ => momentumNorm (D.A (q.re, q.im))) :=
      (by fun_prop [momentumNorm] : Continuous momentumNorm).comp
        (D.A.continuous.comp (by fun_prop))
    exact isClosed_le hc continuous_const
  · intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (jetShell_norm_le_adaptedMomentumInverse D q).trans
      (mul_le_mul_of_nonneg_left hq (norm_nonneg _))

/-- The actual adapted running quotients have simultaneous jet slices
with their spectral measure restricted to the exact input ellipse. -/
theorem jetKernelOneStep_adaptedRunningSlices_onRegion_of_shellBounds
    (p : Fin 2 → ℝ × ℝ) (D : AdaptedInfraredCutoffData) {h k : ℕ} (hhk : h ≤ k)
    (a : Fin 2 → ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) :
    let f := fun w => jetShellInverseDensity c (fun q => (adaptedInfraredShellCutoff D k q : ℂ) /
      (if reference then a w q * linearDispersion D.shell w q
       else a w q * linearDispersion D.shell w q +
        (localDispersion D.shell w q - linearDispersion D.shell w q) / Z))
    (∀ w, IntegrableOn (f w) (jetAdaptedLowRegion D h)) →
    JetCanonicalShellBounds E
      (jetKernelOneStepShellPairingData p (jetShellMultiplierJets f))
      κ (infraredScale D.shell k) c₁ cΓ →
    ∀ (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ),
      ∃ φ : JetLowFunction (‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell h)) α,
        (∀ (m : JetMultiIndex) (x : ℤ × ℤ), (φ.jet m).value (jetShellSite x) =
          if α.val % 2 = 0 then
            jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
          else
            jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x)) ∧
        (∀ m : JetMultiIndex, Summable (fun x => ‖(φ.jet m).value (jetShellSite x)‖)) ∧
        φ.spectralMeasure = volume.restrict (jetAdaptedLowRegion D h) := by
  intro f hf hg α β m' y
  apply jetKernelOneStep_multiplier_pairing_low_on_compact _ _ (isCompact_jetAdaptedLowRegion D h)
    _ f hf _ (jetShellMultiplierJets_summable_of_shellBounds f E hκ hg) α β m' y
  · intro q hq
    exact (jetShell_norm_le_adaptedMomentumInverse D q).trans
      (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  · intro w q hq
    have hann : (q.re, q.im) ∈ adaptedInfraredMomentumAnnulus D k := by
      have hG3 := jetAdaptedRunningShell_G3 D k w (a w) Z
      dsimp only [f] at hq
      cases reference
      · apply hG3.1
        intro hz
        exact hq (by simp [jetShellInverseDensity, hz])
      · apply hG3.2
        intro hz
        exact hq (by simp [jetShellInverseDensity, hz])
    exact hann.2.trans (mul_le_mul_of_nonneg_left
      (jetKernelOneStep_scale_antitone D.shell hhk) (by norm_num))

end TiltedIsing.Impl.RG
