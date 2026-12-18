-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSections
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSections
import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierFactors
import Mathlib.Tactic

/-! # Signed pairing entries on the common momentum mesh -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter MeasureTheory Weak51
open scoped Topology

private theorem vacuumPlanar_sectionRiemann_tendsto_of_support
    (f : ℝ × ℝ → ℂ) (hf : Continuous f) (R : ℝ)
    (hs : ∀ q, f q ≠ 0 → ‖q‖ ≤ R) :
    Tendsto (fun h : ℝ => (h : ℂ)^2 *
      ∑ k ∈ vacuumPlanarSectionModes R h, f (h * (k.1 : ℝ), h * (k.2 : ℝ))) (𝓝[>] 0)
      (𝓝 (∫ q, f q)) := by
  have hClosed : IsCompact (Metric.closedBall (0 : ℝ × ℝ) R) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hClosed.exists_bound_of_continuousOn hf.continuousOn
  let B := max 0 M
  have hB : 0 ≤ B := le_max_left _ _
  have hmajor (q : ℝ × ℝ) : ‖f q‖ ≤ (B * Real.exp (2 * R^2)) *
      Real.exp (-(1:ℝ) * (q.1^2 + q.2^2)) := by
    by_cases hq : f q = 0
    · rw [hq, norm_zero]
      positivity
    have hqR := hs q hq
    have h₁ := (norm_fst_le q).trans hqR
    have h₂ := (norm_snd_le q).trans hqR
    have h₁' := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    simp only [Real.norm_eq_abs, sq_abs] at h₁' h₂'
    have hqB : ‖f q‖ ≤ B :=
      (hM q (by simpa only [Metric.mem_closedBall, dist_zero_right] using hqR)).trans (le_max_right _ _)
    refine hqB.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hB (Real.one_le_exp (by linarith))
  have h := latticeRiemannSum_tendsto f hf _ 1 one_pos hmajor
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hsum : (∑' k : ℤ × ℤ, f (t * (k.1 : ℝ), t * (k.2 : ℝ))) =
      ∑ k ∈ vacuumPlanarSectionModes R t, f (t * (k.1 : ℝ), t * (k.2 : ℝ)) := by
    apply tsum_eq_sum
    intro k hk
    by_contra hz
    exact hk (mem_sectionModes_of_norm_le ht' k (hs _ hz))
  change (t : ℂ)^2 * (∑' k : ℤ × ℤ, f (t * (k.1 : ℝ), t * (k.2 : ℝ))) = _
  rw [hsum]

/-- One sampled jet pair with the same Fourier signs, relative positions
and rectangle as the section used by the normalized vacuum. -/
@[expose] noncomputable def vacuumPlanarSectionPairing
    (p : Fin 2 → ℝ × ℝ) (g : Fin 2 → ℝ × ℝ → ℂ) (R h : ℝ) :
    JetKernelOneStepPairingData p :=
  jetKernelOneStepShellPairingData p fun m m' w x => (h : ℂ)^2 *
    ∑ k ∈ vacuumPlanarSectionModes R h,
      let q : ℝ × ℝ := (h * (k.1 : ℝ), h * (k.2 : ℝ))
      let z : ℂ := ⟨q.1,q.2⟩
      jetShellPhase (jetBlackLabel w) z (jetShellSite x) *
        (jetLegMultiplier (jetBlackLabel w) m q *
          jetLegMultiplier (jetWhiteLabel w) m' q * jetShellInverseDensity 1 (g w) z)

/-- Removing the common mesh at fixed jet labels and sites gives the
actual planar pairing. The lemma applies to both smooth compactly
supported multipliers in the corrected expansion. -/
theorem vacuumPlanarSectionPairing_tendsto_of_support
    (O : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ) (R : ℝ)
    (hg : ∀ w, Continuous (g w)) (hR : ∀ w q, g w q ≠ 0 → ‖q‖ ≤ R)
    (l r : JetLeg × (ℤ × ℤ)) :
    Tendsto (fun h => (vacuumPlanarSectionPairing O.shell.p g R h).value l r) (𝓝[>] 0)
      (𝓝 ((sourceRGShellPairing O g).value l r)) := by
  simp only [vacuumPlanarSectionPairing, sourceRGShellPairing,
    jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
  split_ifs
  · let w := infraredLabelFlavor l.1.1
    let m := l.1.2
    let m' := r.1.2
    let x := l.2 - r.2
    let f (q : ℝ × ℝ) :=
      jetShellPhase (jetBlackLabel w) ⟨q.1,q.2⟩ (jetShellSite x) *
        (jetLegMultiplier (jetBlackLabel w) m q * jetLegMultiplier (jetWhiteLabel w) m' q *
          jetShellInverseDensity 1 (g w) ⟨q.1,q.2⟩)
    have hf : Continuous f := by
      have hz : Continuous (fun q : ℝ × ℝ => (⟨q.1,q.2⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous
      have hw := hg w
      unfold f jetShellPhase jetLegMultiplier jetShellInverseDensity
      simp [Fin.prod_univ_two, jetMomentumCoordinate]
      fun_prop
    have hlim : (∫ q, f q) =
        jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g v)) m m' w x := by
      unfold jetShellMultiplierJets
      have hh := Complex.volume_preserving_equiv_real_prod.integral_comp' f
      simpa only [f, Complex.measurableEquivRealProd_apply, Complex.eta] using hh.symm
    rw [← hlim]
    exact vacuumPlanar_sectionRiemann_tendsto_of_support f hf R (fun q hq =>
      hR w q (fun hz => hq (by simp [f, jetShellInverseDensity, hz])))
  · exact tendsto_const_nhds

/-- The correction and native-shell pairings use one rectangle on the
outer chart. Each converges at all fixed positions and derivative labels. -/
theorem vacuumPlanarSection_correctedPairings_tendsto
    (O : AdaptedInfraredCutoffData) {I : ℝ} (hI : 0 ≤ I)
    (hMap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I) :
    let A := movingNativeChart O
    let H := adaptedInfraredShellMultiplier (physicalNativeShellChart A) 0
    let C := movingNativeCorrectionSymbol O
    let R := I * (2 * O.shell.dStar.val)
    ∀ l r,
      Tendsto (fun h => (vacuumPlanarSectionPairing O.shell.p C R h).value l r) (𝓝[>] 0)
        (𝓝 ((sourceRGShellPairing O C).value l r)) ∧
      Tendsto (fun h => (vacuumPlanarSectionPairing A.shell.p H R h).value l r) (𝓝[>] 0)
        (𝓝 ((sourceRGShellPairing A H).value l r)) := by
  intro A H C R l r
  constructor
  · apply vacuumPlanarSectionPairing_tendsto_of_support O C R _ _ l r
    · exact fun w => (movingNativeCorrection_regular O w).1.continuous
    · intro w q hq
      have h := (movingNativeCorrection_regular O w).2 hq
      have hq' : momentumNorm (O.A q) ≤ 2 * O.shell.dStar.val := by
        simpa only [infraredScale, pow_zero, div_one] using h.2
      exact localCorrection_norm_support O hI hMap hq'
  · let D := physicalNativeShellChart A
    apply vacuumPlanarSectionPairing_tendsto_of_support A H R _ _ l r
    · exact fun w => (adaptedInfraredShellMultiplier_contDiff D 0 w).continuous
    · intro w q hq
      let s := infraredScale D.shell 0
      have hs : 0 < s := by
        simpa only [s, infraredScale, pow_zero, div_one] using D.shell.dStar.property
      have hN : adaptedRescaledShellMultiplier D 0 w (s⁻¹ • q) ≠ 0 := by
        intro hz
        apply hq
        change adaptedInfraredShellMultiplier D 0 w q = 0
        rw [adaptedInfraredShellMultiplier_eq_rescaled]
        change (s : ℂ)⁻¹ * adaptedRescaledShellMultiplier D 0 w (s⁻¹ • q) = _
        rw [hz, mul_zero]
      have h := (adaptedRescaledShellMultiplier_ne_zero_implies_window D 0 w _ hN).2
      change momentumNorm (O.A (s⁻¹ • q)) ≤ 2 at h
      rw [map_smul] at h
      change momentumNorm (s⁻¹ * (O.A q).1, s⁻¹ * (O.A q).2) ≤ 2 at h
      rw [momentumNorm_scale _ _ (inv_pos.mpr hs)] at h
      have hu : momentumNorm (O.A q) ≤ 2 * s := by
        rwa [inv_mul_eq_div, div_le_iff₀ hs] at h
      have hs' : s = O.shell.dStar.val / 2 := by
        simp only [s, infraredScale, pow_zero, div_one]
        rfl
      exact localCorrection_norm_support O hI hMap (hu.trans (by rw [hs']; linarith [O.shell.dStar.property]))

private theorem vacuumPlanar_section_blackPhase
    (w : Fin 2) (q : ℝ × ℝ) (x : ℤ × ℤ) :
    jetShellPhase (jetBlackLabel w) ⟨q.1,q.2⟩ (jetShellSite x) =
      Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)) := by
  let z : ℂ := ⟨q.1,q.2⟩
  have hz : jetLabelSign (jetBlackLabel w) * inner ℝ z (jetShellSite x) =
      momentumPairing q (rgIntegerDisplacement x) := by
    fin_cases w <;> simp [z, jetBlackLabel, jetLabelSign, jetShellSite,
      rgIntegerDisplacement, momentumPairing, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    <;> ring
  unfold jetShellPhase
  rw [show (⟨q.1,q.2⟩ : ℂ) = z from rfl, hz]

/-- A fixed section has exact aliases also for the unabsorbed,
jet-labelled pairing that enters the corrected expansion. -/
theorem vacuumPlanarSectionPairing_alias
    (p : Fin 2 → ℝ × ℝ) (g : Fin 2 → ℝ × ℝ → ℂ) (R : ℝ)
    (N : ℕ) (hN : N ≠ 0) (w : Fin 2) (m m' : JetMultiIndex) (x : ℤ × ℤ) (j : ℤ) :
    let h := 2 * Real.pi / N
    let C := (vacuumPlanarSectionPairing p g R h).value
    C ((jetBlackLabel w,m), x + ((N:ℤ)*j,0)) ((jetWhiteLabel w,m'), 0) =
      C ((jetBlackLabel w,m), x) ((jetWhiteLabel w,m'),0) := by
  intro h C
  have hl : (jetBlackLabel w).val % 2 = 0 ∧ (jetWhiteLabel w).val % 2 = 1 ∧
      infraredLabelFlavor (jetBlackLabel w) = infraredLabelFlavor (jetWhiteLabel w) := by
    fin_cases w <;> decide
  simp only [C, vacuumPlanarSectionPairing, jetKernelOneStepShellPairingData,
    jetKernelOneStepShellPairing, hl, hl.1, hl.2.1, hl.2.2, and_self, ite_true, sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  let q : ℝ × ℝ := (h * (k.1 : ℝ), h * (k.2 : ℝ))
  let a := (infraredLabelFlavor (jetWhiteLabel w))
  change jetShellPhase (jetBlackLabel a) ⟨q.1,q.2⟩ (jetShellSite (x + ((N:ℤ)*j,0))) * _ =
    jetShellPhase (jetBlackLabel a) ⟨q.1,q.2⟩ (jetShellSite x) * _
  rw [vacuumPlanar_section_blackPhase, vacuumPlanar_section_blackPhase]
  have hPhase : momentumPairing q (rgIntegerDisplacement (x + ((N:ℤ)*j,0))) =
      momentumPairing q (rgIntegerDisplacement x) + ((k.1*j : ℤ) : ℝ) * (2*Real.pi) := by
    dsimp [q, h, momentumPairing, rgIntegerDisplacement]
    push_cast
    field_simp [show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hN]
    ring
  have hexp : Complex.exp (Complex.I * Complex.ofReal (((k.1*j : ℤ) : ℝ) * (2*Real.pi))) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (k.1*j) using 1
    push_cast
    ring
  rw [hPhase, Complex.ofReal_add, mul_add, Complex.exp_add, hexp, mul_one]

/-- Consequently the sampled pairing cannot have an absolute lattice
majorant along the ray of a nonzero aliased entry. -/
theorem vacuumPlanarSectionPairing_not_summable_on_aliases
    (p : Fin 2 → ℝ × ℝ) (g : Fin 2 → ℝ × ℝ → ℂ) (R : ℝ)
    (N : ℕ) (hN : N ≠ 0) (w : Fin 2) (m m' : JetMultiIndex) (x : ℤ × ℤ) :
    let C := (vacuumPlanarSectionPairing p g R (2*Real.pi/N)).value
    C ((jetBlackLabel w,m), x) ((jetWhiteLabel w,m'),0) ≠ 0 →
    ¬ Summable (fun j : ℕ => ‖C ((jetBlackLabel w,m), x + ((N:ℤ)*(j:ℤ),0))
      ((jetWhiteLabel w,m'),0)‖) := by
  intro C hn h
  have hConst : Summable (fun _ : ℕ => ‖C ((jetBlackLabel w,m), x) ((jetWhiteLabel w,m'),0)‖) :=
    h.congr (fun j => congrArg norm (vacuumPlanarSectionPairing_alias p g R N hN w m m' x j))
  exact hn (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hConst.tendsto_atTop_zero))

end TiltedIsing.Impl.RG.Packet3

