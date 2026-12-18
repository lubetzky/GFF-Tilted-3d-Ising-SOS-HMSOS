-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOneShell
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellDecay
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingBound
import TiltedIsing.Impl.RG.JetKernelTaylorJetAddition
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Uniform shell decay for the signed reference comparison -/

public section

open scoped ContDiff InnerProductSpace

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Pointwise shell decay with constants fixed before the adapted
chart. The sampling estimate costs the square of the radius and uses
only the upper bound on the inverse adaptation map
(Lemma 5.18 [`lem:infrared-covariance`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceShell_pointwise_uniform_of_inverseBound
    (κ Lmax : ℝ) (hκ : 0 < κ) (hLmax : 1 ≤ Lmax) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ 2 * a ≤ κ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
    ∀ (k : ℕ) (c₁ cΓ : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
      SourceRGShellBounds D k κ c₁ cΓ g →
      ∀ (w : Fin 2) (m m' : JetMultiIndex) (x : ℝ × ℝ),
      let s := infraredScale D.shell k
      ‖shellInverseFourierInterpolation (jetShellJetSymbol w (g w) m m') x‖ ≤
        (A * c₁) * s ^ (1 + m.order + m'.order) *
          Real.exp (-a * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := jetCircularSampling_decay
  let a := min (κ / 2) c
  have ha : 0 < a := lt_min (by positivity) hc
  have haκ : 2 * a ≤ κ := by linarith [min_le_left (κ / 2) c]
  have hLmax₀ : 0 < Lmax := zero_lt_one.trans_le hLmax
  refine ⟨C * (2 * Lmax) ^ 2, a, by positivity, ha, haκ, ?_⟩
  intro D hD k c₁ cΓ g hmargin hg w m m' x s
  let L := max 1 ‖jetAdaptedMomentumInverse D‖
  have hL : 1 ≤ L := le_max_left _ _
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hLL : L ≤ Lmax := max_le hLmax hD
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let d := jetEnlargedSamplingRadius D k
  obtain ⟨hd, hchart⟩ := jetEnlargedSamplingRadius_chart D k hmargin
  have he : d = 2 * L * s := by dsimp [d, L, s, jetEnlargedSamplingRadius]; ring
  have hsd : s ≤ d := by
    rw [he]
    exact le_mul_of_one_le_left hs.le (by linarith)
  let f := jetShellJetSymbol w (g w) m m'
  have hf : Continuous f := (((jetLegMultiplier_contDiff _ _).mul
    (jetLegMultiplier_contDiff _ _)).mul (contDiff_infty.mpr (hg.2 w))).continuous
  have hsupport (q : ℂ) (hq : f (q.re, q.im) ≠ 0) : ‖q‖ ≤ d := by
    have hqg : g w (q.re, q.im) ≠ 0 := by
      intro hz
      exact hq (by simp [f, jetShellJetSymbol, hz])
    exact (jetShell_adaptedAnnulus_le_lowRadius D le_rfl q (hg.1.1 w hqg)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨φ, hφ⟩ := jetShell_symbol_lowFunction d f hf hsupport
  have hl (y : ℤ × ℤ) :
      (sourceRGShellPairing D g).value ((jetBlackLabel w, m), y) ((jetWhiteLabel w, m'), 0) =
        φ.value (jetShellSite y) := by
    have hf' : (sourceRGShellPairing D g).value ((jetBlackLabel w, m), y)
        ((jetWhiteLabel w, m'), 0) =
        jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w y := by
      fin_cases w <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
    rw [hf', jetShellJetSymbol_inverse]
    exact (hφ (y.1, y.2)).symm
  have hsum := S.line_summable (jetBlackLabel w, m) (jetWhiteLabel w, m')
  have hbound : (∑' y : ℤ × ℤ, ‖φ.value (jetShellSite y)‖ *
      jetKernelOneStepLineWeight κ s y) ≤ c₁ * s ^ (m.order + m'.order) / s := by
    simpa only [hl] using S.line_bound (jetBlackLabel w, m) (jetWhiteLabel w, m')
  simp_rw [hl] at hsum
  let z : ℂ := ⟨x.1, x.2⟩
  have h := φ.norm_value_le_weighted_lattice d s κ a C c hd hs hsd le_rfl hchart
    ha.le haκ (min_le_right _ _) hC.le (hdec d hd) hsum z
  rw [show φ.value z = shellInverseFourierInterpolation f x from hφ x] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_)
  calc
    _ = (C * (2 * L) ^ 2 * c₁) * s ^ (1 + m.order + m'.order) *
        Real.exp (-a * Real.sqrt (s * momentumNorm x)) := by
      rw [he, ← jetKernelOneStep_momentumNorm z]
      rw [show 1 + m.order + m'.order = (m.order + m'.order) + 1 by omega, pow_succ]
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- The short-image estimate is uniform over all charts sharing an
inverse bound, and over torus shape, twist and shell in the stated
stopping range (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceShell_shortImage_uniform_of_inverseBound
    (κ Lmax b cstar : ℝ)
    (hκ : 0 < κ) (hLmax : 1 ≤ Lmax) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ a ≤ κ / 4 * Real.sqrt (3 * b / 4) ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ) (N : ℝ), 0 < N →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (τ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖τ z‖ = 1) →
      ∀ (k : ℕ) (c₁ cΓ : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
        ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
        SourceRGShellBounds D k κ c₁ cΓ g →
        cstar ≤ N * infraredScale D.shell k →
        ∀ (w : Fin 2) (m m' : JetMultiIndex) (x : ℤ × ℤ),
          momentumNorm (x.1, x.2) ≤ b * N / 4 →
          let s := infraredScale D.shell k
          let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w
          ‖infraredTorusImageCovariance Γ τ f x - f x‖ ≤
            A * c₁ * s ^ (1 + m.order + m'.order) * Real.exp (-a * Real.sqrt (N * s)) := by
  obtain ⟨C, c, hC, hc', hcκ, hdec⟩ := coefficientRgReferenceShell_pointwise_uniform_of_inverseBound κ Lmax hκ hLmax
  obtain ⟨K, hK, himage⟩ := infraredTorus_short_image_difference_le c b cstar hc' hb hc
  have haκ : c / 2 * Real.sqrt (3 * b / 4) ≤ κ / 4 * Real.sqrt (3 * b / 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  refine ⟨K * C, c / 2 * Real.sqrt (3 * b / 4), mul_pos hK hC, by positivity, haκ, ?_⟩
  intro D hD Γ P N hN hlower τ hτ k c₁ cΓ g hm hg hstop w m m' x hx s f
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let F := shellInverseFourierInterpolation (jetShellJetSymbol w (g w) m m')
  have hf : f = fun z => F (z.1, z.2) := funext (jetShellJetSymbol_inverse g w m m')
  rw [hf]
  exact (himage Γ P N s ((C * c₁) * s ^ (1 + m.order + m'.order))
    hN hs (by positivity) hstop hlower τ hτ F (hdec D hD k c₁ cΓ g hm hg w m m') x hx).trans_eq
    (by ring)

/-- In unit Gram coordinates the jet powers divide out of the
short-image bound. The coefficient and decay exponent precede the
chart, torus and twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceShell_unitPairing_short_uniform_of_inverseBound
    (κ Lmax b cstar : ℝ)
    (hκ : 0 < κ) (hLmax : 1 ≤ Lmax) (hb : 0 < b) (hcstar : 0 < cstar) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧ a ≤ κ / 4 * Real.sqrt (3 * b / 4) ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ), 0 < cGram →
        ∀ (g : Fin 2 → (ℝ × ℝ) → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g →
          cstar ≤ N * infraredScale D.shell k →
          ∀ (l m : JetLeg × (ℤ × ℤ)),
            momentumNorm ((l.2 - m.2).1, (l.2 - m.2).2) ≤ b * N / 4 →
            let s := infraredScale D.shell k
            ‖finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
                (l.1, (l.2 : Q[Γ])) (m.1, (m.2 : Q[Γ])) -
              τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
                jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m‖ ≤
              (K * c₁ / cGram) * Real.exp (-a * Real.sqrt (N * s)) := by
  obtain ⟨K, a, hK, ha, haκ, hshort⟩ :=
    coefficientRgReferenceShell_shortImage_uniform_of_inverseBound κ Lmax b cstar hκ hLmax hb hcstar
  refine ⟨K, a, hK, ha, haκ, ?_⟩
  intro D hD Γ inst P N hN hshape τ hτ k c₁ cΓ cGram hcGram g hm hg hstop l m hdist s
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let w := infraredLabelFlavor l.1.1
  let x := l.2 - m.2
  let q : Q[Γ] := x
  let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) l.1.2 m.1.2 w
  let e := l.1.2.order + m.1.2.order
  let d := cGram * s * s ^ e
  have hd : 0 < d := by dsimp [d]; positivity
  by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
  · have hm' : jetWickAdaptedRadius D k < Real.pi := by
      unfold jetWickAdaptedRadius
      have hs' : 0 < infraredScale D.shell k := hs
      have hn := norm_nonneg (jetAdaptedMomentumInverse D)
      nlinarith
    have hquot : (l.2 : Q[Γ]) - (m.2 : Q[Γ]) = q :=
      ((QuotientAddGroup.mk' Γ).map_sub l.2 m.2).symm
    have hgauge : finiteVolumeJetGaugeShell Γ (τ w) (g w) w l.1.2 m.1.2 q =
        τ w x * infraredTorusImageCovariance Γ (τ w) f x := by
      rw [finiteVolumeJetGaugeShell, sourceRGShellBounds_grid_eq_periodization Γ
        (τ w) (hτ w) D k κ c₁ cΓ g w l.1.2 m.1.2 hm' hg,
        infraredTwistedPeriodization_gauge]
      unfold infraredTorusImageCovariance
      rw [← mul_assoc, mul_inv_cancel₀ ((τ w).val_isUnit x).ne_zero, one_mul]
    have hnorm :
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m =
          (d : ℂ)⁻¹ * f x := by
      simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
        jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, ite_eq_left h, f, w, x,
        d, e, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_inv_rev]
      ring
    simp only [finiteVolumeJetBBFUnitPairing, ite_eq_left h, hquot]
    rw [show infraredLabelFlavor l.1.1 = w from rfl, hgauge, hnorm]
    change ‖(d : ℂ)⁻¹ * (τ w x * infraredTorusImageCovariance Γ (τ w) f x) -
      τ w x * ((d : ℂ)⁻¹ * f x)‖ ≤ _
    rw [show (d : ℂ)⁻¹ * (τ w x * infraredTorusImageCovariance Γ (τ w) f x) -
      τ w x * ((d : ℂ)⁻¹ * f x) =
      (d : ℂ)⁻¹ * (τ w x * (infraredTorusImageCovariance Γ (τ w) f x - f x)) by ring,
      norm_mul, norm_mul, hτ, one_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd]
    have hh := hshort D hD Γ P N hN hshape (τ w) (hτ w) k c₁ cΓ g hm hg hstop
      w l.1.2 m.1.2 x hdist
    dsimp only at hh
    rw [Nat.add_assoc] at hh
    change ‖infraredTorusImageCovariance Γ (τ w) f x - f x‖ ≤
      K * c₁ * s ^ (1 + e) * Real.exp (-a * Real.sqrt (N * s)) at hh
    apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hd.le)).trans_eq
    dsimp only [d]
    rw [pow_add s 1 e, pow_one]
    field_simp
  · simp only [finiteVolumeJetBBFUnitPairing, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing, sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, ite_eq_right h, mul_zero, sub_zero, norm_zero]
    positivity

end TiltedIsing.Impl.RG
