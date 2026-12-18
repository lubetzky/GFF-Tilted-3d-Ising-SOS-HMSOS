-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import TiltedIsing.Impl.RG.CoefficientRgReferenceUniformShellWinding
import Mathlib.Tactic

/-! # Absolute physical image lines in the marked shell units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The positive image envelope has the normalization of the unit
Gram pairing. In these units a line has pointwise order one and
total mass of order `s⁻²` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_unitImageEnvelope
    (Γ : AddSubgroup (ℤ × ℤ)) (g : Fin 2 → ℝ × ℝ → ℂ)
    (s cGram c : ℝ) (l m : JetLeg) (q : Q[Γ]) : ℝ :=
  finiteVolumeBBFUnitImageRow Γ g s cGram c l m q / s

/-- Identifying the positive line with the absolute sum of the actual
gauged planar images keeps the original covariance and each lattice
period on the signed chart. -/
theorem hmsosSampledShell_unitImageEnvelope_eq_tsum
    (Γ : AddSubgroup (ℤ × ℤ)) (D : AdaptedInfraredCutoffData) (k : ℕ)
    (c cGram : ℝ) (hcGram : 0 < cGram)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (l m : JetLeg) (q : Q[Γ]) :
    let s := infraredScale D.shell k
    let z (γ : Γ) := infraredTorusImageEquiv Γ (q, γ)
    let G (x : ℤ × ℤ) := τ (infraredLabelFlavor l.1) x *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
    hmsosSampledShell_unitImageEnvelope Γ g s cGram c l m q =
      ∑' γ, ‖G (z γ)‖ * jetKernelOneStepLineWeight c s (z γ) := by
  intro s z G
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let a := l.2.order + m.2.order
  let d := cGram * s ^ a
  have hd : 0 < d := by dsimp [d]; positivity
  by_cases h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor m.1
  · let f := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g v))
      l.2 m.2 (infraredLabelFlavor l.1)
    have hG (x : ℤ × ℤ) : ‖G x‖ = ‖f x‖ / (d * s) := by
      dsimp only [G]
      rw [norm_mul, hτ, one_mul]
      have hpair : jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0) =
          (((d * s : ℝ) : ℂ)⁻¹) * f x := by
        simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
          jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, ite_eq_left h,
          sub_zero, f, d, a, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_inv_rev]
        ring
      rw [hpair, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos hd hs), div_eq_inv_mul]
    simp_rw [hG, div_mul_eq_mul_div, tsum_div_const]
    simp only [hmsosSampledShell_unitImageEnvelope, finiteVolumeBBFUnitImageRow, ite_eq_left h,
      f, d, a, div_div, z]
  · simp [hmsosSampledShell_unitImageEnvelope, finiteVolumeBBFUnitImageRow, h, G,
      jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]

/-- The absolute image lines have the reserve-weighted spatial mass
used when the tree edges adjacent to fixed source anchors are summed.
The scale factor is exactly the one from the all-position row count. -/
theorem hmsosSampledShell_unitImageEnvelope_mass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c c₁ cΓ cGram : ℝ)
    (hκ : 0 ≤ κ) (hcGram : 0 < cGram)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) :
    let s := infraredScale D.shell k
    let L := hmsosSampledShell_unitImageEnvelope Γ g s cGram c
    (∀ l m q, 0 ≤ L l m q) ∧
      ∀ l m, s ^ 2 * (∑' q, L l m q * finiteVolumeJetBBFLineWeight Γ κ s q) ≤ c₁ / cGram := by
  intro s L
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  obtain ⟨hn, hm⟩ := sourceRGShellBounds_unitImageRow_le Γ D k κ c c₁ cΓ cGram hκ hcGram g hg
  refine ⟨fun l m q => div_nonneg (hn l m q) hs.le, fun l m => ?_⟩
  have he (q : Q[Γ]) : L l m q * finiteVolumeJetBBFLineWeight Γ κ s q =
      (finiteVolumeBBFUnitImageRow Γ g s cGram c l m q *
        finiteVolumeJetBBFLineWeight Γ κ s q) / s := by
    unfold L hmsosSampledShell_unitImageEnvelope
    ring
  simp_rw [he, tsum_div_const]
  calc
    _ ≤ s ^ 2 * (((c₁ * s / cGram) / s ^ 2) / s) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hm l m) hs.le) (sq_nonneg s)
    _ = _ := by field_simp

/-- On the common chart, the pointwise sum over absolute line images
has a uniform bound. The exponent spent on long lifts is reserved
before the periods are summed. This estimate keeps the absolute
images even if the signed covariance vanishes at a unit twist. -/
theorem hmsosSampledShell_unitImageEnvelope_pointwise_le
    (κ Lmax b cstar : ℝ) (hκ : 0 < κ) (hInv : 1 ≤ Lmax)
    (hb : 0 < b) (hcstar : 0 < cstar) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (k : ℕ) (c₁ cΓ cGram c : ℝ), 0 < cGram → c ≤ a →
        ∀ (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cstar ≤ N * infraredScale D.shell k →
        ∀ κout : ℝ, 0 ≤ κout → κout ≤ a →
        ∀ l m q, hmsosSampledShell_unitImageEnvelope Γ g (infraredScale D.shell k)
          cGram c l m q * finiteVolumeJetBBFLineWeight Γ κout (infraredScale D.shell k) q ≤
            A * (c₁ / cGram) := by
  obtain ⟨C, d, hC, hd, _, hdec⟩ :=
    coefficientRgReferenceShell_pointwise_uniform_of_inverseBound κ Lmax hκ hInv
  obtain ⟨K, hK, himage⟩ := infraredTorus_basis_image_bound_of_decay
    (d / 2) b cstar (by positivity) hb hcstar
  refine ⟨K * C, d / 4, mul_pos hK hC, by positivity, ?_⟩
  intro D hD Γ P N hN hperiod k c₁ cΓ cGram c hcGram hc g hm hg hstop κout hκout hκout' l m q
  have hc' : c ≤ d / 2 := hc.trans (by linarith)
  obtain ⟨S⟩ := hg.1.2
  let s := infraredScale D.shell k
  have hs : 0 < s := S.scale_pos
  by_cases h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor m.1
  · let w := infraredLabelFlavor l.1
    let e := l.2.order + m.2.order
    let f := shellInverseFourierInterpolation (jetShellJetSymbol w (g w) l.2 m.2)
    let F (u : ℝ × ℝ) := ((‖f u‖ * Real.exp (c * Real.sqrt (s * ‖u‖)) : ℝ) : ℂ)
    -- For a negative c the line weight only decreases. A nonnegative
    -- weight can spend up to half the decay from the planar row.
    have hF (u : ℝ × ℝ) :
        ‖F u‖ ≤ ((C * c₁) * s ^ (1 + e)) * Real.exp (-(d / 2) * Real.sqrt (s * momentumNorm u)) := by
      have hnorm : 0 ≤ ‖f u‖ * Real.exp (c * Real.sqrt (s * ‖u‖)) := by positivity
      rw [show ‖F u‖ = ‖f u‖ * Real.exp (c * Real.sqrt (s * ‖u‖)) from by
        simp only [F, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnorm]]
      have hz := hdec D hD k c₁ cΓ g hm hg w l.2 m.2 u
      rw [Nat.add_assoc] at hz
      refine (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity [S.line_pos])
      apply Real.exp_le_exp.mpr
      have hu := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (momentumProductNorm_le u) hs.le)
      have hc' : c * Real.sqrt (s * ‖u‖) ≤ (d / 2) * Real.sqrt (s * momentumNorm u) :=
        (mul_le_mul_of_nonneg_right hc' (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hu (by positivity))
      linarith
    let x := infraredTorusImageEquiv Γ (q, 0)
    obtain ⟨_, hbound⟩ := himage Γ P N s ((C * c₁) * s ^ (1 + e))
      hN hs (by positivity [S.line_pos]) hstop hperiod 1 (fun _ => by simp) F hF x
    simp only [AddChar.one_apply, one_mul] at hbound
    let row (γ : Γ) := ‖jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g v))
      l.2 m.2 w (infraredTorusImageEquiv Γ (q, γ))‖ *
        jetKernelOneStepLineWeight c s (infraredTorusImageEquiv Γ (q, γ))
    have heq (γ : Γ) : F (rgIntegerDisplacement (x + γ.val)) = (row γ : ℂ) := by
      rw [← infraredTorusImageEquiv_add]
      simp only [F, row, jetKernelOneStepLineWeight]
      congr 3
      exact (jetShellJetSymbol_inverse g w l.2 m.2 _).symm
    change ‖∑' γ : Γ, F (rgIntegerDisplacement (x + γ.val))‖ ≤ _ at hbound
    simp_rw [heq] at hbound
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg fun _ => by simp only [row, jetKernelOneStepLineWeight]; positivity)] at hbound
    have hxq : (x : Q[Γ]) = q := infraredTorusImageEquiv_quotient Γ q 0
    rw [hxq] at hbound
    obtain ⟨u, hu, hdist⟩ := infraredTorusDistance_attained Γ q
    have hdist' : finiteVolumeJetDistance Γ q ≤ infraredTorusDistance Γ q := by
      rw [hdist, ← hu]
      exact (finiteVolumeJetDistance_le_lift Γ u).trans (momentumProductNorm_le _)
    let W := finiteVolumeJetBBFLineWeight Γ κout s q
    have hW : 0 < W := Real.exp_pos _
    have hdecay : Real.exp (-(d / 2 / 2) * Real.sqrt (s * infraredTorusDistance Γ q)) * W ≤ 1 := by
      dsimp only [W, finiteVolumeJetBBFLineWeight]
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hh := (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist' hs.le)) hκout).trans
          (mul_le_mul_of_nonneg_right hκout' (Real.sqrt_nonneg _))
      linarith
    have hrowbound : (∑' γ, row γ) * W ≤ K * ((C * c₁) * s ^ (1 + e)) := by
      refine (mul_le_mul_of_nonneg_right hbound hW.le).trans ?_
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity [S.line_pos]) hdecay
    change hmsosSampledShell_unitImageEnvelope Γ g s cGram c l m q * W ≤ _
    rw [hmsosSampledShell_unitImageEnvelope, finiteVolumeBBFUnitImageRow, ite_eq_left h]
    change (∑' γ, row γ) / (cGram * s ^ e) / s * W ≤ _
    calc
      _ = ((∑' γ, row γ) * W) / (cGram * s ^ e) / s := by ring
      _ ≤ K * ((C * c₁) * s ^ (1 + e)) / (cGram * s ^ e) / s :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hrowbound (by positivity)) hs.le
      _ = _ := by rw [pow_add, pow_one]; field_simp
  · simp only [hmsosSampledShell_unitImageEnvelope, finiteVolumeBBFUnitImageRow, ite_eq_right h,
      zero_div, zero_mul]
    positivity [S.line_pos]

end TiltedIsing.Impl.Transfer

end
