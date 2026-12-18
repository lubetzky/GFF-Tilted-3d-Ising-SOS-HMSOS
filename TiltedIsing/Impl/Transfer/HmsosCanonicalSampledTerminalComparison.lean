-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalActiveReserve
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalMixed
import TiltedIsing.Impl.RG.Elementary
import Mathlib.Tactic

/-! # Terminal estimates in the units of the canonical comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The signed incoming words at the shared stop supply the public
mixed estimate and the terminal degree-two and degree-four bounds.
The same ordered words are used before and after the final rescaling.
Only the discarded covariance enters the smallness threshold. The
geometric cap and uniform word mass fix the comparison constant before
the torus, twist and source amplitude (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosCanonicalSampledTerminalMixed_of_fixedSourceRows
    (b : ℕ) (B v hi H lo L : ℝ) (hB : 0 ≤ B) (hv : 0 ≤ v) (hlo : 0 < lo) (hL : 0 ≤ L) :
    ∃ Mbound η η₀ C : ℝ, 0 ≤ Mbound ∧ 0 < η ∧ 0 < η₀ ∧ 0 < C ∧
      ∀ U : ℝ, 0 ≤ U →
      ∀ {T : RGTorusShape} {d m n : ℕ} (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z t : ℂ)
          (D : InfraredShellData) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
          let s := infraredScale D (M.J + 1)
          let Bₐ := torusFirstStepProjectSources T E A
          let Mₜ := M.selectedUnits t
          let S := (M.toReadouts P).rescale Z (T.scale : ℂ) t
          let split := ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
          rgTorusShapeNorm T ≤ H →
          lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
          coefficientRgCanonicalVolume T ≤ v * (T.scale : ℝ) ^ 2 →
          4 * (Mbound * U) ^ 2 * hi ≤ (T.scale : ℝ) * (min η₀ η) ^ 2 →
          ‖M.activeInteraction e 0‖ ≤ η₀ / 2 →
          ‖Mₜ.activeInteraction e 0‖ ≤ η / 2 →
          ∀ X Xₜ : Algebra (n + 2),
            M.activeInteraction e Bₐ - M.activeInteraction e 0 = split X →
            Mₜ.activeInteraction e Bₐ - Mₜ.activeInteraction e 0 = split Xₜ →
            HmsosSampledTerminalFixedSourceRows T s U L X →
            HmsosSampledTerminalFixedSourceRows T s U L Xₜ →
            ‖S.mixed E A‖ ≤ C * (Mbound * U) * Real.sqrt hi * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ∧
              ∀ f ∈ ({2, 4} : Finset ℕ),
                hmsosSampledTerminalDegreeMass T f (S.mixed E A) ≤
                  C * (Mbound * U) * s ^ (1 / 2 - (f : ℝ) / 2) := by
  obtain ⟨Mbound, hMbound, hactive⟩ :=
    hmsosSampledTerminal_activeReserves_of_fixedSourceRows b H lo L hlo hL
  obtain ⟨η, η₀, C, hη, hη₀, hC, hmixed⟩ :=
    hmsosCanonicalSampledTerminalMixedReadout_of_activeReserve b B v hi hB hv
  refine ⟨Mbound, η, η₀, C, hMbound, hη, hη₀, hC, ?_⟩
  intro U hU T d m n M e g hn hdiag hinactive hg P Z t D E A s Bₐ Mₜ S split
    hshape hlo' hhi hvol hsize hzero hzeroₜ X Xₜ hX hXₜ hrows hrowsₜ
  obtain ⟨hA, hAₜ, hdiff⟩ := hactive M e t D U hi η₀ η hn hshape hU hη₀ hη
    hlo' hhi hsize hzero hzeroₜ Bₐ X Xₜ hX hXₜ hrows hrowsₜ
  exact (hmixed (Mbound * U) (mul_nonneg hMbound hU) M e g hn hdiag hinactive hg P Z t D E A
    hhi hvol (hzero.trans (half_le_self hη₀.le)) hA
    (hzeroₜ.trans (half_le_self hη.le)) hAₜ hdiff).2

set_option backward.isDefEq.respectTransparency false in
/-- The full engineering-weighted mass of the stopped incoming
increment gives the canonical mixed estimate. One signed incoming
word presentation supplies both ordered terminal charts and both
retained degrees. All constants in the conversion precede the
torus, twist, and source amplitude (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosCanonicalSampledTerminalMixed_of_incomingEngineeringMass
    (b : ℕ) (B v hi H lo L₁ L₂ : ℝ) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hlo : 0 < lo) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W η η₀ C : ℝ, 0 ≤ W ∧ 0 < η ∧ 0 < η₀ ∧ 0 < C ∧
      ∀ U : ℝ, 0 ≤ U →
      ∀ {T : RGTorusShape} {d m n : ℕ} (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z t : ℂ)
          (D : InfraredShellData) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
          let s := infraredScale D (M.J + 1)
          let Aₜ := torusFirstStepProjectSources T E A
          let S := (M.toReadouts P).rescale Z (T.scale : ℂ) t
          let r (i : Fin m) (a : Fin n) := if e a = i then (1 : ℂ) else 0
          let fast := (firstStepGaussianLinearGeneratorMap r r).comp M.integrated
          let Q := Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)
          rgTorusShapeNorm T ≤ H →
          lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
          coefficientRgCanonicalVolume T ≤ v * (T.scale : ℝ) ^ 2 →
          4 * (W * U) ^ 2 * hi ≤ (T.scale : ℝ) * (min η₀ η) ^ 2 →
          ‖M.activeInteraction e 0‖ ≤ η₀ / 2 →
          ‖(M.selectedUnits t).activeInteraction e 0‖ ≤ η / 2 →
          ∀ (I : Fin (n + 2) → Type) [∀ k, Fintype (I k)]
            (K : ∀ k, I k → ℂ) (inField : ∀ k, I k → Fin (2 * (k.val + 1)) → GeneratorSpace d),
            M.incoming Aₜ - M.incoming 0 =
              (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (inField k i)) →
            (∀ k i j, (∑ a, ‖fast (inField k i j) a‖) ≤ L₁ * Q) →
            (∀ k i j, max 1 ‖t‖ * (∑ a, ‖M.retained (inField k i j) a‖) ≤ L₂ * Q) →
            (∑ k, (ρ ^ (2 * (k.val + 1)) * (Real.sqrt s) ^ (2 * (k.val + 1)) /
                ((2 * (k.val + 1)).factorial : ℝ)) * (∑ i, ‖K k i‖)) ≤ U * Real.sqrt s →
            ‖S.mixed E A‖ ≤ C * (W * U) * Real.sqrt hi * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ∧
              ∀ f ∈ ({2, 4} : Finset ℕ), hmsosSampledTerminalDegreeMass T f (S.mixed E A) ≤
                C * (W * U) * s ^ (1 / 2 - (f : ℝ) / 2) := by
  obtain ⟨W₀, hW₀, hmass⟩ := hmsosSampledTerminal_degreeMass_of_engineeringSum (b + 2) ρ hρ
  obtain ⟨Mbound, η, η₀, C, hMbound, hη, hη₀, hC, hterminal⟩ :=
    hmsosCanonicalSampledTerminalMixed_of_fixedSourceRows b B v hi H lo (L₁ + L₂)
      hB hv hlo (add_nonneg hL₁ hL₂)
  refine ⟨Mbound * W₀, η, η₀, C, mul_nonneg hMbound hW₀, hη, hη₀, hC, ?_⟩
  intro U hU T d m n M e g hn hdiag hinactive hcov P Z t D E A s Aₜ S r fast Q
    hshape hstop₀ hstop₁ hvol hsize hzero hzeroₜ I inst K inField hwords hfast hslow hbudget
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hdegree := hmass (Nat.add_le_add_right hn 2) hs hU (fun k => ∑ i, ‖K k i‖)
    (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hbudget
  obtain ⟨X, Xₜ, hX, hXₜ, hRows, hRowsₜ⟩ := hmsosSampledTerminal_fixedSourceRows_of_incomingWords
    M e Aₜ t s (W₀ * U) L₁ L₂ I K inField hdegree hwords hfast hslow
  exact (by
    simpa only [← mul_assoc] using hterminal (W₀ * U) (mul_nonneg hW₀ hU) M e g hn hdiag
      hinactive hcov P Z t D E A hshape hstop₀ hstop₁ hvol (by simpa only [← mul_assoc] using hsize)
      hzero hzeroₜ X Xₜ hX hXₜ hRows hRowsₜ)

set_option backward.isDefEq.respectTransparency false in
/-- The planar three-quarter mass and the stopped half-power defect
give the one incoming engineering budget of the terminal consumer.
The estimate is uniform at a fixed positive lower initial scale,
and drops the winding factor at the physical stop
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledTerminal_engineeringReserve_of_stoppedComparison
    (D : InfraredShellData) (J : ℕ) {dmin R c P B : ℝ}
    (hdmin : 0 < dmin) (hd : dmin ≤ D.dStar.val) (hc : 0 ≤ c)
    (hP : 0 ≤ P) (hB : 0 ≤ B) {n : ℕ} {I : Fin n → Type*} [∀ k, Fintype (I k)]
    (K L : (k : Fin n) → I k → ℂ) (W : (k : Fin n) → I k → ℝ)
    (ρ : ℝ) :
    let s := infraredScale D (J + 1)
    let weight (k : Fin n) :=
      ρ ^ (2 * (k.val + 1)) * (Real.sqrt s) ^ (2 * (k.val + 1)) /
        ((2 * (k.val + 1)).factorial : ℝ)
    (∀ k i, weight k ≤ W k i) →
    (∀ k i, 0 ≤ W k i) →
    (∑ k, ∑ i, W k i * ‖L k i‖) ≤ P * dyadicWeight (3 / 4) J →
    (∑ k, ∑ i, W k i * ‖K k i - L k i‖) ≤ B * dyadicSourceTerm (1 / 2) c R J →
    (∑ k, weight k * (∑ i, ‖K k i‖)) ≤
      ((P + B) * Real.sqrt (2 / dmin)) * Real.sqrt s := by
  classical
  intro s weight hW hW₀ hplane hdiff
  have htyp : dyadicWeight (3 / 4) J ≤ dyadicWeight (1 / 2) J := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold dyadicWeight
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg J)) hlog))
  have hw : dyadicSourceTerm (1 / 2) c R J ≤ dyadicWeight (1 / 2) J := by
    unfold dyadicSourceTerm
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Real.sqrt_nonneg _)))
  have hscale : dyadicWeight (1 / 2) J ≤ Real.sqrt (2 / dmin) * Real.sqrt s := by
    have hdy : dyadicWeight (1 / 2) J = Real.sqrt (((2 : ℝ) ^ J)⁻¹) := by
      rw [dyadicWeight_eq_rpow, Real.sqrt_eq_rpow, Real.inv_rpow (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring
    have hrate : ((2 : ℝ) ^ J)⁻¹ ≤ (2 / dmin) * s := by
      have hN : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      rw [show s = D.dStar.val / ((2 : ℝ) ^ J * 2) from by simp [s, infraredScale, pow_succ]]
      calc
        _ = (2 / dmin) * (dmin / ((2 : ℝ) ^ J * 2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd (by positivity)) (by positivity)
    rw [hdy, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / dmin)]
    exact Real.sqrt_le_sqrt hrate
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ k, ∑ i, W k i * ‖K k i‖ :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hW k i) (norm_nonneg _)
    _ ≤ (∑ k, ∑ i, W k i * ‖L k i‖) + (∑ k, ∑ i, W k i * ‖K k i - L k i‖) := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by
          have h := norm_add_le (K k i - L k i) (L k i)
          rwa [sub_add_cancel, add_comm] at h) (hW₀ k i)
    _ ≤ (P + B) * dyadicWeight (1 / 2) J := by
      rw [add_mul]
      exact add_le_add (hplane.trans (mul_le_mul_of_nonneg_left htyp hP))
        (hdiff.trans (mul_le_mul_of_nonneg_left hw hB))
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (add_nonneg hP hB)).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- Put the full derivative power into the incoming terminal word
coefficient and use scaled generator fields. The identity preserves
the signed wedge and the exact derivative weight in the engineering
norm (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledTerminal_jetWord_eq_normalized
    {d f : ℕ} (s : ℝ) (hs : 0 < s) (a : Fin f → JetLeg)
    (v : Fin f → GeneratorSpace d) (K : ℂ) :
    let w := (s : ℂ) ^ jetWordOrder a * K
    let u (i : Fin f) := ((s : ℂ) ^ (a i).2.order)⁻¹ • v i
    K • ExteriorAlgebra.ιMulti ℂ f v = w • ExteriorAlgebra.ιMulti ℂ f u ∧
      ‖w‖ = s ^ jetWordOrder a * ‖K‖ := by
  intro w u
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hu (i : Fin f) : (s : ℂ) ^ (a i).2.order • u i = v i := by
    simp only [u, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hsC), one_smul]
  have h := (ExteriorAlgebra.ιMulti ℂ f (M := GeneratorSpace d)).toMultilinearMap.map_smul_univ
    (fun i => (s : ℂ) ^ (a i).2.order) u
  simp only [hu, Finset.prod_pow_eq_pow_sum] at h
  change ExteriorAlgebra.ιMulti ℂ f v =
    (s : ℂ) ^ jetWordOrder a • ExteriorAlgebra.ιMulti ℂ f u at h
  refine ⟨?_, ?_⟩
  · rw [h, smul_smul]
    simp only [w, mul_comm K]
  · simp only [w, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

end TiltedIsing.Impl.Transfer

end
