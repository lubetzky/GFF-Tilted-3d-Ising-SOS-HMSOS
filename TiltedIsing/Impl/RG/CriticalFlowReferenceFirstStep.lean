-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowScalarJetStep
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # The first reference integration: quartic readout and normalized beta at step zero

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`] (proof of `lem:reference-history-derivatives`): every tree for
the scalar jet has at least two quartic endpoints, and the propagated one-vertex quartic term is
subtracted in Lemma 5.22 [`lem:reference-history-derivatives`], so the normalized reference beta is quadratic in
the history. This file proves the quartic half of that one-step statement (the scalar half is
`criticalReferenceComplexScalarReadout_le_of_oneStepEstimate`) and the resulting bound
`|B̂_0(t)| ≤ C₀ t²` at the project's first step `j = 0`, where the irrelevant input vanishes.
No cancellation input is used. The only premise is the primitive shell control of the step-zero
(matching) shell, the datum every consumer of the canonical recursion takes.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

private theorem firstStep_normalize_one {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- The quartic readout after one canonical integration of a pure local quartic plus an
irrelevant input differs from the input quartic by norm costs that are linear in the irrelevant
input and quadratic in the full input. The one-local-endpoint (self) contraction has no quartic
component, and the irrelevant input has no local readout. -/
theorem criticalReferenceQuarticReadout_sub_le_of_oneStepEstimate
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ CL > 0, ∀ (D : AdaptedInfraredCutoffData)
      (g : ℕ → JetKernelOneStepPairingData D.shell.p) (j : ℕ)
      (I : JetKernel D.shell.p) (l : ℂ) (ρ c₁ cΓ Cs ε x y : ℝ),
      let s := infraredScale D.shell j
      let V := (JetKernel.localize D.shell.p s ⟨0, 0, l⟩).add I
      let G := jetKernelCanonicalIntegration g
      G.OneStepEstimate j κ ρ s c₁ cΓ Cs ε 1 →
      0 ≤ ε → (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      1 ≤ ρ → 0 ≤ Cs → 0 ≤ x → 0 ≤ y →
      V.normAt κ ρ s ≤ ENNReal.ofReal x → I.normAt κ ρ s ≤ ENNReal.ofReal y →
      I.IsIrrelevant → 0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
      ‖((G.integration j V).localReadout (infraredScale D.shell (j + 1))).quartic - l‖ ≤
        CL * ρ⁻¹ ^ 2 * (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 * y + 2 * (c₁ / cΓ) * x ^ 2) := by
  obtain ⟨CL, hCL, hb⟩ := jetLocalReadout_pretrim_bound κ hκ
  refine ⟨CL, hCL, ?_⟩
  intro D g j I l ρ c₁ cΓ Cs ε x y
  dsimp only
  let s := infraredScale D.shell j
  let L := JetKernel.localize D.shell.p s ⟨0, 0, l⟩
  let V := L.add I
  let G := jetKernelCanonicalIntegration g
  intro hA hε hres hρ hCs hx hy hV hI hir hlam hsmall
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  let S := G.selfPart j I
  let U := G.selfPart j V
  let P := G.branchingPart j V
  let M := U.add (S.smul (-1))
  have hζ : ‖(1 : ℂ) - 1‖ ≤ ε := by simpa using hε
  have hself (W : JetKernel D.shell.p) (z : ℝ) (hz : 0 ≤ z)
      (hw : W.normAt κ ρ s ≤ ENNReal.ofReal z) :
      (G.selfPart j W).pretrimNorm κ ρ s ≤
        ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 * z) := by
    have h := (G.selfPart_pretrimNorm_le_of_oneStepNormEstimate
      j κ ρ s c₁ cΓ Cs ε 1 hA hζ hres W).trans (mul_le_mul_right hw _)
    rw [firstStep_normalize_one, ← ENNReal.ofReal_mul' hz] at h
    exact h
  have hP : P.pretrimNorm κ ρ s ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
    simpa only [firstStep_normalize_one] using
      G.branchingPart_quadratic_bound_of_oneStepNormEstimate
        j κ ρ s c₁ cΓ Cs ε 1 hA hζ hres V x hx hV hlam hsmall
  have hS := hself I y hy hI
  have hfin (K : JetKernel D.shell.p) {b : ℝ} (h : K.pretrimNorm κ ρ s ≤ ENNReal.ofReal b) :
      K.FiniteAt κ ρ (s/2) :=
    K.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le (h.trans_lt ENNReal.ofReal_lt_top)
  have hfinFromNorm (K : JetKernel D.shell.p) {b : ℝ} (h : K.normAt κ ρ s ≤ ENNReal.ofReal b) :
      K.FiniteAt κ ρ (s/2) := by
    apply hfin K (b := 2 * b)
    refine (K.pretrimNorm_le_twice_normAt κ ρ s hρ' hs).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [ENNReal.ofReal_ofNat] using mul_le_mul_right h (2 : ENNReal)
  have hVfin := hfinFromNorm V hV
  have hSfin := hfin S hS
  have hUfin := hfin U (hself V x hx hV)
  have hPfin := hfin P hP
  have hMfin := hUfin.add (hSfin.smul (-1)) (by positivity : 0 ≤ s/2)
  have hMoff n a z (hn : ¬ jetSelfLocalWord a z) : M.value n a z = 0 := by
    change U.value n a z + (-1) * S.value n a z = 0
    rw [show U.value n a z = S.value n a z from jetCanonicalSelfPart_add_local_value
      g j s ⟨0, 0, l⟩ I n a z hn]
    ring
  have hMsite : M.IsOnsite := fun n a z hz => hMoff n a z (fun h => hz h.2.2)
  have hUeq : U = S.add M := by
    apply JetKernel.ext_value
    funext n a z
    change U.value n a z = S.value n a z + (U.value n a z + (-1) * S.value n a z)
    ring
  have hIjet := hir.localReadout_eq_zero (lt_of_le_of_lt hI ENNReal.ofReal_lt_top)
    hκ hρ' hs (s/2)
  have hMq : (M.localReadout (s/2)).quartic = 0 := by
    change M.symbol 3 id 0 = 0
    rw [hMsite.symbol_eq]
    apply Finset.sum_eq_zero
    intro m _
    rw [hMoff 4 _ _ (fun h => by have h4 := h.1; omega), zero_mul]
  have hLq : (L.localReadout (s/2)).quartic = l := by
    change L.symbol 3 id 0 = l
    exact JetKernel.localize_quartic_symbol D.shell.p s ⟨0, 0, l⟩ 0
  have hVq : (V.localReadout (s/2)).quartic = l := by
    have hLa := (JetKernel.localize_finiteAt D.shell.p κ ρ (s/2) ⟨0, 0, l⟩)
    have hLeq : L = JetKernel.localize D.shell.p (s/2) ⟨0, 0, l⟩ := by
      simp [L, JetKernel.localize]
    have hLf : L.FiniteAt κ ρ (s/2) := hLeq.symm ▸ hLa
    have ha := hLf.localReadout_add (hfinFromNorm I hI) hκ hρ' (by positivity : 0 < s/2) (s/2)
    rw [show V = L.add I from rfl, ha, hIjet]
    simp [JetLocalCoefficients.add, hLq]
  have hjet : ((G.integration j V).localReadout (s/2)).quartic - l =
      ((S.add P).localReadout (s/2)).quartic := by
    change (((V.add U).add P).localReadout (s/2)).quartic - l = _
    have ht : 0 < s/2 := by positivity
    rw [(hVfin.add hUfin ht.le).localReadout_add hPfin hκ hρ' ht,
      hVfin.localReadout_add hUfin hκ hρ' ht,
      hSfin.localReadout_add hPfin hκ hρ' ht, hUeq,
      hSfin.localReadout_add hMfin hκ hρ' ht]
    change (V.localReadout (s/2)).quartic + ((S.localReadout (s/2)).quartic +
      (M.localReadout (s/2)).quartic) + (P.localReadout (s/2)).quartic - l =
        (S.localReadout (s/2)).quartic + (P.localReadout (s/2)).quartic
    rw [hVq, hMq]
    ring
  have hpre : (S.add P).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 * y + 2 * (c₁ / cΓ) * x ^ 2) := by
    apply ((S.add_pretrimNorm_le P κ ρ s hs.le).trans (add_le_add hS hP)).trans_eq
    exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hm := (hb D.shell.p (S.add P) ρ s hρ hs).trans
    (mul_le_mul_right hpre (ENNReal.ofReal (CL * ρ⁻¹ ^ 2)))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ CL * ρ⁻¹ ^ 2)] at hm
  have hm' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
  have hentry : ‖((S.add P).localReadout (s/2)).quartic‖ ≤
      (((S.add P).localReadout (s/2)).magnitude : ℝ) := by
    exact_mod_cast (le_max_right _ _)
  rw [infraredScale_succ, hjet]
  exact hentry.trans (by simpa only [mul_assoc] using hm')

/-- Elementary absorption estimate: if the quartic readout is `t + O(t²)` and the scalar jet is
`O(t²)` and at most `1/2`, then the normalized beta `Q/(1+z)² − t` is `O(t²)`. -/
theorem abs_div_one_add_sq_sub_le (Q t z A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hQ : |Q - t| ≤ A * t ^ 2) (hz : |z| ≤ B * t ^ 2) (hz2 : |z| ≤ 1 / 2) (ht : |t| ≤ 1) :
    |Q / (1 + z) ^ 2 - t| ≤ 4 * (A + 3 * B) * t ^ 2 := by
  have h1 : 1 / 2 ≤ 1 + z := by have := neg_abs_le z; linarith
  have hpos : 0 < (1 + z) ^ 2 := by positivity
  have hd : 1 / 4 ≤ (1 + z) ^ 2 := by nlinarith
  have hrw : Q / (1 + z) ^ 2 - t = ((Q - t) - t * (2 * z + z ^ 2)) / (1 + z) ^ 2 := by
    field_simp
    ring
  have hzz : |2 * z + z ^ 2| ≤ 3 * (B * t ^ 2) := by
    have hsq : |z ^ 2| ≤ |z| := by
      rw [abs_pow, sq]
      nlinarith [abs_nonneg z]
    calc |2 * z + z ^ 2| ≤ |2 * z| + |z ^ 2| := abs_add_le _ _
      _ ≤ 2 * |z| + |z| := by rw [abs_mul, abs_two]; linarith
      _ ≤ 3 * (B * t ^ 2) := by linarith
  have hnum : |(Q - t) - t * (2 * z + z ^ 2)| ≤ (A + 3 * B) * t ^ 2 := by
    calc |(Q - t) - t * (2 * z + z ^ 2)| ≤ |Q - t| + |t * (2 * z + z ^ 2)| := abs_sub _ _
      _ = |Q - t| + |t| * |2 * z + z ^ 2| := by rw [abs_mul]
      _ ≤ A * t ^ 2 + 1 * (3 * (B * t ^ 2)) := by
          gcongr
      _ = (A + 3 * B) * t ^ 2 := by ring
  rw [hrw, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have ht2 : 0 ≤ (A + 3 * B) * t ^ 2 := by positivity
  nlinarith

/-- The step-zero canonical reference pairing does not depend on the scalar history. -/
theorem criticalCanonicalReferencePairing_zero_eq
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) :
    criticalCanonicalReferencePairing D z 0 = criticalCanonicalReferencePairing D (fun _ => 0) 0 :=
  rfl

/-- The project's first step `j = 0` of `eq:reference-constant-history` (eq. (5.17) [`eq:reference-constant-history`] at
`j = 0`), proved internally from one integration: `|B̂_0(t)| ≤ C₀ t²` for small real `t`. The
quartic readout is `t + O(t²)` (`criticalReferenceQuarticReadout_sub_le_of_oneStepEstimate`),
the scalar jet is `O(t²)` (`criticalReferenceScalarReadout_le_of_oneStepEstimate`), the initial
irrelevant input is zero. CONDITIONAL helper: its only premise is the primitive shell control
(Gram realization and line bounds, `JetKernelTreeShellControl`) of the step-zero matching shell,
which does not depend on `t`. No cancellation input is used. -/
theorem normalizedPureReferenceBeta_zero_le_of_shellControl
    (D : AdaptedInfraredCutoffData) (κ c₁ cΓ : ℝ) (hκ : 0 < κ)
    (hS : Nonempty (JetKernelTreeShellControl
      (criticalCanonicalReferencePairing D (fun _ => 0) 0) κ (infraredScale D.shell 0) c₁ cΓ)) :
    ∃ ε₁ > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, |t| < ε₁ →
      |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C₀ * t ^ 2 := by
  obtain ⟨S⟩ := hS
  obtain ⟨CLq, hCLq, hq⟩ := criticalReferenceQuarticReadout_sub_le_of_oneStepEstimate κ hκ
  obtain ⟨CLs, hCLs, hsc⟩ := criticalReferenceScalarReadout_le_of_oneStepEstimate κ hκ
  have hc₁ : 0 < c₁ := S.line_pos
  have hcΓ : 0 < cΓ := S.gram_pos
  let ρ : ℝ := max 1 (16 * Real.sqrt cΓ)
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  let Cs := jetKernelOneStepSelfConstant
  have hCs : 0 ≤ Cs := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  let Mloc : ℝ := 6 * ρ ^ 2 + ρ ^ 4
  have hM : 0 < Mloc := by positivity
  let Λ := ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖
  let A : ℝ := CLq * ρ⁻¹ ^ 2 * (2 * (c₁ / cΓ) * Mloc ^ 2)
  let B : ℝ := CLs * ρ⁻¹ ^ 2 * (2 * (c₁ / cΓ) * Mloc ^ 2) / Λ
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hres : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    have h34 := jetSharp_normalization_reserve (1 : ℂ) (by norm_num)
    have hq16 : Real.sqrt cΓ / ρ ≤ 1 / 16 := by
      rw [div_le_iff₀ hρ0]
      have : 16 * Real.sqrt cΓ ≤ ρ := le_max_right _ _
      linarith
    linarith
  refine ⟨min (min 1 (cΓ / (c₁ * Mloc))) (1 / (2 * B + 1)), by positivity,
    4 * (A + 3 * B), by positivity, ?_⟩
  intro t ht
  have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))).le
  have htc : |t| ≤ cΓ / (c₁ * Mloc) :=
    (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _))).le
  have htB : |t| < 1 / (2 * B + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let l : ℕ → ℝ := fun _ => t
  let J := criticalCanonicalNormalizationJet D l
  let R := criticalCausalNormalization J
  let g := criticalCanonicalReferencePairing D R.z
  let G := jetKernelCanonicalIntegration g
  let H := criticalCanonicalReadoutHistory l R.z 0
  let s := infraredScale D.shell 0
  let I := G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) 0
  let V := (JetKernel.localize D.shell.p s ⟨0, 0, (t : ℂ)⟩).add I
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hI0 : I = JetKernel.zero D.shell.p :=
    (JetKernel.zero D.shell.p).trim_eq_zero_of_onsite_quadratic_zeroJets
      (fun _ _ _ _ => rfl) (fun _ _ _ h => absurd rfl h) D.shell 0
  have hK : criticalCanonicalReferenceUnrescaled D l R.z 0 = G.integration 0 V := rfl
  have hIn : I.normAt κ ρ s ≤ ENNReal.ofReal 0 := by
    rw [hI0, JetKernel.zero_normAt]
    exact bot_le
  have hV : V.normAt κ ρ s ≤ ENNReal.ofReal (Mloc * |t|) := by
    apply (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans
    have hloc := JetKernel.localize_normAt_le_of_coefficients_le D.shell.p κ ρ s hs
      ⟨0, 0, (t : ℂ)⟩ |t| (abs_nonneg t) (fun _ => by simp) (fun _ _ => by simp)
      (by simp [Complex.norm_real])
    rw [hI0, JetKernel.zero_normAt, add_zero]
    exact hloc
  have hir : I.IsIrrelevant := G.irrelevantFlow_isIrrelevant D.shell H _ 0
  have hsmall : (c₁ / cΓ) * (Mloc * |t|) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left htc (show 0 ≤ c₁ / cΓ * Mloc by positivity)
    have he : c₁ / cΓ * Mloc * (cΓ / (c₁ * Mloc)) = 1 := by field_simp
    nlinarith
  have hA1 : G.OneStepEstimate 0 κ ρ s c₁ cΓ Cs 0 1 := S.oneStepEstimate ρ 0 1 hρ0 (by norm_num)
  have hQ := hq D g 0 I (t : ℂ) ρ c₁ cΓ Cs 0 (Mloc * |t|) 0 hA1 le_rfl hres hρ1 hCs
    (by positivity) le_rfl hV hIn hir (by positivity) hsmall
  have hZ := hsc D g 0 I (t : ℂ) ρ c₁ cΓ Cs 0 (Mloc * |t|) 0 hA1 le_rfl hres hρ1 hCs
    (by positivity) le_rfl hV hIn hir (by positivity) hsmall
  have hz1 : R.z 1 = criticalReferenceScalarReadout D 0 (G.integration 0 V) := by
    have hp (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ 0) :
        criticalExtendPrefix (fun i : Fin (0 + 1) => u i.val) k = u k := by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    rw [(R.step 0).1, ← hK]
    exact congrArg (criticalReferenceScalarReadout D 0)
      (criticalCanonicalReferenceUnrescaled_congr_prefix D 0 (hp l) (hp R.z))
  have hpow : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hQt : |((G.integration 0 V).localReadout (infraredScale D.shell (0 + 1))).quartic.re - t| ≤
      A * t ^ 2 := by
    have hre : ((G.integration 0 V).localReadout (infraredScale D.shell (0 + 1))).quartic.re - t =
        (((G.integration 0 V).localReadout (infraredScale D.shell (0 + 1))).quartic -
          (t : ℂ)).re := by simp
    rw [hre]
    refine (Complex.abs_re_le_norm _).trans (hQ.trans (le_of_eq ?_))
    simp only [A, mul_zero, zero_add, hpow]
    ring
  have hzt : |R.z 1| ≤ B * t ^ 2 := by
    rw [hz1]
    refine hZ.trans (le_of_eq ?_)
    simp only [B, Λ, mul_zero, zero_add, hpow]
    ring
  have hz2 : |R.z 1| ≤ 1 / 2 := by
    have htt : t ^ 2 ≤ |t| := by
      rw [hpow, sq]
      exact mul_le_of_le_one_left (abs_nonneg t) ht1
    have h1 : B * t ^ 2 ≤ B * |t| := mul_le_mul_of_nonneg_left htt hB
    have h2 : B * |t| ≤ B * (1 / (2 * B + 1)) := mul_le_mul_of_nonneg_left htB.le hB
    have h3 : B * (1 / (2 * B + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hbeta : normalizedPureReferenceBeta D (fun _ => t) 0 =
      ((G.integration 0 V).localReadout (infraredScale D.shell (0 + 1))).quartic.re /
        (1 + R.z (0 + 1)) ^ 2 - t := by
    unfold normalizedPureReferenceBeta
    simp only [sourceRGAction_localPart_mk]
    rfl
  rw [hbeta]
  exact abs_div_one_add_sq_sub_le _ t _ A B hA hB hQt hzt hz2 ht1

end TiltedIsing.Impl.RG

/-!
## `normalizedPureReferenceBeta_zero_le_of_shellControl`

```lean
theorem normalizedPureReferenceBeta_zero_le_of_shellControl
 (D: AdaptedInfraredCutoffData) (κ c₁ cΓ : ℝ) (hκ : 0 < κ)
 (hS: Nonempty (JetKernelTreeShellControl
 (criticalCanonicalReferencePairing D (fun _ => 0) 0) κ (infraredScale D.shell 0) c₁ cΓ)):
 ∃ ε₁ > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t: ℝ, |t| < ε₁ →
 |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C₀ * t ^ 2
```

* Source: `eq:reference-constant-history` (eq. (5.17) [`eq:reference-constant-history`]) at `j = 0`; proof as in the proof of
 `lem:reference-history-derivatives` (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]: the scalar tree has two quartic endpoints;
 the proof of Lemma 5.22 [`lem:reference-history-derivatives`]: the propagated one-vertex quartic term is subtracted).
* Role: the premise `h0` of the transfers in `Reference/GMT17PureLocalBetaTransfer` (an external input
 covers only the shells `J ≥ 1`).
* Premise: `hS`, the primitive Gram/line control of the step-zero shell (the matching shell; by
 `criticalCanonicalReferencePairing_zero_eq` it does not depend on the scalar history). Every
 consumer of the canonical recursion takes this datum; it is the uniform shell bound of
 `lem:infrared-covariance` for the normalized propagator, not proved here. CONDITIONAL
 helper; no cancellation input is used.
* Constants: `ε₁, C₀` depend only on `D, κ, c₁, cΓ`; explicit in the proof
 (`ρ = max 1 (16√cΓ)`, `x = (6ρ² + ρ⁴)|t|`, `C₀ = 4(A + 3B)`).
-/
