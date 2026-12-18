-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedScalar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Closing the exponent from the tested Ward identity, the proof of Proposition 5.50 [`thm:sharp-source-flow`] -/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The canonical Ward symbol, with the constant chart phase absorbed in
the prefactor of the multiplier. -/
@[expose] noncomputable def canonicalWardSymbol (w : ℝ) (p : ℝ × ℝ) : ℂ :=
  (w : ℂ) * (p.2 : ℂ) - Complex.I * (p.1 : ℂ)

/-- Equality of the Fourier shell readout and the Ward multiplier on smooth
real tests supported away from zero. The UV part is part of the left side. -/
@[expose] def TestedWardIdentity (R w : ℝ) (shellSum prefactor : (ℝ × ℝ) → ℂ) : Prop :=
  ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
    (∫ p, φ p • shellSum p) =
      ∫ p, φ p • (prefactor p * (star (canonicalWardSymbol w p) / canonicalWardSymbol w p))

/-- The Ward comparison of the proof of Proposition 5.50 [`thm:sharp-source-flow`]; Lemma 5.51 [`lem:reference-terminal-tail`], with the
test applied separately to the UV scalar and each signed plane shell. -/
@[expose] def TestedShellWardIdentity (R w : ℝ) (uv : (ℝ × ℝ) → ℂ)
    (S : ℕ → (ℝ × ℝ) → ℂ) (prefactor : (ℝ × ℝ) → ℂ) : Prop :=
  ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
    (∫ p, φ p • uv p) + (∑' j, ∫ p, φ p • S j p) =
      ∫ p, φ p • (prefactor p * (star (canonicalWardSymbol w p) / canonicalWardSymbol w p))

private theorem integrable_test_smul {U : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℝ}
    {f : (ℝ × ℝ) → ℂ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ U) (hf : ContinuousOn f U) : Integrable (fun p => φ p • f p) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (hφ.continuousOn.smul (hf.mono hsupp)).integrableOn_compact hcφ
  · intro p hp
    apply subset_tsupport φ
    exact fun hz => hp (by simp [hz])

/-- A summable uniform majorant on the momentum ball allows interchange
with each compactly supported test, as in the contraction branch of
the proof of Proposition 5.50 [`thm:sharp-source-flow`]. -/
theorem TestedShellWardIdentity.of_summable_majorant {R w : ℝ}
    {uv A : (ℝ × ℝ) → ℂ} {S : ℕ → (ℝ × ℝ) → ℂ} {b : ℕ → ℝ}
    (hWard : TestedShellWardIdentity R w uv S A)
    (hUV : ContinuousOn uv (ball 0 R)) (hS : ∀ j, ContinuousOn (S j) (ball 0 R))
    (hb : Summable b) (hbound : ∀ j p, p ∈ ball 0 R → ‖S j p‖ ≤ b j) :
    TestedWardIdentity R w (fun p => uv p + ∑' j, S j p) A := by
  intro φ hφ hcφ hsupp
  have hsub : tsupport φ ⊆ ball (0 : ℝ × ℝ) R := hsupp.trans sdiff_subset
  have hzero (p : ℝ × ℝ) (hp : p ∉ ball 0 R) : φ p = 0 := by
    by_contra h
    exact hp (hsub (subset_tsupport φ h))
  have hFi (j : ℕ) := integrable_test_smul hφ.continuous hcφ hsub (hS j)
  have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hcφ
  have hboundi (j : ℕ) : (∫ p, ‖φ p • S j p‖) ≤ (∫ p, ‖φ p‖) * b j := by
    rw [← integral_mul_const]
    apply integral_mono (hFi j).norm (hφi.norm.mul_const _)
    intro p
    change ‖φ p • S j p‖ ≤ ‖φ p‖ * b j
    rw [norm_smul]
    by_cases hp : p ∈ ball (0 : ℝ × ℝ) R
    · exact mul_le_mul_of_nonneg_left (hbound j p hp) (norm_nonneg _)
    · simp [hzero p hp]
  have hsum := (hb.mul_left (∫ p, ‖φ p‖)).of_nonneg_of_le
    (fun j => integral_nonneg (fun p => norm_nonneg (φ p • S j p))) hboundi
  have hφsum (p : ℝ × ℝ) : (∑' j, φ p • S j p) = φ p • ∑' j, S j p := by
    by_cases hp : p ∈ ball (0 : ℝ × ℝ) R
    · exact ((hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbound j p hp)).of_norm)
        |>.tsum_const_smul (φ p)
    · simp [hzero p hp]
  have hswap := integral_tsum_of_summable_integral_norm hFi hsum
  simp only [hφsum] at hswap
  simp only [smul_add, integral_add (integrable_test_smul hφ.continuous hcφ hsub hUV)
    (integrable_test_smul hφ.continuous hcφ hsub (continuousOn_tsum hS hb hbound)), ← hswap]
  exact hWard φ hφ hcφ hsupp

private theorem canonicalWardSymbol_ne_zero {w : ℝ} (hw : w ≠ 0) {p : ℝ × ℝ}
    (hp : p ≠ 0) : canonicalWardSymbol w p ≠ 0 := by
  intro h
  apply hp
  have hr : w * p.2 = 0 := by simpa [canonicalWardSymbol, Complex.mul_re] using
    (congrArg Complex.re h)
  have hi : p.1 = 0 := by simpa [canonicalWardSymbol, Complex.mul_im] using congrArg Complex.im h
  exact Prod.ext hi ((mul_eq_zero.mp hr).resolve_left hw)

private theorem ward_tests_eqOn {R w : ℝ} {S A : (ℝ × ℝ) → ℂ} (hw : w ≠ 0)
    (hS : ContinuousOn S (ball 0 R)) (hA : ContinuousOn A (ball 0 R))
    (htested : TestedWardIdentity R w S A) :
    EqOn S (fun p => A p * (star (canonicalWardSymbol w p) / canonicalWardSymbol w p))
      (ball 0 R \ {0}) := by
  let U := ball (0 : ℝ × ℝ) R \ {0}
  let W (p : ℝ × ℝ) := A p * (star (canonicalWardSymbol w p) / canonicalWardSymbol w p)
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hL : ContinuousOn (canonicalWardSymbol w) U := by
    unfold canonicalWardSymbol
    fun_prop
  have hW : ContinuousOn W U := (hA.mono sdiff_subset).mul (hL.star.div hL
    (fun p hp => canonicalWardSymbol_ne_zero hw (by simpa using hp.2)))
  have hSU := hS.mono (sdiff_subset : U ⊆ ball 0 R)
  have hae : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ U → (S - W) p = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hSU.sub hW).locallyIntegrableOn hU.measurableSet)
    intro φ hφ hcφ hsupp
    have hSi := integrable_test_smul hφ.continuous hcφ hsupp hSU
    have hWi := integrable_test_smul hφ.continuous hcφ hsupp hW
    simpa only [Pi.sub_apply, smul_sub, integral_sub hSi hWi, sub_eq_zero] using
      htested φ hφ hcφ hsupp
  refine MeasureTheory.Measure.eqOn_open_of_ae_eq
    (μ := (volume : Measure (ℝ × ℝ))) ?_ hU hSU hW
  change ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict U, S p = W p
  exact (ae_restrict_iff' hU.measurableSet).2 (hae.mono fun p hp hpu => sub_eq_zero.mp (hp hpu))

/-- On the two canonical axes the Ward ratio is respectively minus one and
one. A tested identity with a nonzero prefactor forbids a continuous
extension of the shell multiplier to zero. -/
theorem not_testedWardIdentity_of_continuous {R w : ℝ} {S A : (ℝ × ℝ) → ℂ}
    (hR : 0 < R) (hw : w ≠ 0) (hS : ContinuousOn S (ball 0 R))
    (hA : ContinuousOn A (ball 0 R)) (hA0 : A 0 ≠ 0) :
    ¬ TestedWardIdentity R w S A := by
  intro htested
  have hEq := ward_tests_eqOn hw hS hA htested
  have h0 : (0 : ℝ × ℝ) ∈ ball 0 R := mem_ball_self hR
  have hleft : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝[>] 0) (𝓝 (0 : ℝ × ℝ)) := by
    exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝[>] 0) (𝓝 (0 : ℝ × ℝ)) := by
    exact (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hSl := (hS.continuousAt (isOpen_ball.mem_nhds h0)).tendsto.comp hleft
  have hSr := (hS.continuousAt (isOpen_ball.mem_nhds h0)).tendsto.comp hright
  have hAl := (hA.continuousAt (isOpen_ball.mem_nhds h0)).tendsto.comp hleft
  have hAr := (hA.continuousAt (isOpen_ball.mem_nhds h0)).tendsto.comp hright
  have hl : S 0 = - A 0 := by
    refine tendsto_nhds_unique hSl (hAl.neg.congr' ?_)
    filter_upwards [hleft.eventually (isOpen_ball.mem_nhds h0), ht] with t hball ht'
    have hne : (t, (0 : ℝ)) ≠ 0 := fun h => ht'.ne' (congrArg Prod.fst h)
    have hz : canonicalWardSymbol w (t, 0) ≠ 0 := canonicalWardSymbol_ne_zero hw hne
    have hstar : star (canonicalWardSymbol w (t, 0)) = - canonicalWardSymbol w (t, 0) := by
      simp [canonicalWardSymbol]
    change -A (t, 0) = S (t, 0)
    rw [hEq (show (t, 0) ∈ ball 0 R \ {0} from ⟨hball, hne⟩)]
    dsimp only
    rw [hstar, neg_div, div_self hz, mul_neg, mul_one]
  have hr : S 0 = A 0 := by
    refine tendsto_nhds_unique hSr (hAr.congr' ?_)
    filter_upwards [hright.eventually (isOpen_ball.mem_nhds h0), ht] with t hball ht'
    have hne : ((0 : ℝ), t) ≠ 0 := fun h => ht'.ne' (congrArg Prod.snd h)
    have hz : canonicalWardSymbol w (0, t) ≠ 0 := canonicalWardSymbol_ne_zero hw hne
    have hstar : star (canonicalWardSymbol w (0, t)) = canonicalWardSymbol w (0, t) := by
      simp [canonicalWardSymbol]
    change A (0, t) = S (0, t)
    rw [hEq (show (0, t) ∈ ball 0 R \ {0} from ⟨hball, hne⟩)]
    dsimp only
    rw [hstar, div_self hz, mul_one]
  exact hA0 (neg_eq_self.mp (hl.symm.trans hr))

/-- A chartwise real overlap suffices to identify two holomorphic tested
readouts on the common complex disc. -/
theorem eqOn_disc_of_real_overlap {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 r)) (hG : AnalyticOnNhd ℂ G (ball 0 r))
    (heq : ∀ g : ℝ, |g| < s → F g = G g) :
    EqOn F G (ball 0 r) := by
  apply hF.eqOn_of_preconnected_of_frequently_eq hG (convex_ball (0 : ℂ) r).isPreconnected
    (mem_ball_self hr)
  have ht : Tendsto (fun g : ℝ => (g : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hpunct : Tendsto (fun g : ℝ => (g : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ht, hpos.mono fun t ht' => ?_⟩
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
    exact ht0
  apply hpunct.frequently
  apply Eventually.frequently
  filter_upwards [ht.eventually (isOpen_ball.mem_nhds (mem_ball_self hs))] with t ht'
  exact heq t (by simpa [mem_ball_zero_iff] using ht')

/-- Apply the real-overlap identity theorem separately to each punctured
momentum test. The disc radius is independent of the test. -/
theorem testedWardIdentity_of_real_overlap {r s R w : ℝ} (hr : 0 < r) (hs : 0 < s)
    {S A : ℂ → (ℝ × ℝ) → ℂ}
    (hhol : ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      AnalyticOnNhd ℂ (fun g => ∫ p, φ p • S g p) (ball 0 r) ∧
        AnalyticOnNhd ℂ (fun g =>
          ∫ p, φ p • (A g p * (star (canonicalWardSymbol w p) / canonicalWardSymbol w p)))
          (ball 0 r))
    (hreal : ∀ g : ℝ, |g| < s → TestedWardIdentity R w (S g) (A g)) :
    ∀ g ∈ ball (0 : ℂ) r, TestedWardIdentity R w (S g) (A g) := by
  intro g hg φ hφ hcomp hsupp
  obtain ⟨hS, hA⟩ := hhol φ hφ hcomp hsupp
  exact eqOn_disc_of_real_overlap hr hs hS hA
    (fun t ht => hreal t ht φ hφ hcomp hsupp) hg

/-- Continue the UV term plus the sum of tested shells on the common
complex disc from a real overlap, as in the proof of Proposition 5.50 [`thm:sharp-source-flow`]. -/
theorem testedShellWardIdentity_of_real_overlap {r s R w : ℝ} (hr : 0 < r) (hs : 0 < s)
    {uv A : ℂ → (ℝ × ℝ) → ℂ} {S : ℂ → ℕ → (ℝ × ℝ) → ℂ}
    (hhol : ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      AnalyticOnNhd ℂ (fun g => (∫ p, φ p • uv g p) + (∑' j, ∫ p, φ p • S g j p))
        (ball 0 r) ∧
        AnalyticOnNhd ℂ (fun g =>
          ∫ p, φ p • (A g p * (star (canonicalWardSymbol w p) / canonicalWardSymbol w p)))
          (ball 0 r))
    (hreal : ∀ g : ℝ, |g| < s → TestedShellWardIdentity R w (uv g) (S g) (A g)) :
    ∀ g ∈ ball (0 : ℂ) r, TestedShellWardIdentity R w (uv g) (S g) (A g) := by
  intro g hg φ hφ hcomp hsupp
  obtain ⟨hS, hA⟩ := hhol φ hφ hcomp hsupp
  exact eqOn_disc_of_real_overlap hr hs hS hA
    (fun t ht => hreal t ht φ hφ hcomp hsupp) hg

/-- The inverse multiplier has its maximum at zero once contraction has
been ruled out everywhere on the complex disc. -/
theorem rho_eq_one_of_norm_ge_one {r : ℝ} {rho : ℂ → ℂ} (hr : 0 < r)
    (hhol : AnalyticOnNhd ℂ rho (ball 0 r)) (hzero : rho 0 = 1)
    (hsize : ∀ g ∈ ball (0 : ℂ) r, 1 ≤ ‖rho g‖) :
    EqOn rho (fun _ => 1) (ball 0 r) := by
  have hnz (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) : rho g ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hsize g hg))
  have hinv : DifferentiableOn ℂ (fun g => (rho g)⁻¹) (ball 0 r) :=
    hhol.differentiableOn.inv hnz
  have hmax : IsMaxOn (norm ∘ fun g => (rho g)⁻¹) (ball (0 : ℂ) r) 0 := by
    intro g hg
    change ‖(rho g)⁻¹‖ ≤ ‖(rho 0)⁻¹‖
    rw [norm_inv, hzero, inv_one, norm_one]
    exact inv_le_one_of_one_le₀ (hsize g hg)
  have h := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) r).isPreconnected
    isOpen_ball hinv (mem_ball_self hr) hmax
  intro g hg
  have he : (rho g)⁻¹ = 1 := by simpa [hzero] using h hg
  simpa using congrArg Inv.inv he

end TiltedIsing.Impl.Reference.Packet7R1
