-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationNormalizedSymbol
public import TiltedIsing.Impl.RG.FirstIntegrationExternalProfileBounds
import Mathlib.Tactic

/-! # Uniform profiles for the two actual external symbols

Step 1 of the proof of Proposition 5.12 [`st:first-external`]. Multiplication of a cutoff by the actual honeycomb
symbol costs one power of the cutoff scale, with no unproved derivative
estimate for the product.
-/

public section
open Classical Filter
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- The rescaled interior-black external profile at a zero of μ
(Step 1 of the proof of Proposition 5.12 [`st:first-external`]). -/
@[expose] noncomputable def firstIntegrationBlackExternalProfile
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (d : ℝ) (q : ℝ × ℝ) : ℂ :=
  firstIntegrationNormalizedSymbol (kasteleynSymbol w) p d q * ζ q

/-- Smoothness of the actual normalized black external symbol. -/
theorem firstIntegrationBlackExternalProfile_contDiff (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (p : ℝ × ℝ) (d : ℝ) :
    ContDiff ℝ ∞ (firstIntegrationBlackExternalProfile w ζ p d) :=
  (firstIntegrationNormalizedSymbol_contDiff (kasteleynSymbol_isGevreyTwo w).1 p d).mul hζ

/-- Multiplication by μ does not enlarge the cutoff's rescaled support. -/
theorem firstIntegrationBlackExternalProfile_support (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (p : ℝ × ℝ) (d : ℝ) :
    Function.support (firstIntegrationBlackExternalProfile w ζ p d) ⊆
      Metric.closedBall (0 : ℝ × ℝ) 2 := by
  intro q hq
  apply hs
  intro hz
  exact hq (by simp [firstIntegrationBlackExternalProfile,hz])

/-- Uniform factorial-square bounds for all black external profiles,
with constants independent of the scale and choice of Fermi point. -/
theorem firstIntegrationBlackExternalProfile_uniform_jets
    (w : LiquidHoneycombWeights) {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ p, kasteleynSymbol w p = 0 →
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ q a b,
      ‖shellMultiPartial (firstIntegrationBlackExternalProfile w ζ p d) (a,b) q‖ ≤
        A*B^(a+b)*(Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨hsm,A,B,hA,hB,hjet⟩ := hζ
  obtain ⟨C,R,hC,hR,hμ⟩ :=
    firstIntegrationNormalizedSymbol_uniform_derivatives (kasteleynSymbol_isGevreyTwo w)
  let S := max B R
  have hS : 0 < S := hB.trans_le (le_max_left _ _)
  refine ⟨C*A,2*S,mul_pos hC hA,by positivity,?_⟩
  intro p hp d hd hd₁ q a b
  by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ) 2
  · have hn := firstIntegrationNormalizedSymbol_contDiff (kasteleynSymbol_isGevreyTwo w).1 p d
    apply shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hn.contDiffOn hsm.contDiffOn
      q (Set.mem_univ q) C A S hC.le hA.le hS.le
    · intro i j
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hn.contDiffOn q
        (Set.mem_univ q) i j).trans ((hμ p hp d hd hd₁ q (by simpa using hq) (i+j)).trans
          (by gcongr; exact le_max_right B R))
    · intro i j
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm.contDiffOn q
        (Set.mem_univ q) i j).trans ((hjet (i+j) q).trans (by gcongr; exact le_max_left B R))
  · have hz : firstIntegrationBlackExternalProfile w ζ p d =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [(Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : ℝ × ℝ) 2)).isOpen_compl.mem_nhds hq] with y hy
      have hζy : ζ y = 0 := by
        by_contra hn
        exact hy (hs hn)
      simp [firstIntegrationBlackExternalProfile,hζy]
    have hzero : shellMultiPartial (firstIntegrationBlackExternalProfile w ζ p d) (a,b) q = 0 := by
      simp only [shellMultiPartial,← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1,0) a
        (infraredDirectionalJet_congr (0,1) b hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero,norm_zero]
    positivity

/-- The rescaled amplitude-one symbol is exactly μ times the ordinary
external cutoff, on the entire carrier, not just off its zeros. -/
theorem firstIntegrationBlackExternalProfile_rescaled (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (d : ℝ) (hd : 0 < d) :
    firstIntegrationRescaledSymbol (firstIntegrationBlackExternalProfile w ζ p d) d 1 p =
      fun k => kasteleynSymbol w k * firstIntegrationRescaledSymbol ζ d 0 p k := by
  funext k
  have he : p+d • (d⁻¹ • (k-p)) = k := by rw [smul_inv_smul₀ hd.ne']; abel
  simp only [firstIntegrationRescaledSymbol,firstIntegrationBlackExternalProfile,
    firstIntegrationNormalizedSymbol,smul_eq_mul,pow_one,pow_zero,one_mul,he]
  field_simp [Complex.ofReal_ne_zero.mpr hd.ne']

end TiltedIsing.Impl.RG
