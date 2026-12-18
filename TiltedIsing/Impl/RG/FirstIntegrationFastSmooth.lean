-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
public import TiltedIsing.Impl.RG.FirstIntegrationAnchoredFatGain
public import TiltedIsing.Impl.RG.FirstIntegrationExternalProfiles
import Mathlib.Tactic

/-! # Removing the actual fast multiplier's Fermi-point singularities

§5.3 [`sec:first-integration`]. The numerator is identically zero on a neighborhood
of either zero of μ. Smoothness at a zero is proved by that local identity,
without differentiating a totalized reciprocal at its singularity.
-/

public section
open Classical Filter
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- The actual fast multiplier vanishes identically near each Fermi
point. This is a germ equality, including the singular point itself. -/
theorem firstIntegrationFastMultiplier_eventually_zero (D : FirstIntegrationCutoff)
    (p : ℝ × ℝ) (hp : p = liquidRootPlus D.weights ∨ p = liquidRootMinus D.weights) :
    firstIntegrationFastMultiplier D =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) := by
  have hc : Continuous (fun k : ℝ × ℝ => momentumNorm (k-p)) := by
    fun_prop [momentumNorm]
  have hopen : IsOpen {k : ℝ × ℝ | momentumNorm (k-p) < D.d.val} :=
    isOpen_lt hc continuous_const
  have hmem : p ∈ {k : ℝ × ℝ | momentumNorm (k-p) < D.d.val} := by
    simpa [momentumNorm] using D.d.property
  filter_upwards [hopen.mem_nhds hmem] with k hk
  have hchi : D.chi k = 1 := by
    apply D.chi_one
    rcases hp with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  simp [firstIntegrationFastMultiplier,hchi]

/-- Smoothness of the actual fast multiplier at every point of the
momentum square, including both Fermi points and its boundary. -/
theorem firstIntegrationFastMultiplier_contDiffAt (D : FirstIntegrationCutoff)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare) :
    ContDiffAt ℝ ∞ (firstIntegrationFastMultiplier D) k := by
  by_cases hμ : kasteleynSymbol D.weights k = 0
  · have hp := (kasteleynSymbol_zero_iff_liquidRoots D.weights k hk).mp hμ
    exact contDiffAt_const.congr_of_eventuallyEq
      (firstIntegrationFastMultiplier_eventually_zero D k hp)
  · have hchi := D.chi_smooth
    change ContDiffAt ℝ ∞ (fun k => ((1-D.chi k : ℝ) : ℂ)/kasteleynSymbol D.weights k) k
    have hn : ContDiffAt ℝ ∞ (fun q => ((1-D.chi q : ℝ) : ℂ)) k :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hchi)).contDiffAt
    have he : ContDiff ℝ ∞ Complex.exp := (show ContDiff ℂ ∞ Complex.exp from Complex.contDiff_exp).restrict_scalars ℝ
    have h₁ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Complex.exp (Complex.I*(q.1 : ℂ))) :=
      he.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
    have h₂ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Complex.exp (Complex.I*(q.2 : ℂ))) :=
      he.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
    have hd : ContDiffAt ℝ ∞ (kasteleynSymbol D.weights) k :=
      ((contDiff_const.add (contDiff_const.mul h₁)).add (contDiff_const.mul h₂)).contDiffAt
    have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (kasteleynSymbol D.weights k) :=
      (contDiffAt_inv ℂ hμ).restrict_scalars ℝ
    convert hn.mul (hi.comp k hd) using 1
    funext q
    exact div_eq_mul_inv _ _

end TiltedIsing.Impl.RG
