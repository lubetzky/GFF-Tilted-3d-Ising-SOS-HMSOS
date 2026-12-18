-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSourceSymmetry
public import TiltedIsing.Impl.Reference.C3QuarticConjugateReadout
import TiltedIsing.Impl.Reference.C3QuarticLocalUniform
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # Conjugate reflection of the active signed density probe -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed diagonal read is real on the active quarter-turn
eigenspace when the insertion changes sign under conjugate reflection.
The three quarter turns move the probe from its native corner to the
reflected corner without changing the active read. -/
theorem nativeOutgoingProbe_im_eq_zero_of_reflection
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hDiv : (nativeDivisor D g j).im = 0)
    (Y : Alg (irDim (packet7InitialRadius D) L))
    (hTurn : packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y =
      (Complex.I * ((w : ℤ) : ℂ)) • Y)
    (hReflect : packet7C3ConjugateModes (packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (packet7InitialRadius_pos D) hL)
      (Equiv.refl ℤˣ)) Y = -Y) :
    (nativeOutgoingProbe D g w L j Y).im = 0 := by
  let c := packet7InitialRadius D
  let hc : 0 < c := packet7InitialRadius_pos D
  let μ := Complex.I * ((w : ℤ) : ℂ)
  let R := packet7C3ReflectEquiv
  let e := packet7C3ModeRelabel R (fun _ => packet7C3ReflectMode_mem_irModes hc hL)
    (Equiv.refl ℤˣ)
  let K (n : ℤ × ℤ) := twoPointKernel c L Y n w
  have hμ : μ ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (Units.ne_zero w))
  have hRotate (n : ℤ × ℤ) : K (referenceDensityQuarterTurn n) = K n := by
    have h := packet7C3QuarterTurnMap_twoPointKernel hc hL Y n w
    rw [hTurn, ← nativeSourceProbe_eq_twoPointKernel, map_smul, smul_eq_mul,
      nativeSourceProbe_eq_twoPointKernel] at h
    exact mul_left_cancel₀ hμ h
  let n : ℤ × ℤ := (0, 0)
  have hr : R n ∈ irModes c L := (packet7C3ReflectMode_mem_irModes hc hL (n := n)).2 hn
  have hConj : K (R n) = star (K n) := by
    have hPair := packet7C3ConjugateModes_pairCoeff e (irEquiv c L (⟨n,hn⟩,w)) Y
    rw [show e (irEquiv c L (⟨n,hn⟩,w)) = irEquiv c L (⟨R n,hr⟩,w) from
      packet7C3ModeRelabel_apply _ _ _ _ _, hReflect] at hPair
    change twoPointKernel c L Y (R n) w = star (twoPointKernel c L Y n w)
    rw [twoPointKernel, dite_eq_left hr, twoPointKernel, dite_eq_left hn]
    have hNeg : pairCoeff (-Y) (irEquiv c L (⟨R n,hr⟩,w)) =
        -pairCoeff Y (irEquiv c L (⟨R n,hr⟩,w)) := by
      simp only [pairCoeff, map_neg, Finsupp.neg_apply]
    rw [hNeg, neg_inj] at hPair
    rw [hPair, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
    exact mul_comm _ _
  have hCorner : K (R n) = K n := by
    have hOrbit : referenceDensityQuarterTurn (referenceDensityQuarterTurn
        (referenceDensityQuarterTurn n)) = R n := by decide
    rw [← hOrbit, hRotate, hRotate, hRotate]
  have hReal : (K n).im = 0 := Complex.conj_eq_iff_im.mp (hConj.symm.trans hCorner)
  simp only [nativeOutgoingProbe, LinearMap.smul_apply, nativeSourceProbe_eq_twoPointKernel,
    smul_eq_mul, Complex.mul_im, Complex.inv_im, hDiv, neg_zero, zero_div]
  change _ * (K n).im + 0 * _ = 0
  rw [hReal, mul_zero, zero_mul, add_zero]

/-- At a fixed lag, convergence of the signed finite column and a
common complex bound on its finite-period holomorphic functions give
holomorphy on the half disc. The bound can depend on the depth and lag. -/
theorem nativeLag_holomorphic_of_finite_column_bounds
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (j l : ℕ) {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (K : ℂ → ℂ) :
    let F (L : ℝ) (g : ℂ) := nativeBirthColumn D g w L j (j-l) +
      if l = j then nativeInitialColumn D g w L j else 0
    (∀ᶠ L : ℝ in atTop,
      DifferentiableOn ℂ (F L) (ball 0 r) ∧ ∀ g ∈ ball (0 : ℂ) r, ‖F L g‖ ≤ M) →
    (∀ g ∈ ball (0 : ℂ) r, Tendsto (fun L => F L g) atTop (𝓝 (K g))) →
    DifferentiableOn ℂ K (ball 0 (r/2)) := by
  intro F hFinite hLimit
  exact (packet7C3_tendstoLocallyUniformlyOn_halfBall_of_bounded hr hM hFinite hLimit).differentiableOn
    (hFinite.mono fun _ h => h.1.mono (ball_subset_ball (half_le_self hr.le))) isOpen_ball

end TiltedIsing.Impl.Reference.Packet7R1
