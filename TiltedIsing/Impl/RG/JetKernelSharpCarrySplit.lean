-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCarry
public import TiltedIsing.Impl.RG.JetKernelTrimAdd
public import TiltedIsing.Impl.RG.JetKernelLocalSupport
public import TiltedIsing.Impl.RG.JetKernelLocalNorm
import Mathlib.Tactic

/-!
# Splitting the carry before trimming estimates

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The normalized
irrelevant kernel is retained with constant one. The trimming constant
is charged only to the perturbation.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Normalization distributes over a finite kernel sum exactly. -/
theorem JetKernel.normalize_add {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p) (ζ : ℂ) :
    (K.add L).normalize ζ = (K.normalize ζ).add (L.normalize ζ) := by
  apply JetKernel.ext_value
  funext n a x
  exact mul_add _ _ _

/-- Normalized local endpoints remain on site and finite in every norm. -/
theorem JetKernel.normalize_localize_finiteAt (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) (ζ : ℂ) (κ ρ t : ℝ) :
    ((JetKernel.localize p s l).normalize ζ).FiniteAt κ ρ t := by
  have hsite : ((JetKernel.localize p s l).normalize ζ).IsOnsite := by
    intro n a x hx
    change _ * _ = 0
    rw [JetKernel.localize_isOnsite p s l n a x hx, mul_zero]
  apply hsite.finiteAt_of_degree_bound 4 _ κ ρ t
  intro n hn a x
  change _ * _ = 0
  rw [JetKernel.localize_value_eq_zero_of_four_lt p s l n hn a x, mul_zero]

/-- Field normalization cannot turn a local endpoint into an irrelevant
one. Its sampled remainder still vanishes exactly. -/
theorem JetKernel.trim_normalize_localize (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) (ζ : ℂ) (D : InfraredShellData) (k : ℕ) :
    ((JetKernel.localize p s l).normalize ζ).trim D k = JetKernel.zero p := by
  have hr : ((JetKernel.localize p s l).normalize ζ).retainIrrelevant =
      JetKernel.zero p := by
    apply JetKernel.ext_value
    funext n a x
    have hh := congrFun (congrFun (congrFun
      (congrArg JetKernel.value (JetKernel.localize_retainIrrelevant_eq_zero p s l)) n) a) x
    change (if jetIrrelevantWord a then ζ⁻¹ ^ (n / 2) * _ else 0) = 0
    change (if jetIrrelevantWord a then _ else 0) = 0 at hh
    split_ifs with ha
    · rw [if_pos ha] at hh
      rw [hh, mul_zero]
    · rfl
  have hsite : ((JetKernel.localize p s l).normalize ζ).IsOnsite := by
    intro n a x hx
    change _ * _ = 0
    rw [JetKernel.localize_isOnsite p s l n a x hx, mul_zero]
  unfold JetKernel.trim
  rw [hr, JetKernel.ofRelative_eq_zero p _ (hsite.trimRelativeCoefficients_eq_zero D k)]
  apply JetKernel.ext_value
  funext n a x
  exact add_zero _

/-- A finite perturbation of an irrelevant carry is trimmed additively;
the carry itself is unchanged. Finiteness is only used for the genuine
Taylor sums. -/
theorem JetKernel.IsIrrelevant.trim_add_normalize_eq
    {p : Fin 2 → ℝ × ℝ} {I : JetKernel p} (hI : I.IsIrrelevant)
    (P : JetKernel p) (ζ : ℂ) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hIf : I.FiniteAt κ ρ s) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hP : P.FiniteAt κ ρ (s / 2))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k) :
    ((I.normalize ζ).add P).trim D k = (I.normalize ζ).add (P.trim D k) := by
  have hi : (I.normalize ζ).FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt (hI.carry_bound ζ hζ κ ρ s hκ.le hρ.le hs)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIf)
  rw [JetKernel.trim_add_of_finiteAt hi hP hκ hρ (by positivity) D k hd,
    (hI.normalize ζ).trim_eq D k]

end TiltedIsing.Impl.RG
