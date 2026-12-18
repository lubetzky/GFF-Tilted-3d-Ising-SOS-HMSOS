-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.RG.SelectedTwoSourcePeriodicTest
import all TiltedIsing.Impl.RG.UVNativeCellFourier
import all TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Periodic source phases after anchoring the finite-window shell -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The scaled scalar test has period (sL) in its spatial argument,
including the zero transfer. -/
theorem packet8PeriodicShellTest_add_image
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (φ : (ℝ × ℝ) → ℂ)
    (x : ℝ × ℝ) (a : ℤ × ℤ) :
    packet8PeriodicShellTest s L φ (x + referenceUV_imageDisplacement (s*L) a) =
      packet8PeriodicShellTest s L φ x := by
  have hscale :
      s⁻¹ • (x + referenceUV_imageDisplacement (s*L) a) =
        s⁻¹ • x + referenceUV_imageDisplacement L a := by
    apply Prod.ext <;>
      simp only [referenceUV_imageDisplacement, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_add, Prod.snd_add] <;>
      field_simp [hs.ne'] <;> ring
  have he (p y : ℝ × ℝ) :
      Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ)) =
        character p (s⁻¹ • y) := by
    unfold character
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 2
    ring
  unfold packet8PeriodicShellTest
  congr 1
  apply tsum_congr
  intro q
  dsimp only
  rw [he, he, hscale]
  exact congrArg (φ (packet7C3WardPeriodicMode L q) * ·) (source_shift L hL q a (s⁻¹ • x))

/-- The ordered two-source phase survives the actual finite-window
reanchoring. The lift character is the empty fermion product. -/
theorem packet8_finiteWindow_scalarTest_reanchor
    (w : Window) (g : ℝ) (j : ℕ) (φ : (ℝ × ℝ) → ℂ)
    (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
    let s := packet7InitialRadius w.D / 2
    letI : Fact (0 < s * w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let y := G.reanchor (.inr 1) x
    G.phase (.inr 1) x * packet8PeriodicShellTest s w.L φ (y (.inr 0) - y (.inr 1)) =
      packet8PeriodicShellTest s w.L φ (x (.inr 0) - x (.inr 1)) := by
  intro s G y
  letI : Fact (0 < s * w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let T := s*w.L
  let a : Fin 0 ⊕ Fin 2 := .inr 1
  let b : Fin 0 ⊕ Fin 2 := .inr 0
  have hphase : G.phase (.inr 1) x = 1 := by
    change referenceUV_liftSign (referenceUV_wrapImages T a x) = 1
    simp [referenceUV_liftSign]
  let i := referenceUV_liftImageIndex T (x b - x a) (y b)
  let k := referenceUV_liftImageIndex T (x a - x a) (y a)
  have hb : y b = (x b - x a) + referenceUV_imageDisplacement T i :=
    referenceUV_wrapReanchor_apply_eq_add_image T a x b
  have ha : y a = (x a - x a) + referenceUV_imageDisplacement T k :=
    referenceUV_wrapReanchor_apply_eq_add_image T a x a
  have he : y b - y a = (x b - x a) + referenceUV_imageDisplacement T (i-k) := by
    rw [hb, ha, imageDisplacement_sub]
    abel
  rw [hphase, one_mul]
  change packet8PeriodicShellTest s w.L φ (y b - y a) = _
  rw [he, packet8PeriodicShellTest_add_image (packet7InitialRadius_half_pos w.D) w.pos]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
