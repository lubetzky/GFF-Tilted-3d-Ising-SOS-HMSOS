-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticPreparedReadout
import all TiltedIsing.Impl.Reference.C3QuarticConjugateReadout
import all TiltedIsing.Impl.Reference.C3QuarticConjugateRestart
import TiltedIsing.Impl.Reference.C3QuarticConjugateShell
import TiltedIsing.Impl.Reference.C3QuarticInversion
import TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import Mathlib.Tactic

/-! # Reflection and chirality exchange of the prepared quadratic -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem twoPointKernel_conjugateExchange (c L : ℝ)
    (V : Alg (irDim c L)) (n : ℤ × ℤ) (w : ℤˣ) :
    let ek := packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
    twoPointKernel c L (packet7C3ConjugateModes ek V) n (-w) =
      -star (twoPointKernel c L V n w) := by
  intro ek
  by_cases hn : n ∈ irModes c L
  · have he : ek (irEquiv c L (⟨n,hn⟩,w)) = irEquiv c L (⟨n,hn⟩,-w) :=
      packet7C3ModeRelabel_apply _ _ _ _ _
    simp only [twoPointKernel, dif_pos hn, ← he, packet7C3ConjugateModes_pairCoeff,
      star_mul, star_pow, Complex.star_def, Complex.conj_ofReal, mul_neg]
    rw [mul_comm]
  · simp [twoPointKernel, hn]

private theorem native_reflectExchange_torus (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (j : ℕ) (n : ℤ × ℤ) (w : ℤˣ),
        let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
        twoPointKernel c L V (packet7C3ReflectEquiv n) (-w) = twoPointKernel c L V n w := by
  intro P c
  obtain ⟨γ,hγ,H⟩ := packet7C3WardUVWeight_ordinary_coord_tendsto G
  have hc : 0 < c := by
    have hs : 0 < c / 2 := (packet7C3_selectedTopCarrier G).1
    linarith
  refine ⟨γ,hγ,?_⟩
  intro g hg L hL hSide j n w Vj
  let er := packet7C3ModeRelabel packet7C3ReflectEquiv
    (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
  let ek : Equiv.Perm (Fin (irDim c L)) :=
    packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
  let A := packet7C3ConjugateModes er
  let B := packet7C3ConjugateModes ek
  let V k := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g k
  have hInv (k : ℕ) : A (B (V k L)) = V k L := by
    induction k with
    | zero =>
      let W := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L
      let X N := logNormalized (W N)
      have hX := H L hL hSide g hg
      have hB := fun T => conjugateModes_coord_tendsto (e := ek) X (V 0 L) hX T
      apply (basis (irDim c L)).ext_elem_iff.mpr
      intro S
      have hAB := conjugateModes_coord_tendsto (e := er)
        (fun N => B (X N)) (B (V 0 L)) hB S
      have hEq : ∀ᶠ N in atTop, A (B (X N)) = X N := by
        filter_upwards [retainedModes_eventually_uv (c := c) hL] with N hcb
        have he := packet7C3ConjugateModes_uvWeight_exchange P packet7C3UVProfile c
          packet7Gaussian g L N hcb
        have hr := packet7C3ConjugateModes_uvWeight_reflect P packet7C3UVProfile c hc
          packet7Gaussian (star g) L hL N hcb
        dsimp only at he hr
        simp only [A, B, X, W, packet7C3ConjugateModes_logNormalized, ek, er, he, hr, star_star]
      exact tendsto_nhds_unique (hAB.congr' (hEq.mono fun _ h =>
        congrArg ((basis (irDim c L)).coord S) h)) (hX S)
    | succ k ih =>
      let z := P.scalarRatio (limitLocalValues c (V k))
      let next (a : ℂ) (X : Alg (irDim c L)) :=
        logNormalized (partialWick (P.shellCovariance c L k a)
          (expTrunc (substitute (gmt20NativeShellInput P c L a X))))
      have hB : B (next z (V k L)) = next (star z) (B (V k L)) :=
        packet7C3ConjugateModes_nativeShell_exchange P c L k z (V k L)
      have hA : A (next (star z) (B (V k L))) = next (star (star z)) (A (B (V k L))) :=
        packet7C3ConjugateModes_nativeShell_reflect P hc hL k (star z) (B (V k L))
      change A (B (next z (V k L))) = next z (V k L)
      rw [hB, hA, star_star, ih]
  have h₁ := twoPointKernel_conjugateReflect hc hL (B Vj) n (-w)
  have h₂ := twoPointKernel_conjugateExchange c L Vj n w
  change twoPointKernel c L (A (B Vj)) (packet7C3ReflectEquiv n) (-w) =
    -star (twoPointKernel c L (B Vj) n (-w)) at h₁
  change twoPointKernel c L (B Vj) n (-w) = -star (twoPointKernel c L Vj n w) at h₂
  rw [show A (B Vj) = Vj from hInv j, h₂, star_neg, star_star, neg_neg] at h₁
  exact h₁

/-- Chirality exchange combined with a momentum reflection is a symmetry
of the actual complex C.3 history. At large finite periods the first
slopes agree and the second slopes are opposite. This uses the actual
scalar sequence, whose complex conjugates cancel in the combined step. -/
theorem packet7C3Native_finiteGrad_reflectExchange (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (j : ℕ) (w : ℤˣ),
        let a := finiteLocalValues c L
          (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)
        (a.grad (-w)).1 = (a.grad w).1 ∧ (a.grad (-w)).2 = -(a.grad w).2 := by
  intro P c
  obtain ⟨γ,hγ,H⟩ := native_reflectExchange_torus G
  refine ⟨γ,hγ,?_⟩
  intro g hg L hL hSide j w a
  have h₀ := H g hg L hL hSide j (0,0) w
  have h₁ := H g hg L hL hSide j (-1,0) w
  have h₂ := H g hg L hL hSide j (0,-1) w
  have h₃ := H g hg L hL hSide j (-1,-1) w
  dsimp only at h₀ h₁ h₂ h₃
  rw [show packet7C3ReflectEquiv (0,0) = (0,-1) by rfl] at h₀
  rw [show packet7C3ReflectEquiv (-1,0) = (-1,-1) by rfl] at h₁
  rw [show packet7C3ReflectEquiv (0,-1) = (0,0) by norm_num [packet7C3ReflectEquiv,
    Function.Involutive.toPerm, packet7C3ReflectMode]] at h₂
  rw [show packet7C3ReflectEquiv (-1,-1) = (-1,0) by norm_num [packet7C3ReflectEquiv,
    Function.Involutive.toPerm, packet7C3ReflectMode]] at h₃
  dsimp only [a, finiteLocalValues]
  rw [h₀, h₁, h₂, h₃]
  exact ⟨by ring, by ring⟩

/-- In the complex native flow the prepared quadratic has zero mass
and zero second slope in both chiralities. The remaining slope is the
same first-coordinate residual in both chiralities. The volume-limit
hypothesis concerns the incoming potential at the depth being prepared. -/
theorem packet7C3Native_preparedLocalValues_of_converge (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ → ∀ j : ℕ,
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
      let a := limitLocalValues c V
      let z := P.scalarRatio a
      let U L := gmt20NativeShellInput P c L z (V L)
      let b := limitLocalValues c U
      LocalValuesConverge c V → LocalValuesConverge c U ∧ b.nu = 0 ∧
        b.grad = (fun _ => (((a.grad 1).1 - z * Complex.I * P.sqrtDisc) / (1+z), 0)) ∧
        b.quartic = a.quartic / (1+z)^2 := by
  intro P c
  obtain ⟨r,hr,H⟩ := packet7C3Native_finiteGrad_reflectExchange G
  obtain ⟨s,hs,Hν⟩ := packet7C3NativePotential_limitLocalValues_nu_eq_zero G
  have hc2 : 0 < c / 2 := (packet7C3_selectedTopCarrier G).1
  have hc : 0 < c := by linarith
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro g hg j V a z U b hV
  have hLg : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ (c/2)*L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1/(c/2))] with L hL hSide
    exact ⟨hL, by simpa only [mul_comm (c/2) L] using (div_le_iff₀ hc2).mp hSide⟩
  have hGrad : ∀ᶠ L : ℝ in atTop,
      ((finiteLocalValues c L (V L)).grad (-1)).1 = ((finiteLocalValues c L (V L)).grad 1).1 ∧
      ((finiteLocalValues c L (V L)).grad (-1)).2 = -((finiteLocalValues c L (V L)).grad 1).2 :=
    hLg.mono fun L hL => H g (hg.trans_le (min_le_left _ _)) L hL.1 hL.2 j 1
  have h₁ : (a.grad (-1)).1 = (a.grad 1).1 := by
    obtain ⟨x,hx⟩ := hV.2.1 1
    exact (hx.congr' (hGrad.mono fun _ h => h.1.symm)).limUnder_eq.trans hx.limUnder_eq.symm
  have h₂ : (a.grad (-1)).2 = -(a.grad 1).2 := by
    obtain ⟨x,hx⟩ := hV.2.2.1 1
    exact (hx.neg.congr' (hGrad.mono fun _ h => h.2.symm)).limUnder_eq.trans
      (congrArg Neg.neg hx.limUnder_eq).symm
  obtain ⟨hU, hMass, hFirst, hSecond, hQuartic, hPlus⟩ :=
    packet7C3Prepared_limitLocalValues_of_converge P c hc V hV
  refine ⟨hU, ?_, ?_, hQuartic⟩
  · funext w
    rw [hMass w, Hν g (hg.trans_le (min_le_right _ _)) j w, zero_div]
    rfl
  · funext w
    rcases Int.units_eq_one_or w with rfl | rfl
    · exact Prod.ext (hFirst 1) hPlus
    · refine Prod.ext ((hFirst (-1)).trans (by rw [h₁])) ?_
      rw [hSecond (-1), h₂]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_mul]
      have h := hSecond 1
      simp only [Units.val_one, Int.cast_one, mul_one, hPlus] at h
      rw [← neg_add, neg_div, ← h, neg_zero]

end TiltedIsing.Impl.Reference
