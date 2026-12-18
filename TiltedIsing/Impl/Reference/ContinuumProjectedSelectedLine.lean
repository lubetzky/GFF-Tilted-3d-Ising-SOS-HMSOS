-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumPlacedSelectedDerivative
import TiltedIsing.Impl.Reference.ContinuumSelectedDisplacement
import TiltedIsing.Impl.Reference.ContinuumHistorySmooth
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic

/-! # Weighted selected-line differences with fixed retained positions -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- In a pinned signed history, a finite displacement of a contracted
occurrence on a selected line pays the differentiated line budget.
In the common placement chart the retained positions stay fixed.
The input Steiner weight is evaluated along the displacement segment
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_placedHistory_selectedDifference_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∀ {r q d n : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
        {O : Type*} [Fintype O] [Nonempty O]
        (root : Fin (r+1)) (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
        (b w : Fin q → Σ i, J i) (χ ψ : Fin q → ℤˣ)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (hb : A.blackVertex = fun k => (b k).1) (hw : A.whiteVertex = fun k => (w k).1)
        (H : JetKernelOneStepCompatibleHistories S.toList A.blackVertex A.whiteVertex)
        (v Δ : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i)
        (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
        (mark : Fin S.toList.length) (black : Bool) (δ : ℝ × ℝ) (M : ℝ≥0∞),
        let s := ((2 : ℝ) ^ j)⁻¹
        let i := jetKernelOneStepHistoryBlackEmbedding H.val mark
        let l := jetKernelOneStepHistoryWhiteEmbedding H.val mark
        let v' (a : ℝ) (k : Fin (r+1)) (h : J k) := v k h + a • Δ k h
        let x (a : ℝ) (y : Fin (r+1) → ℝ × ℝ) (k : Σ i, J i) := v' a k.1 k.2 + y k.1
        let C (a : ℝ) (y : Fin (r+1) → ℝ × ℝ) :=
          absorbedPlanarShellCovariance P c j z (fun k => (χ k, x a y (b k)))
            (fun k => (ψ k, x a y (w k)))
        let D a y := referenceUV_markedDensity A id id e (C a y) u S H.val
        let K := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
        let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
        (∀ k, Δ (b k).1 (b k).2 = if black && (k == i) then δ else 0) →
        (∀ k, Δ (w k).1 (w k).2 = if (!black) && (k == l) then δ else 0) →
        (∀ o, Δ (out o).1 (out o).2 = 0) →
        (∀ a ∈ Set.Icc (0 : ℝ) 1, (∏ k, ENNReal.ofReal
          (referenceUV_steinerTupleWeight κ (fun h => t • v' a k h))) ≤ M) →
        (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x 0 y (out o))) *
          ‖D 1 y - D 0 y‖ₑ ∂referencePlanar_pinnedPi root) ≤
          M * ((ENNReal.ofReal B * ENNReal.ofReal (B / s) ^ (r - 1)) *
            ENNReal.ofReal (‖δ‖ * Γ ^ (q - S.toList.length) * K)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := absorbedPlanarShell_placedHistory_selectedDerivative_le P hc
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro j z hz κ t hκ hk ht hts r q d n J _ O _ _ root S hS b w χ ψ A hb hw H v Δ out e u
    mark black δ M s i l v' x C D K Γ hblack hwhite hout hM
  let Y := Fin (r+1) → ℝ × ℝ
  let m := referencePlanar_pinnedPi root
  let I := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let Q (y : Y) := ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => t • x 0 y (out o)))
  let F (p : ℝ × Y) := D p.1 p.2
  let G (a : ℝ) (y : Y) := deriv (fun p => D p y) a
  let factor := (ENNReal.ofReal B * ENNReal.ofReal (B / s) ^ (r - 1)) *
    ENNReal.ofReal (‖δ‖ * Γ ^ (q - S.toList.length) * K)
  have hx (k : Σ k, J k) : ContDiff ℝ 1 (fun p : ℝ × Y => x p.1 p.2 k) := by
    exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      ((contDiff_pi.mp contDiff_id k.1).comp contDiff_snd)
  have hz₁ : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  let Ux (k : Fin q) (p : ℝ × Y) := x p.1 p.2 (b k)
  let Vx (k : Fin q) (p : ℝ × Y) := x p.1 p.2 (w k)
  let Cx (p : ℝ × Y) := absorbedPlanarShellCovariance P c j z
    (fun k => (χ k, Ux k p)) (fun k => (ψ k, Vx k p))
  have hCx (i l : Fin q) : ContDiff ℝ 1 (fun p : ℝ × Y => Cx p i l) := by
    change ContDiff ℝ 1 (fun p : ℝ × Y => absorbedPlanarShellCovariance P c j z
      (fun k => (χ k, Ux k p)) (fun k => (ψ k, Vx k p)) i l)
    exact contDiff_one_absorbedPlanarShellCovariance P hc j hz₁ χ ψ Ux Vx
      (fun k => hx (b k)) (fun k => hx (w k)) i l
  have hF : ContDiff ℝ 1 F := contDiff_referenceUV_markedDensity A e u Cx hCx S hS H.val
  have hG : Continuous (Function.uncurry G) := by
    have hEq (p : ℝ × Y) : G p.1 p.2 = fderiv ℝ F p (1, 0) := by
      have hL : HasDerivAt (fun a : ℝ => (a, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      exact ((hF.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 hL).deriv
    rw [show Function.uncurry G = _ from funext hEq]
    exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hQ : Measurable Q :=
    ((referenceUV_steinerTupleWeight_continuous κ).comp (by unfold x v'; fun_prop)).measurable.ennreal_ofReal
  have hout' (a : ℝ) (y : Y) (o : O) : x a y (out o) = x 0 y (out o) := by
    simp [x, v', hout o]
  have hderiv (a : ℝ) (y : Y) :
      G a y =
        let C₀ := C a y
        let U (k : Fin q) := (χ k, x a y (b k))
        let V (k : Fin q) := (ψ k, x a y (w k))
        let L := shellInverseFourierInterpolation (P.shellMultiplier c j z (χ i))
        let dC := if χ i = ψ l then
          -fderiv ℝ L ((U i).2 - (V l).2) (if black then δ else -δ) else 0
        let C₁ := C₀.updateRow i (fun k => if k = l then C₀ i l + dC else C₀ i k)
        referenceUV_markedDensity A id id e C₁ u S H.val - D a y := by
    let U (k : Fin q) := (χ k, x a y (b k))
    let V (k : Fin q) := (ψ k, x a y (w k))
    let C' (h : ℝ) :=
      if black then absorbedPlanarShellCovariance P c j z
        (Function.update U i ((U i).1, (U i).2 + h • δ)) V
      else absorbedPlanarShellCovariance P c j z U
        (Function.update V l ((V l).1, (V l).2 + h • δ))
    have hc' (h : ℝ) : C ((h - a) + a) y = C' (h - a) := by
      have hx' (p : Σ k, J k) : x ((h - a) + a) y p =
          x a y p + (h - a) • Δ p.1 p.2 := by
        simp only [x, v', add_smul]
        abel
      have hU (k : Fin q) : x ((h-a)+a) y (b k) =
          x a y (b k) + (h-a) • (if black && (k == i) then δ else 0) := by
        rw [hx', hblack]
      have hV (k : Fin q) : x ((h-a)+a) y (w k) =
          x a y (w k) + (h-a) • (if (!black) && (k == l) then δ else 0) := by
        rw [hx', hwhite]
      cases hbool : black
      · have h1 : (fun k => (χ k, x ((h-a)+a) y (b k))) = U := by
          funext k
          rw [hU k]
          simp [U, hbool]
        have h2 : (fun k => (ψ k, x ((h-a)+a) y (w k))) =
            Function.update V l ((V l).1, (V l).2 + (h-a) • δ) := by
          funext k
          rw [hV k]
          by_cases hk : k = l <;> simp [V, hk, hbool, Function.update]
        simp only [C, C', hbool, Bool.false_eq_true, ite_false]
        rw [h1, h2]
      · have h1 : (fun k => (χ k, x ((h-a)+a) y (b k))) =
            Function.update U i ((U i).1, (U i).2 + (h-a) • δ) := by
          funext k
          rw [hU k]
          by_cases hk : k = i <;> simp [U, hk, hbool, Function.update]
        have h2 : (fun k => (ψ k, x ((h-a)+a) y (w k))) = V := by
          funext k
          rw [hV k]
          simp [V, hbool]
        simp only [C, C', hbool, ite_true]
        rw [h1, h2]
    have hd := absorbedPlanarShell_markedDensity_hasDerivAt_moveSelected P hc
      (hz.trans_lt (by norm_num)) j A e u S hS H.val U V mark black δ
    dsimp only at hd
    have hd' := HasDerivAt.comp_sub_const a a (by simpa only [sub_self] using hd :
      HasDerivAt (fun h => referenceUV_markedDensity A id id e (C' h) u S H.val) _ (a-a))
    have hpath : (fun h => referenceUV_markedDensity A id id e (C' (h-a)) u S H.val) =
        fun h => D h y := by
      funext h
      rw [← hc' h, sub_add_cancel]
    rw [hpath] at hd'
    simpa only [G, C, D, U, V, i, l] using hd'.deriv
  have hBound (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      (∫⁻ y, Q y * ‖G a y‖ₑ ∂m) ≤ M * factor := by
    have hm := hmass j z hz κ t hκ hk ht hts root S hS b w χ ψ A hb hw H (v' a) out e u
      mark (if black then δ else -δ)
    dsimp only at hm
    have hδ : ‖if black then δ else -δ‖ = ‖δ‖ := by cases black <;> simp
    have hout'' (y : Y) (o : O) : v' a (out o).1 (out o).2 + y (out o).1 =
        x 0 y (out o) := hout' a y o
    simp_rw [hout'', hδ] at hm
    have hUpdate (Q : Matrix (Fin q) (Fin q) ℂ) (i l : Fin q) (d : ℂ) :
        Q.updateRow i (fun k => if k = l then Q i k + d else Q i k) =
          Q.updateRow i (fun k => if k = l then Q i l + d else Q i k) := by
      congr 1
      funext k
      by_cases hk : k = l <;> simp [hk]
    simp_rw [hUpdate] at hm
    have hL : (∫⁻ y, Q y * ‖G a y‖ₑ ∂m) ≤
        (∏ k, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun h => t • v' a k h))) *
          factor := by
      simpa only [Q, m, factor, hderiv, C, D, i, l] using hm
    exact hL.trans (mul_le_mul' (hM a ha) le_rfl)
  have hPoint (y : Y) : ‖D 1 y - D 0 y‖ₑ ≤ ∫⁻ a, ‖G a y‖ₑ ∂I := by
    have h := hF.comp (contDiff_id.prodMk (contDiff_const (c := y)))
    exact enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc h.contDiffOn zero_le_one
  have (k : Fin (r+1)) : SigmaFinite (if k = root then Measure.dirac (0 : ℝ × ℝ) else volume) := by
    split_ifs <;> infer_instance
  have : SigmaFinite m := by unfold m referencePlanar_pinnedPi; infer_instance
  have hI : I Set.univ = 1 := by simp [I, Real.volume_Icc]
  calc
    _ ≤ ∫⁻ y, Q y * (∫⁻ a, ‖G a y‖ₑ ∂I) ∂m :=
      lintegral_mono fun y => mul_le_mul' le_rfl (hPoint y)
    _ = ∫⁻ a, (∫⁻ y, Q y * ‖G a y‖ₑ ∂m) ∂I := by
      have heq (y : Y) :
          Q y * (∫⁻ a, ‖G a y‖ₑ ∂I) = ∫⁻ a, Q y * ‖G a y‖ₑ ∂I := by
        exact (lintegral_const_mul _ ((hG.comp
          (continuous_id.prodMk (continuous_const (y := y)))).measurable.enorm)).symm
      simp_rw [heq]
      exact (lintegral_lintegral_swap
        ((hQ.comp measurable_snd).mul hG.measurable.enorm).aemeasurable).symm
    _ ≤ ∫⁻ _a, M * factor ∂I :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hBound))
    _ = M * factor := by rw [lintegral_const, hI, mul_one]

end TiltedIsing.Impl.Reference.Packet7R1
