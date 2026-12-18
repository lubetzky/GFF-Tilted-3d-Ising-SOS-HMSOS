-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredGramBudget
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryResidualSum
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryRootMoment
import Mathlib.Tactic

/-! # The selected-line displacement uses the marked moment reserve -/

public section

namespace TiltedIsing.Impl.RG

/-- The product norm used in the selected axis-row estimate is bounded
by the complex Euclidean norm of the same signed displacement
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_rgIntegerDisplacement_sub_le_jetShellSite
    (x y : ℤ × ℤ) : ‖rgIntegerDisplacement (x - y)‖ ≤ ‖jetShellSite x - jetShellSite y‖ := by
  rw [Prod.norm_def, max_le_iff]
  exact ⟨by
    simpa [rgIntegerDisplacement, jetShellSite, Real.norm_eq_abs, Complex.sub_re, Int.cast_sub]
      using Complex.abs_re_le_norm (jetShellSite x - jetShellSite y), by
    simpa [rgIntegerDisplacement, jetShellSite, Real.norm_eq_abs, Complex.sub_im, Int.cast_sub]
      using Complex.abs_im_le_norm (jetShellSite x - jetShellSite y)⟩

/-- Either orientation of the selected row uses just the corresponding
first moment of the marked child. The enlarged moment mass is the same
as for the residual and retained-phase terms (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedRoot_charge_tsum_le
    {Y : Type*} {n : ℕ} (y : Y → Fin n → ℤ × ℤ) (i : Fin n)
    (x : ℤ × ℤ) (black : Bool) (κ : ℝ) {s a M : ℝ} (hs : 0 < s) (ha : 0 < a)
    (K : Y → ℝ) (hK : ∀ t, 0 ≤ K t)
    (hMass : Summable (fun t => K t *
      jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2)) s (Fin.cons x (y t))))
    (hSum : (∑' t, K t * jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2))
      s (Fin.cons x (y t))) ≤ M) :
    let F t := (K t * jetPositionWeight κ s (Fin.cons x (y t))) *
      (s * ‖rgIntegerDisplacement (if black then x - y t i else y t i - x)‖)
    Summable F ∧ (∑' t, F t) ≤ (2 / a ^ 2) * M := by
  intro F
  let G t := (K t * jetPositionWeight κ s (Fin.cons x (y t))) *
    (s * ‖jetShellSite (y t i) - jetShellSite x‖)
  have hG : Summable G ∧ (∑' t, G t) ≤ (2 / a ^ 2) * M := by
    simpa only [G, one_mul] using
      jetPositionWeight_markedRootMoment_tsum_le y i x κ hs ha hs.le
        zero_le_one (by rw [one_mul]) K hK hMass hSum
  have hF (t : Y) : 0 ≤ F t :=
    mul_nonneg (mul_nonneg (hK t) (Real.exp_nonneg _)) (mul_nonneg hs.le (norm_nonneg _))
  have hle (t : Y) : F t ≤ G t := by
    have hd : ‖rgIntegerDisplacement (if black then x - y t i else y t i - x)‖ ≤
        ‖jetShellSite (y t i) - jetShellSite x‖ := by
      cases black
      · exact norm_rgIntegerDisplacement_sub_le_jetShellSite (y t i) x
      · rw [norm_sub_rev (jetShellSite (y t i))]
        exact norm_rgIntegerDisplacement_sub_le_jetShellSite x (y t i)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hs.le)
      (mul_nonneg (hK t) (Real.exp_nonneg _))
  have hS := Summable.of_nonneg_of_le hF hle hG.1
  exact ⟨hS, (hS.tsum_le_tsum hle hG.1).trans hG.2⟩

end TiltedIsing.Impl.RG
