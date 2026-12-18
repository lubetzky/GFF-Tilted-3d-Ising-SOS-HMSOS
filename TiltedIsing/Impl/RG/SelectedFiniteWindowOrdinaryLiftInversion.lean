-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLiftInversion
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedSubsetInversion
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLiftInversion
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftSymmetry
import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLowOrders
import Mathlib.Tactic

/-! # Inversion of every positive-field ordinary UV lift -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.Packet7R1

private theorem ordered_inversion_of_pos {f r : ℕ} [Nonempty (Fin (r+0))]
    (w : Window) (hL : 1 ≤ w.L) (β : Fin f → Bool × Bool) (o : Slots f 0) :
    (ordered w r Fin.elim0 β o).map Neg.neg =
      ((-1 : ℝ) ^ (∑ i, if (β i).2 then 1 else 0)) • ordered w r Fin.elim0 β o := by
  classical
  let R : Pos f 0 → Pos f 0 := fun x i => (-(x i).2,(x i).1)
  let c (ω : Bool) : ℂ := if ω then -Complex.I else Complex.I
  let a (i : Fin f) := if (β i).2 then c (β i).1 else 1
  let d := ∏ i, a i
  let μ := ordered w r Fin.elim0 β o
  have hD : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    rcases h : β i with ⟨χ, black⟩
    cases χ <;> cases black <;> simp [h, a, c, Complex.I_ne_zero]
  have hRot : d⁻¹ • μ.map R = μ := by
    simpa only [Fintype.prod_empty, one_div] using
      finiteWindow_ordered_quarterTurn w hL Fin.elim0 β o (r := r)
  have hMap : μ.map R = d • μ := by
    calc
      μ.map R = d • (d⁻¹ • μ.map R) := by rw [smul_smul, mul_inv_cancel₀ hD, one_smul]
      _ = d • μ := congrArg (d • ·) hRot
  have hSq : d * d = ((-1 : ℝ) ^ (∑ i, if (β i).2 then 1 else 0) : ℝ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    dsimp only [d]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rcases h : β i with ⟨χ, black⟩
    cases χ <;> cases black <;> simp [h, a, c, Complex.I_mul_I]
  change μ.map Neg.neg = _
  rw [← map_quarterTurn_twice μ, hMap, VectorMeasure.map_smul, hMap, smul_smul, hSq,
    Complex.coe_smul]

private theorem ordered_zero_of_positiveDegree {f : ℕ} (hf : 0 < f)
    (w : Window) (η : Fin 0 → Bool) (β : Fin f → Bool × Bool) (o : Slots f 0) :
    ordered w 0 η β o = 0 := by
  unfold ordered
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  have h := referenceUV_bareSelectedCoefficient_count w.L (referenceUV_gaussianTorusPotential w.L)
    η i o
  omega

/-- The actual signed UV plane lift has the incoming occurrence phase
at every coupling order and every positive ordinary field degree.
The UV field legs here carry the empty derivative list. -/
theorem finiteWindowLift_ordinary_plane_inversion
    {f : ℕ} (hf : 0 < f) (w : Window) (hL : 1 ≤ w.L) (r : ℕ)
    (β : Fin f → Bool × Bool) (o : Slots f 0) :
    ((lift w r Fin.elim0 β o).plane).map Neg.neg =
      (∏ i, nativePositionInversionSign (β i) []) • (lift w r Fin.elim0 β o).plane := by
  classical
  cases r with
  | zero =>
      unfold lift
      simp only [referenceUV_symmetrizeCoefficient, ordered_zero_of_positiveDegree hf, map_zero,
        treeLift, VectorMeasure.withDensity_zero_vectorMeasure, VectorMeasure.map_zero,
        Finset.sum_const_zero, smul_zero]
  | succ r =>
      let : Nonempty (Fin (r+1+0)) := ⟨⟨0, Nat.succ_pos r⟩⟩
      let c : ℝ := (-1) ^ (∑ i, if (β i).2 then 1 else 0)
      let A : (ℝ × ℝ) →+ (ℝ × ℝ) :=
        { toFun := Neg.neg, map_zero' := neg_zero, map_add' := neg_add }
      have hA : (fun x : Pos f 0 => A ∘ x) = Neg.neg := by
        funext x i
        rfl
      have hOrd (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin 0)) (j : Slots f 0) :
          (ordered w (r+1) (Fin.elim0 ∘ t) (β ∘ p) j).map (fun x => A ∘ x) =
            c • ordered w (r+1) (Fin.elim0 ∘ t) (β ∘ p) j := by
        rw [Subsingleton.elim (Fin.elim0 ∘ t) (Fin.elim0 : Fin 0 → Bool)]
        have hc : (∑ i, if ((β ∘ p) i).2 then (1 : ℕ) else 0) =
            ∑ i, if (β i).2 then (1 : ℕ) else 0 :=
          Equiv.sum_comp p (fun i => if (β i).2 then 1 else 0)
        simpa only [c, hc, hA] using ordered_inversion_of_pos w hL (β ∘ p) j (r := r+1)
      have hTorus := finiteWindowLift_torus_map_of_ordered w (r+1) hL Fin.elim0 Fin.elim0 β β
        A measurable_neg c hOrd
      have hPlane := planeLift_map_of_torus_map w (r+1) hL Fin.elim0 Fin.elim0 β β A measurable_neg c
        (fun j μ h => @treeLift_map_neg f 0 w.L j μ h) hTorus o
      have hPhase : (∏ i, nativePositionInversionSign (β i) []) = (c : ℂ) := by
        simp only [nativePositionInversionSign, List.length_nil, zero_add, Finset.prod_pow_eq_pow_sum,
          c, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      simpa only [hPhase, Complex.coe_smul, hA] using hPlane

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
