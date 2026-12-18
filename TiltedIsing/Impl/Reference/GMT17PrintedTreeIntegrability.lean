-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

/-! # Finite GN words have well-defined probe integrals -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory Set
open scoped BigOperators

private theorem measurable_wrapMomentum : Measurable wrapMomentum := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h (x : ℝ) : toIocMod hp (-Real.pi) x =
      x - ((-⌊(-Real.pi + 2 * Real.pi - x) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [toIocMod, toIocDiv_eq_neg_floor, zsmul_eq_mul]
  have hm : Measurable (toIocMod hp (-Real.pi)) := by
    rw [funext h]
    fun_prop
  exact (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)

private theorem measurable_torusConservingMomenta {n : ℕ} (c : Fin (n + 1) → Fin 4) :
    Measurable (torusConservingMomenta c) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun k => measurable_pi_apply k) i
  change Measurable (fun p : FreeMomenta n => wrapMomentum ((∑ i, fermiPoint (c i)) - ∑ i, p i))
  exact measurable_wrapMomentum.comp (by fun_prop)

private def momentumBox : Set Momentum :=
  (Icc (-Real.pi) Real.pi).prod (Icc (-Real.pi) Real.pi)

private theorem isCompact_momentumBox : IsCompact momentumBox := isCompact_Icc.prod isCompact_Icc

private theorem wrapMomentum_mem_box (k : Momentum) : wrapMomentum k ∈ momentumBox := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h (x : ℝ) : toIocMod hp (-Real.pi) x ∈ Icc (-Real.pi) Real.pi := by
    have hx := toIocMod_mem_Ioc hp (-Real.pi) x
    rw [hb] at hx
    exact ⟨hx.1.le, hx.2⟩
  exact ⟨h k.1, h k.2⟩

/-- A continuous finite-word Fourier coefficient gives an integrable
test integrand in (6.17), p. 49. The free packets confine the free
momenta to the central box, and periodic completion keeps the
dependent momentum in the same box. -/
theorem integrable_torusTest_of_continuous {j n : ℕ} (q : Probe j (n + 1))
    {F : (Fin (n + 1) → Momentum) → ℂ} (hF : Continuous F) :
    Integrable (fun p : FreeMomenta n =>
      let k := torusConservingMomenta q.color p
      F k * ∏ i, (q.packet i).density (k i)) := by
  let K (m : ℕ) : Set (Fin m → Momentum) := univ.pi fun _ => momentumBox
  have hK (m : ℕ) : IsCompact (K m) := isCompact_univ_pi (fun _ => isCompact_momentumBox)
  let H (k : Fin (n + 1) → Momentum) := F k * ∏ i, (q.packet i).density (k i)
  have hH : Continuous H := hF.mul
    (continuous_finsetProd _ fun i _ => (q.packet i).smooth.continuous.comp (continuous_apply i))
  obtain ⟨C, hC⟩ := (hK (n + 1)).bddAbove_image hH.norm.continuousOn
  have hmeas := hH.measurable.comp (measurable_torusConservingMomenta q.color)
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K n)
  · apply IntegrableOn.of_bound (C := C) (hK n).measure_lt_top hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (hK n).isClosed.measurableSet] with p hp
    apply hC
    apply mem_image_of_mem
    intro i _
    exact Fin.cases (wrapMomentum_mem_box _) (fun l => hp l (mem_univ l)) i
  · intro p hp
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ momentumBox := by
      by_contra! hn
      exact hp (fun i _ => hn i)
    have hzero : (q.packet i.succ).density (p i) = 0 := by
      by_contra h
      have hmode := (q.packet i.succ).supported h
      have hb := allowedModes_abs_lt _ hmode
      have hπ := Real.pi_pos
      exact hi ⟨⟨by linarith [(abs_lt.mp hb.1).1], by linarith [(abs_lt.mp hb.1).2]⟩,
        ⟨by linarith [(abs_lt.mp hb.2).1], by linarith [(abs_lt.mp hb.2).2]⟩⟩
    change H (torusConservingMomenta q.color p) = 0
    have hp' : (torusConservingMomenta q.color p) i.succ = p i := rfl
    simp only [H]
    rw [Finset.prod_eq_zero (Finset.mem_univ i.succ) (hp' ▸ hzero), mul_zero]

/-- The Fourier coefficient of any finite field occurrence is
continuous in its relative momentum. -/
theorem continuous_fieldSymbol (c : Fin 4) (A : PlaneField) :
    Continuous fun k => fieldSymbol c k A := by
  classical
  unfold fieldSymbol Finsupp.linearCombination
  change Continuous fun k => A.sum (fun a v => v • if a.2 = c then positionCharacter (-k) a.1 else 0)
  unfold Finsupp.sum
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases h : a.2 = c
  · simp only [ite_eq_left h, smul_eq_mul]
    exact continuous_const.mul (continuous_inverseCharacter a.1)
  · simpa only [ite_eq_right h, smul_zero] using
      (continuous_const : Continuous (fun _ : Momentum => (0 : ℂ)))

/-- The finite exterior word of (6.65), p. 61, applied to Fourier
modes is continuous in the external momenta. -/
theorem continuous_wordSymbol {n : ℕ} (F : Fin n → PlaneField) (c : Fin n → Fin 4) :
    Continuous (wordSymbol F c) := by
  classical
  unfold wordSymbol
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ =>
      (continuous_fieldSymbol (c i) (F (σ i))).comp (continuous_apply i))

/-- Continuity of the signed group at a single endpoint placement
in (6.64), p. 61. -/
theorem TreeWords.continuous_symbol (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) : Continuous (P.symbol d c) := by
  classical
  induction P with
  | nil => exact continuous_const
  | cons M P ih =>
    unfold TreeWords.symbol at *
    simp only [List.map_cons, List.sum_cons]
    split
    · exact (continuous_const.mul (continuous_wordSymbol _ _)).add ih
    · exact continuous_const.add ih

end TiltedIsing.Impl.Reference.GMT17Printed
