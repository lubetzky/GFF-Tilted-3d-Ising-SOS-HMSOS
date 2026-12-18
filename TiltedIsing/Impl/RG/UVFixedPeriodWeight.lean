-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRevised
import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.Tactic

/-! # An absolute weight bound at a fixed period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

/-- At a fixed positive period the spatial weight costs at most a
geometric factor in the total number of occurrences. -/
theorem weightV2_le_fixedPeriod (D : AdaptedInfraredCutoffData) {L c : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c) {k : ℕ} (x : RelV2 k) :
    let B := packet8UVTorusSize D L
    weightV2 D c L x ≤ ENNReal.ofReal ((1 + B)^2 * Real.exp (c * (k : ℝ) * Real.sqrt B)) := by
  intro B
  let w (y : ℝ) := y - L * (⌊y / L + 1/2⌋ : ℤ)
  let d (i j : Fin k) :=
    let z := posV2 x i - posV2 x j
    packet8UVLengthUnit D * planeNorm (w z.1, w z.2)
  have hUnit : 0 ≤ packet8UVLengthUnit D := by
    unfold packet8UVLengthUnit
    exact div_nonneg D.shell.dStar.property.le (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hUnit hL.le
  have hw (y : ℝ) : |w y| ≤ L / 2 := by
    let t : ℝ := (⌊y / L + 1/2⌋ : ℤ)
    have h₁ : t ≤ y / L + 1/2 := Int.floor_le _
    have h₂ : y / L + 1/2 < t + 1 := Int.lt_floor_add_one _
    have h₁' : (t - 1/2) * L ≤ y := (le_div_iff₀ hL).mp (by linarith)
    have h₂' : y < (t + 1/2) * L := (div_lt_iff₀ hL).mp (by linarith)
    apply abs_le.mpr
    change -(L/2) ≤ y - L*t ∧ y - L*t ≤ L/2
    constructor <;> nlinarith only [h₁', h₂']
  have hd (i j : Fin k) : d i j ≤ B := by
    let z := posV2 x i - posV2 x j
    have hsq (y : ℝ) : (w y)^2 ≤ (L/2)^2 := by
      calc
        _ = |w y|^2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (hw y) 2
    have hnorm : planeNorm (w z.1, w z.2) ≤ L := by
      unfold planeNorm
      apply (Real.sqrt_le_iff).mpr
      exact ⟨hL.le, by nlinarith only [hsq z.1, hsq z.2, sq_nonneg L]⟩
    exact mul_le_mul_of_nonneg_left hnorm hUnit
  let diam := (Finset.univ.sup fun i => Finset.univ.sup fun j => ENNReal.ofReal (d i j)).toReal
  let costs := {v : ℝ | ∃ (p : Equiv.Perm (Fin k)) (parent : Fin k → Fin k),
    (∀ i : Fin k, i.val ≠ 0 → parent i < i) ∧
    v = ∑ i : Fin k, if i.val = 0 then 0 else Real.sqrt (d (p i) (p (parent i)))}
  have hdiam : diam ≤ B := by
    have h : (Finset.univ.sup fun i => Finset.univ.sup fun j => ENNReal.ofReal (d i j)) ≤
        ENNReal.ofReal B := by
      exact Finset.sup_le fun i _ => Finset.sup_le fun j _ => ENNReal.ofReal_le_ofReal (hd i j)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)
  have hcosts : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, par, hp, rfl⟩
    exact Finset.sum_nonneg fun i _ => by split <;> positivity
  let par (i : Fin k) : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  let T := ∑ i : Fin k, if i.val = 0 then 0 else Real.sqrt (d i (par i))
  have hT : T ∈ costs := ⟨Equiv.refl _, par, fun _ hi => Nat.pos_of_ne_zero hi, rfl⟩
  have htree : sInf costs ≤ (k : ℝ) * Real.sqrt B := by
    refine (csInf_le hcosts hT).trans ?_
    calc
      T ≤ ∑ _ : Fin k, Real.sqrt B := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact Real.sqrt_nonneg _
        · exact Real.sqrt_le_sqrt (hd i (par i))
      _ = _ := by simp
  change ENNReal.ofReal ((1 + diam)^2 * Real.exp (c * sInf costs)) ≤ _
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hdiam) 2)
    (Real.exp_le_exp.mpr (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htree hc))
    (Real.exp_nonneg _) (by positivity)

/-- Variation convergence implies weighted convergence on each fixed
period cell and at each fixed total degree. -/
theorem tendsto_tvV2_of_etvDist_fixedPeriod (D : AdaptedInfraredCutoffData) {L c : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c) {k : ℕ} {ι : Type*} {F : Filter ι}
    {μ : ι → MeasuresV2 k} {ν : MeasuresV2 k}
    (h : Tendsto (fun i => VectorMeasure.etvDist (μ i) ν) F (𝓝 0)) :
    Tendsto (fun i => tvV2 D c L univ (μ i - ν)) F (𝓝 0) := by
  let B := packet8UVTorusSize D L
  let C := ENNReal.ofReal ((1 + B)^2 * Real.exp (c * (k : ℝ) * Real.sqrt B))
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hT : Tendsto (fun i => C * VectorMeasure.etvDist (μ i) ν) F (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hC)
  have hLe (i : ι) : tvV2 D c L univ (μ i - ν) ≤ C * VectorMeasure.etvDist (μ i) ν := by
    unfold tvV2 VectorMeasure.etvDist
    rw [setLIntegral_univ, ← lintegral_const C]
    exact lintegral_mono (weightV2_le_fixedPeriod D hL hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le) hLe

end TiltedIsing.Impl.RG.Weak51
