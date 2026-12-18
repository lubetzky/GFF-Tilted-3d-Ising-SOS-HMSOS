-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.KSWTheorem1

/-! # The KSW grid is the fiber of the period characters -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

private theorem phase_eq_circleExp (x : ℝ) :
    phase x = (Circle.exp (2 * Real.pi * x) : ℂ) := by
  rw [phase, Circle.coe_exp]
  push_cast
  ring_nf

private theorem phase_arg (z : ℂ) (hz : ‖z‖ = 1) : phase (phaseCoord z) = z := by
  let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  rw [phase_eq_circleExp, phaseCoord, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  exact congrArg (fun u : Circle => (u : ℂ)) (Circle.exp_arg u)

private theorem phase_eq_phase {x y : ℝ} :
    phase x = phase y ↔ ∃ k : ℤ, x = y + k := by
  rw [phase_eq_circleExp, phase_eq_circleExp, Circle.coe_inj, Circle.exp_eq_exp]
  refine exists_congr fun k => ?_
  rw [mul_comm (k : ℝ), ← mul_add, mul_right_inj' (by positivity : 2 * Real.pi ≠ 0)]

private theorem periods_chart (E : PeriodMatrix) (x : I2 → ℝ) :
    periods E (torusChart x) = torusChart (realPeriod E *ᵥ x) := by
  have h (a b : ℤ) (u v : ℝ) :
      phase u ^ a * phase v ^ b = phase (a * u + b * v) := by
    simp only [phase_eq_circleExp, ← Circle.coe_zpow, ← Circle.coe_mul, ← Circle.exp_intCast_mul,
      ← Circle.exp_add]
    congr 2
    ring
  ext
  · simpa [periods, torusChart, realPeriod, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h (E 0 0) (E 0 1) (x 0) (x 1)
  · simpa [periods, torusChart, realPeriod, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h (E 1 0) (E 1 1) (x 0) (x 1)

private theorem chart_unit (x : I2 → ℝ) : unitTorus (torusChart x) := by
  unfold unitTorus torusChart
  simp only [phase_eq_circleExp, Circle.norm_coe, and_self]

private theorem realPeriod_det (E : PeriodMatrix) :
    (realPeriod E).det = (E.det : ℝ) := by
  simp [realPeriod, Matrix.det_fin_two]

private theorem mulVec_phaseShift (E : PeriodMatrix) (hE : E.det ≠ 0) (χ : TorusPoint) :
    realPeriod E *ᵥ ((realPeriod E)⁻¹ *ᵥ ![phaseCoord χ.1, phaseCoord χ.2]) =
      ![phaseCoord χ.1, phaseCoord χ.2] := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (by rw [realPeriod_det]; exact_mod_cast hE)), Matrix.one_mulVec]

private theorem chart_shift_int (x : I2 → ℝ) (k : I2 → ℤ) :
    torusChart (x + fun i => (k i : ℝ)) = torusChart x := by
  exact Prod.ext (phase_eq_phase.mpr ⟨k 0, rfl⟩) (phase_eq_phase.mpr ⟨k 1, rfl⟩)

/-- KSW equation (6). The determinant-residue enumeration in the
source gives exactly the unit-torus points with the specified characters. -/
theorem mem_characterGrid_iff {E : PeriodMatrix} (hE : 0 < E.det) {χ p : TorusPoint}
    (hχ : unitTorus χ) :
    p ∈ characterGrid E χ ↔ unitTorus p ∧ periods E p = χ := by
  let d := E.det.natAbs
  let M := realPeriod E
  let y : I2 → ℝ := ![phaseCoord χ.1, phaseCoord χ.2]
  let s := M⁻¹ *ᵥ y
  have hd' : (d : ℤ) = E.det := Int.natAbs_of_nonneg hE.le
  have hd : 0 < d := Int.natAbs_pos.mpr hE.ne'
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdre : (d : ℝ) = M.det := by rw [realPeriod_det]; exact_mod_cast hd'
  have hs : M *ᵥ s = y := mulVec_phaseShift E hE.ne' χ
  have hχ' : torusChart y = χ := Prod.ext (phase_arg _ hχ.1) (phase_arg _ hχ.2)
  constructor
  · intro hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have hdiv := (Finset.mem_filter.mp ht).2
    let r : I2 → ℤ := ![(t.1 : ℤ), (t.2 : ℤ)]
    let x : I2 → ℝ := s + fun i => (r i : ℝ) / d
    change unitTorus (torusChart x) ∧ periods E (torusChart x) = χ
    refine ⟨chart_unit x, ?_⟩
    rw [periods_chart, ← hχ']
    obtain ⟨k₀, hk₀⟩ := hdiv.1
    obtain ⟨k₁, hk₁⟩ := hdiv.2
    let k : I2 → ℤ := ![k₀, k₁]
    have hk : E *ᵥ r = (d : ℤ) • k := by
      ext i
      fin_cases i <;> simpa [r, k, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he (i : I2) : (M *ᵥ (fun j => (r j : ℝ) / d)) i = (k i : ℝ) := by
      have hh := congrArg (fun v : I2 → ℤ => (v i : ℝ)) hk
      push_cast at hh
      simp only [M, realPeriod, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, zsmul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast] at hh
      field_simp [hdr.ne']
      linarith only [hh]
    have hM : M *ᵥ x = y + fun i => (k i : ℝ) := by
      rw [show x = s + (fun j => (r j : ℝ) / d) from rfl, Matrix.mulVec_add, hs, funext he]
    rw [hM, chart_shift_int]
  · rintro ⟨hp, hper⟩
    let x : I2 → ℝ := ![phaseCoord p.1, phaseCoord p.2]
    have hx : torusChart x = p := Prod.ext (phase_arg _ hp.1) (phase_arg _ hp.2)
    rw [← hx, periods_chart, ← hχ'] at hper
    obtain ⟨k₀, hk₀⟩ := phase_eq_phase.mp (congrArg Prod.fst hper)
    obtain ⟨k₁, hk₁⟩ := phase_eq_phase.mp (congrArg Prod.snd hper)
    let k : I2 → ℤ := ![k₀, k₁]
    have hk : M *ᵥ (x - s) = fun i => (k i : ℝ) := by
      rw [Matrix.mulVec_sub, hs]
      ext i
      fin_cases i
      · exact sub_eq_of_eq_add' hk₀
      · exact sub_eq_of_eq_add' hk₁
    let a := E.adjugate *ᵥ k
    have ha : (d : ℝ) • (x - s) = fun i => (a i : ℝ) := by
      have he := congrArg (fun v => M.adjugate *ᵥ v) hk
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← hdre] at he
      refine he.trans (funext ?_)
      intro i
      simp [M, a, realPeriod, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> push_cast <;> ring
    have hposZ : (0 : ℤ) < d := by exact_mod_cast hd
    let r (i : I2) : Fin d :=
      ⟨(a i % (d : ℤ)).toNat, by
        exact (Int.toNat_lt (Int.emod_nonneg _ hposZ.ne')).mpr
          (Int.emod_lt_of_pos _ hposZ)⟩
    have hr (i : I2) : ((r i : ℕ) : ℤ) = a i % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hposZ.ne')
    have hrem (i : I2) : a i % (d : ℤ) = a i - (d : ℤ) * (a i / (d : ℤ)) :=
      eq_sub_of_add_eq (Int.emod_add_mul_ediv _ _)
    have hdvd (i : I2) : (d : ℤ) ∣ E i 0 * (r 0 : ℤ) + E i 1 * (r 1 : ℤ) := by
      have hea : E *ᵥ a = (d : ℤ) • k := by
        rw [show a = E.adjugate *ᵥ k from rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec, hd']
      have he := congrFun hea i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, zsmul_eq_mul] at he
      refine ⟨k i - E i 0 * (a 0 / (d : ℤ)) - E i 1 * (a 1 / (d : ℤ)), ?_⟩
      rw [hr, hr, hrem, hrem]
      linear_combination he
    refine Finset.mem_image.mpr ⟨(r 0, r 1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd 0, hdvd 1⟩, ?_⟩
    let t : I2 → ℝ := s + fun i => ((r i : ℕ) : ℝ) / (d : ℝ)
    let j : I2 → ℤ := fun i => a i / (d : ℤ)
    have hj : x = t + fun i => (j i : ℝ) := by
      ext i
      have hai := congrFun ha i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hai
      have hri : ((r i : ℕ) : ℝ) = ((a i : ℤ) : ℝ) - (d : ℝ) * (j i : ℝ) := by
        exact_mod_cast ((hr i).trans (hrem i))
      simp only [t, Pi.add_apply, hri]
      field_simp [hdr.ne']
      linarith only [hai]
    change torusChart t = p
    rw [← hx, hj, chart_shift_int]

end

end TiltedIsing.KSWDraft

end
