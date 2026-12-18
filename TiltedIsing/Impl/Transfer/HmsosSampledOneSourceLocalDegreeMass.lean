-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfReadout
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCanonicalColorMass
import Mathlib.Tactic

/-! # Input masses for the local one-source branching columns -/

public section

namespace TiltedIsing.Impl.RG

private theorem one_le_markedDisplacement {z : ℤ × ℤ} (hz : z ≠ 0) :
    1 ≤ ‖rgIntegerDisplacement z‖ := by
  rw [rgIntegerDisplacement, Prod.norm_def]
  by_cases h : z.1 = 0
  · have h' : z.2 ≠ 0 := fun hh => hz (Prod.ext h hh)
    have hp : (0 : ℤ) < |z.2| := abs_pos.mpr h'
    apply le_max_of_le_right
    rw [Real.norm_eq_abs]
    change 1 ≤ |(z.2 : ℝ)|
    exact_mod_cast (show (1 : ℤ) ≤ |z.2| by omega)
  · have hp : (0 : ℤ) < |z.1| := abs_pos.mpr h
    apply le_max_of_le_left
    rw [Real.norm_eq_abs]
    change 1 ≤ |(z.1 : ℝ)|
    exact_mod_cast (show (1 : ℤ) ≤ |z.1| by omega)

private theorem markedCoordinate_moment_le
    {κ ρ s : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (i : SourceRGRawSourceIndex) :
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ s i
    let l := if i.1 + jetWordOrder i.2.1 = 0 then s else 1
    l * (((ρ ^ (2 * i.1 + 2) / ((2 * i.1 + 2).factorial : ℝ)) *
      s ^ (i.1 + jetWordOrder i.2.1)) * jetPositionWeight κ s (Fin.cons 0 i.2.2)) *
        ‖(w : ℂ)⁻¹‖ ≤ 1 := by
  intro w l
  let A := ((ρ ^ (2 * i.1 + 2) / ((2 * i.1 + 2).factorial : ℝ)) *
      s ^ (i.1 + jetWordOrder i.2.1)) * jetPositionWeight κ s (Fin.cons 0 i.2.2)
  have hA : 0 < A := by dsimp [A, jetPositionWeight]; positivity
  let m := ∑ j, ‖rgIntegerDisplacement (i.2.2 j)‖
  have hw : w = A * (if i.1 + jetWordOrder i.2.1 = 0 then s * m else 1) := by
    simp only [w, A, m, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
      sourceRGRawSourceWeight, jetPositionWeight, zero_mul, Real.exp_zero, mul_one]
    ring
  change l * A * ‖(w : ℂ)⁻¹‖ ≤ 1
  by_cases hzero : w = 0
  · simp [hzero]
  · have hw' : l * A ≤ w := by
      rw [hw, mul_comm l A]
      dsimp only [l]
      apply mul_le_mul_of_nonneg_left _ hA.le
      split_ifs with hjet
      · have hx : i.2.2 ≠ 0 := by
          intro hx
          have hm : m = 0 := by simp [m, hx, rgIntegerDisplacement]
          exact hzero (by rw [hw, ite_eq_left hjet, hm, mul_zero, mul_zero])
        obtain ⟨j, hj⟩ : ∃ j, i.2.2 j ≠ 0 := by
          by_contra! h
          exact hx (funext h)
        have hm : 1 ≤ m := (one_le_markedDisplacement hj).trans
          (Finset.single_le_sum (f := fun j => ‖rgIntegerDisplacement (i.2.2 j)‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hm hs.le
      · exact le_rfl
    have hl : 0 < l := by dsimp only [l]; split <;> positivity
    have hpos : 0 < w := (mul_pos hl hA).trans_le hw'
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, ← div_eq_mul_inv]
    exact (div_le_one hpos).mpr hw'

/-- The full anchored input mass of a unit remainder coordinate is
supported on its own complete degree. After inserting the local
readout's factor of the shell scale, the mass of a non-marginal
coordinate is at most one. The zero-jet quadratic requires one more
scale factor, and the zero-weight contact is absent
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawWeightedCoordinateKernel_localDegreeMass
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (i : SourceRGRawSourceIndex) (f : ℕ) :
    let F := sourceRGChildMassTerm True (0 : Fin (f + 2)) κ s 0
      (sourceRGRawWeightedCoordinateKernel κ ρ s i)
    let l := if i.1 + jetWordOrder i.2.1 = 0 then s else 1
    Summable F ∧
      l * s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) * (∑' y, F y) ≤
        if f = 2 * i.1 then 1 else 0 := by
  intro F l
  classical
  by_cases hf : f = 2 * i.1
  · subst f
    let y₀ (j : Fin (2 * i.1 + 2)) := (i.2.1 j, i.2.2 j)
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ s i
    let M := jetPositionWeight κ s (Fin.cons 0 i.2.2) *
      ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder i.2.1 * (w : ℂ)⁻¹‖)
    have he (y) : F y = if y = y₀ then M else 0 := by
      have hp : ((fun j => (y j).1) = i.2.1 ∧ (fun j => (y j).2) = i.2.2) ↔ y = y₀ := by
        constructor
        · rintro ⟨hα, hx⟩
          exact funext fun j => Prod.ext (congrFun hα j) (congrFun hx j)
        · rintro rfl
          exact ⟨rfl, rfl⟩
      unfold F sourceRGChildMassTerm sourceRGRawWeightedCoordinateKernel sourceRGRawSector
      simp only [ite_true, hp]
      by_cases hy : y = y₀
      · subst y
        simp [y₀, M, w]
      · simp [hy]
    have hsum : HasSum F M := by
      simpa only [he y₀, ite_true] using
        (hasSum_single (f := F) y₀ (fun y hy => by rw [he, ite_eq_right hy]))
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq, ite_eq_left rfl]
    have hroot : Real.sqrt s ^ (2 * i.1 + 2) = s ^ (i.1 + 1) := by
      rw [show 2 * i.1 + 2 = 2 * (i.1 + 1) by omega, pow_mul, Real.sq_sqrt hs.le]
    have h := markedCoordinate_moment_le (κ := κ) hs hρ i
    calc
      _ = l * ((ρ ^ (2 * i.1 + 2) / ((2 * i.1 + 2).factorial : ℝ)) *
          s ^ (i.1 + jetWordOrder i.2.1) * jetPositionWeight κ s (Fin.cons 0 i.2.2)) *
            ‖(w : ℂ)⁻¹‖ := by
        dsimp only [M]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
          mul_pow, hroot, pow_succ s i.1, pow_add s i.1]
        field_simp [hs.ne'] <;> ring
      _ ≤ 1 := h
  · have hz (y : Fin (f + 2) → JetLeg × (ℤ × ℤ)) : F y = 0 := by
      have hne : f + 2 ≠ 2 * i.1 + 2 := by omega
      have hzero (α : Fin (f + 2) → JetLeg) (x : Fin (f + 2) → ℤ × ℤ) :
          sourceRGRawWeightedCoordinateKernel κ ρ s i (f + 2) α x = 0 := by
        unfold sourceRGRawWeightedCoordinateKernel sourceRGRawSector
        exact dite_eq_right hne
      simp only [F, sourceRGChildMassTerm, ite_true, hzero, mul_zero, norm_zero]
    have hzero : F = 0 := funext hz
    rw [hzero]
    exact ⟨summable_zero, by simp [hf]⟩

end TiltedIsing.Impl.RG
