-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAnchors
public import TiltedIsing.Impl.RG.JetKernelLocalBound

import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Fixed-scale bounds for the initial sine embedding -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem sineSlope_zero_of_degree_ne (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (n : ℕ) (h : n ≠ 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (sineSlope p w a).value n l x = 0 := by
  change jetAntisymmetrize _ n l x = _
  rcases n with _ | _ | _ | n <;> simp_all [jetAntisymmetrize, jetRestoreRelative]

private theorem sineSlope_sectorNorm_lt_top (p : Fin 2 → ℝ × ℝ) (w a : Fin 2) (κ s : ℝ)
    (l : Fin 2 → JetLeg) : (sineSlope p w a).sectorNorm κ s 1 l < ⊤ := by
  classical
  let plus : RGAnchoredPositionTuple 1 := ⟨![0, sineAxis a], rfl⟩
  let minus : RGAnchoredPositionTuple 1 := ⟨![0, -sineAxis a], rfl⟩
  have hk (x : RGAnchoredPositionTuple 1) (u : Pt) (hu : x.val 1 = u) :
      x = ⟨![0, u], rfl⟩ := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact x.property
    · exact hu
  rw [(sineSlope p w a).sectorNorm_eq_at κ s 1 l 0]
  simp only [add_zero]
  rw [tsum_eq_sum (s := {plus, minus})]
  · exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  · intro x hx
    have hp : x.val 1 ≠ sineAxis a := fun h => hx (by rw [hk x _ h]; simp [plus])
    have hm : x.val 1 ≠ -sineAxis a := fun h => hx (by rw [hk x _ h]; simp [minus])
    have hzero : (sineSlope p w a).value 2 l x.val = 0 := by
      by_cases he : ∃ π : Equiv.Perm (Fin 2), l ∘ π = jetQuadraticWord w JetMultiIndex.zero
      · obtain ⟨π, hπ⟩ := he
        rw [sineSlope_value_of_perm p w a l x.val π hπ]
        have hne : π 0 ≠ π 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (π.injective h)
        have hx0 : x.val 0 = (0 : Pt) := x.property
        have hnp : -x.val 1 ≠ sineAxis a := fun he => hm (neg_eq_iff_eq_neg.mp he)
        have hnm : -x.val 1 ≠ -sineAxis a := fun he => hp (neg_injective he)
        have hd : x.val (π 1) - x.val (π 0) = x.val 1 ∨
            x.val (π 1) - x.val (π 0) = -x.val 1 := by
          generalize π 0 = i at hne ⊢
          generalize π 1 = j at hne ⊢
          fin_cases i <;> fin_cases j
          · exact (hne rfl).elim
          · left
            change x.val 1 - x.val 0 = x.val 1
            rw [hx0, sub_zero]
          · right
            change x.val 0 - x.val 1 = -x.val 1
            rw [hx0, zero_sub]
          · exact (hne rfl).elim
        rcases hd with h | h <;> simp only [h, hp, hm, hnp, hnm, ite_false, mul_zero]
      · exact sineSlope_value_eq_zero_of_no_perm p w a l x.val (fun π h => he ⟨π, h⟩)
    simp [hzero]

/-- Each literal sine leaf has finite spatial norm at a fixed positive
scale. Its raw mass can grow as the scale tends to zero, so the running
estimate uses the centered coefficient instead. -/
theorem sineSlope_finiteAt (p : Fin 2 → ℝ × ℝ) (w a : Fin 2) (κ b s : ℝ) :
    (sineSlope p w a).FiniteAt κ b s := by
  unfold JetKernel.FiniteAt JetKernel.normAt
  rw [tsum_eq_single 0]
  · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    unfold JetKernel.degreeNorm
    apply ENNReal.mul_lt_top (by norm_num)
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    exact fun l _ => sineSlope_sectorNorm_lt_top p w a κ s l
  · intro n hn
    have hzero (l : Fin (n + 2) → JetLeg) : (sineSlope p w a).sectorNorm κ s (n + 1) l = 0 := by
      rw [(sineSlope p w a).sectorNorm_eq_at κ s (n + 1) l 0]
      have hd : n + 1 + 1 ≠ 2 := by omega
      simp [sineSlope_zero_of_degree_ne p w a _ hd]
    simp [JetKernel.degreeNorm, hzero]

/-- At a fixed input scale the literal local embedding has a linear
norm bound. Here the constant can depend on that scale, as needed for
the physical endpoint split. -/
theorem KernelChart.sineEmbed_normAt_le_at_scale (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (κ b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ l : JetLocalCoefficients,
      (D.embed j l).normAt κ b (infraredScale D.shell j) ≤
        ENNReal.ofReal (C * (l.magnitude : ℝ)) := by
  let s := infraredScale D.shell j
  let a (wa : Fin 2 × Fin 2) := ((sineSlope D.p wa.1 wa.2).normAt κ b s).toReal
  let C := 6 * b ^ 2 + b ^ 4 + ∑ wa, a wa
  have hC : 0 ≤ C := by dsimp only [C, a]; positivity
  refine ⟨1 + C, by positivity, ?_⟩
  intro l
  let M := (l.magnitude : ℝ)
  have hM : 0 ≤ M := NNReal.coe_nonneg _
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hν (w : Fin 2) : ‖l.nu w‖ ≤ M := by
    have ht := Finset.le_sup (s := Finset.univ) (f := fun w : Fin 2 => ‖l.nu w‖₊)
      (Finset.mem_univ w)
    exact_mod_cast ht.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hv (wa : Fin 2 × Fin 2) : ‖l.slope wa.1 wa.2‖ ≤ M := by
    have ht := Finset.le_sup (s := Finset.univ) (f := fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊)
      (Finset.mem_univ wa)
    exact_mod_cast ht.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hq : ‖l.quartic‖ ≤ M := by
    change ‖l.quartic‖ ≤ ((max _ ‖l.quartic‖₊ : NNReal) : ℝ)
    exact_mod_cast le_max_right _ ‖l.quartic‖₊
  let L := JetKernel.localize D.p s ⟨l.nu, fun _ _ => 0, l.quartic⟩
  let T (wa : Fin 2 × Fin 2) := (sineSlope D.p wa.1 wa.2).smul (l.slope wa.1 wa.2)
  have he : D.embed j l = L.add (JetKernel.finSum T) := by simp [KernelChart.embed, hD, L, T, s]
  have hn : L.normAt κ b s ≤ ENNReal.ofReal ((6 * b ^ 2 + b ^ 4) * M) :=
    JetKernel.localize_normAt_le_of_coefficients_le D.p κ b s hs _ M hM hν
      (fun _ _ => by simpa only [norm_zero] using hM) hq
  have hA (wa : Fin 2 × Fin 2) : 0 ≤ a wa := ENNReal.toReal_nonneg
  have hT (wa : Fin 2 × Fin 2) : (T wa).normAt κ b s ≤ ENNReal.ofReal (a wa * M) := by
    dsimp only [T]
    rw [JetKernel.smul_normAt, show (sineSlope D.p wa.1 wa.2).normAt κ b s =
      ENNReal.ofReal (a wa) from (ENNReal.ofReal_toReal
        (sineSlope_finiteAt D.p wa.1 wa.2 κ b s).ne).symm]
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hv wa)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hM, mul_comm M]
  have ht := (JetKernel.finSum_normAt_le T κ b s hs.le).trans
    (Finset.sum_le_sum (fun wa _ => hT wa))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun wa _ => mul_nonneg (hA wa) hM), ← Finset.sum_mul] at ht
  rw [he]
  refine (JetKernel.add_normAt_le _ _ κ b s hs.le).trans ((add_le_add hn ht).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  nlinarith

end TiltedIsing.Impl.RG.Packet3
