-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
import TiltedIsing.Impl.RG.FirstTreesChoiceProducts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Retained-choice count at fixed emitted field degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The remaining cost of choosing the emitted slots can be paid at
any positive per-slot weight. Restrict to the requested degree before
relaxing the balanced choices to all subsets of the original slots. -/
theorem physicalFieldBare_choiceCount_le_of_reserve
    {N : ℕ} (colour : Fin N → Bool) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    let I := {s : TorusFirstStepBBFChoice colour //
      firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external = n}
    (Fintype.card I : ℝ) ≤ t⁻¹^n * (1+t)^N := by
  intro I
  let ins (s : I) : Finset (Fin N) := s.val.valᶜ
  have hinj : Function.Injective ins := by
    intro x y h
    exact Subtype.ext (Subtype.ext (compl_injective h))
  let subsets := (Finset.univ : Finset I).image ins
  have hCard (s : I) : (ins s).card = n := by
    have hType : {i : Fin N // firstTreeChoiceRole colour s.val.val i = .external} ≃ ins s :=
      Equiv.subtypeEquivRight (fun i => by
        by_cases h : i ∈ s.val.val
        · cases hcolour : colour i <;> simp [ins, firstTreeChoiceRole, h, hcolour]
        · simp [ins, firstTreeChoiceRole, h])
    rw [← Fintype.card_coe, ← Fintype.card_congr hType]
    exact s.property
  have he (s : Finset (Fin N)) (hs : s ∈ subsets) : s.card = n := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hs
    exact hCard q
  have h := firstTreeRestrictedChoiceSum_le (fun _ : Fin N => t) (fun _ => 1)
    (fun _ => ht.le) (fun _ => zero_le_one) subsets
  simp only [Finset.prod_const, one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at h
  have hsum : (∑ s ∈ subsets, t^s.card) = (Fintype.card I : ℝ) * t^n := by
    rw [Finset.sum_congr rfl (fun s hs => congrArg (t^·) (he s hs)), Finset.sum_const,
      nsmul_eq_mul, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [hsum, add_comm t 1] at h
  have ht' : 0 < t^n := pow_pos ht n
  exact ((le_inv_mul_iff₀ ht').2 (by simpa only [mul_comm] using h)).trans_eq (by rw [inv_pow])

/-- The original emitted-slot choices, their field assignment
factorial and the extra patch border at degrees two and four fit
under any positive exponential endpoint reserve. This spends one
inverse square root of the shell scale on each emitted occurrence. -/
theorem physicalFieldBare_emittedChoiceMass_le_of_scaleReserve
    {N : ℕ} (colour : Fin N → Bool) (n : ℕ) (hn : n = 2 ∨ n = 4)
    {s η K : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hη : 0 < η)
    (hK₀ : 0 ≤ K) (hK₁ : K ≤ 2) :
    let I := {u : TorusFirstStepBBFChoice colour //
      firstTreeRoleCount (firstTreeChoiceRole colour u.val) .external = n}
    let C := max 5 (2 * Real.exp 1 / η)
    (n.factorial : ℝ) * K^n * Real.exp (n : ℝ) * (Fintype.card I : ℝ) ≤
      C^(2+n) / (Real.sqrt s)^n * Real.exp (η*N) := by
  intro I C
  let t := η * Real.sqrt s
  have ht : 0 < t := mul_pos hη (Real.sqrt_pos.mpr hs)
  have htη : t ≤ η := by
    have h := Real.sqrt_le_sqrt hs₁
    rw [Real.sqrt_one] at h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hη.le
  have hChoices : (Fintype.card I : ℝ) ≤ t⁻¹^n * (1+t)^N :=
    physicalFieldBare_choiceCount_le_of_reserve colour n ht
  have hE : (1+t)^N ≤ Real.exp (η*N) := by
    rw [mul_comm η (N : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      have h := Real.add_one_le_exp t
      rw [add_comm] at h
      exact h.trans (Real.exp_le_exp.mpr htη)) _
  have hFac : (n.factorial : ℝ) ≤ C^2 := by
    have hSq : (5 : ℝ)^2 ≤ C^2 := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 2
    rcases hn with rfl | rfl
    · norm_num [Nat.factorial] at * <;> linarith
    · norm_num [Nat.factorial] at * <;> linarith
  have hProd : K * Real.exp 1 / η ≤ C :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK₁ (Real.exp_nonneg _)) hη.le).trans (le_max_right _ _)
  have hPow : (K*Real.exp 1/η)^n ≤ C^n := pow_le_pow_left₀ (by positivity) hProd _
  calc
    _ ≤ (n.factorial : ℝ) * K^n * Real.exp (n : ℝ) * (t⁻¹^n * (1+t)^N) :=
      mul_le_mul_of_nonneg_left hChoices (by positivity)
    _ = (n.factorial : ℝ) * (K*Real.exp 1/η)^n / (Real.sqrt s)^n * (1+t)^N := by
      rw [show (n : ℝ) = (n : ℝ)*1 by rw [mul_one], Real.exp_nat_mul]
      unfold t
      simp only [div_pow, mul_pow, mul_inv_rev, div_eq_mul_inv, inv_pow]
      ring
    _ ≤ _ := by
      rw [pow_add C 2 n]
      refine mul_le_mul (div_le_div_of_nonneg_right ?_ (by positivity)) hE (by positivity) (by positivity)
      exact mul_le_mul hFac hPow (by positivity) (by positivity)

end TiltedIsing.Impl.RG.Packet3

