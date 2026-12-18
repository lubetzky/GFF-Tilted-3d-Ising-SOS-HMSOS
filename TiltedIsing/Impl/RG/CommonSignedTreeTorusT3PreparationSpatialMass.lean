-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PreparedSiteSlots
import Mathlib.Tactic

import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Analysis.Complex.Exponential

/-! # Spatial mass and the sharp receiving-slot projector -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Shifting the emitted and receiving sites together preserves the
preparation matrix element and its phase. -/
theorem physicalT3_preparedSiteSlot_translate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ)
    (l : JetLeg × Q[T]) (y t : Q[T]) :
    physicalT3PreparedSiteSlot G A k z (l.1,l.2 + t) (y + t) =
      physicalT3PreparedSiteSlot G A k z l y := by
  simp only [physicalT3PreparedSiteSlot, add_sub_add_right_eq_sub]

private theorem charge_pair_sum {T : RGTorusShape} (a : Fin 4) (χ η : AddChar Q[T] ℂ) :
    (∑ y : Q[T], finiteVolumeBBFCharge a χ (-y) * finiteVolumeBBFCharge a η y) =
      if χ = η then (Fintype.card Q[T] : ℂ) else 0 := by
  have eq (b c : AddChar Q[T] ℂ) : (∑ y : Q[T], b (-y) * c y) =
      if b = c then (Fintype.card Q[T] : ℂ) else 0 := by
    calc
      _ = ∑ y : Q[T], (c / b) y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [AddChar.div_apply, AddChar.map_neg_eq_inv, mul_comm]
      _ = _ := by
        rw [AddChar.sum_eq_ite]
        simp [show c / b = 0 ↔ b = c by change c / b = 1 ↔ b = c; rw [div_eq_one, eq_comm]]
  rw [eq]
  by_cases h : a.val % 2 = 0 <;> simp [finiteVolumeBBFCharge, h]

/-- The Fourier coefficient of an undifferentiated receiving kernel at
the origin is the exact physical indicator times the single field unit. -/
theorem physicalT3_preparedSiteSlot_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) (a : Fin 4)
    (χ : AddChar Q[T] ℂ) :
    (∑ y : Q[T], physicalT3PreparedSiteSlot G A k z ((a, JetMultiIndex.zero),0) y *
      finiteVolumeBBFCharge a χ y) =
      physicalT3PreparationMultiplier G A k z (G.grid.symm (infraredLabelFlavor a, χ)) := by
  let b (η : AddChar Q[T] ℂ) :=
    physicalT3PreparationMultiplier G A k z (G.grid.symm (infraredLabelFlavor a, η))
  let N := (Fintype.card Q[T] : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [physicalT3PreparedSiteSlot, jetLegMultiplier_zero, mul_one, zero_sub]
  change (∑ y : Q[T], (N⁻¹ * ∑ η : AddChar Q[T] ℂ, b η * finiteVolumeBBFCharge a η (-y)) *
    finiteVolumeBBFCharge a χ y) = b χ
  calc
    _ = N⁻¹ * ∑ y : Q[T], ∑ η : AddChar Q[T] ℂ,
        b η * (finiteVolumeBBFCharge a η (-y) * finiteVolumeBBFCharge a χ y) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = N⁻¹ * ∑ η : AddChar Q[T] ℂ, b η *
        ∑ y : Q[T], finiteVolumeBBFCharge a η (-y) * finiteVolumeBBFCharge a χ y := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [charge_pair_sum (T := T) a]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change N⁻¹ * (b χ * N) = b χ
      rw [mul_comm (b χ), ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- The first spatial moment of an individual receiving kernel controls the
variation between its Fourier values. Applied to a jump, this gives a lower
bound on the moment that must be paid if the kernel is retained separately. -/
theorem physicalT3_fourierFirstMoment_ge_of_jump
    {I : Type*} [Fintype I] (kernel phase nextPhase : I → ℂ) (distance : I → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hphase : ∀ i, ‖phase i - nextPhase i‖ ≤ δ * distance i) :
    ‖(∑ i, kernel i * phase i) - (∑ i, kernel i * nextPhase i)‖ / δ ≤
      ∑ i, ‖kernel i‖ * distance i := by
  apply (div_le_iff₀ hδ).mpr
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖kernel i * phase i - kernel i * nextPhase i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, δ * (‖kernel i‖ * distance i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, norm_mul, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hphase i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm δ]

/-- For a retained and a dropped frequency, any separate absolute
first-moment bound on the site kernel must pay the jump. The phase
separation is measured on the same chosen site representatives. -/
theorem physicalT3_preparedSiteSlot_firstMoment_ge_of_active_drop
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) (a : Fin 4)
    (χ η : AddChar Q[T] ℂ) (distance : Q[T] → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hphase : ∀ y, ‖finiteVolumeBBFCharge a χ y - finiteVolumeBBFCharge a η y‖ ≤ δ * distance y)
    (hχ : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
        (infraredLabelFlavor a, χ)) ≠ 0)
    (hη : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
        (infraredLabelFlavor a, η)) = 0) :
    ‖if k = 0 then (1 : ℂ) else (1 + z)^(-(1/2 : ℂ))‖ / δ ≤
      ∑ y, ‖physicalT3PreparedSiteSlot G A k z ((a, JetMultiIndex.zero),0) y‖ * distance y := by
  have h := physicalT3_fourierFirstMoment_ge_of_jump
    (physicalT3PreparedSiteSlot G A k z ((a, JetMultiIndex.zero),0))
    (finiteVolumeBBFCharge a χ) (finiteVolumeBBFCharge a η) distance hδ hphase
  rw [physicalT3_preparedSiteSlot_fourier, physicalT3_preparedSiteSlot_fourier] at h
  simpa only [physicalT3PreparationMultiplier, Equiv.apply_symm_apply, ite_eq_left hχ,
    ne_self_iff_false, hη, if_false, sub_zero] using h

/-- A separate stretched-exponential reserve on the receiving kernel
must also pay the Fourier jump. The lower bound is inverse in the
phase separation at fixed spatial scale and field unit. -/
theorem physicalT3_preparedSiteSlot_weightedMass_ge_of_active_drop
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) (a : Fin 4)
    (χ η : AddChar Q[T] ℂ) (distance : Q[T] → ℝ) {δ κ s : ℝ}
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hd : ∀ y, 0 ≤ distance y)
    (hphase : ∀ y, ‖finiteVolumeBBFCharge a χ y - finiteVolumeBBFCharge a η y‖ ≤ δ * distance y)
    (hχ : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
        (infraredLabelFlavor a, χ)) ≠ 0)
    (hη : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
        (infraredLabelFlavor a, η)) = 0) :
    (κ ^ 2 * s / 2) * (‖if k = 0 then (1 : ℂ) else (1 + z)^(-(1/2 : ℂ))‖ / δ) ≤
      ∑ y, ‖physicalT3PreparedSiteSlot G A k z ((a, JetMultiIndex.zero),0) y‖ *
        Real.exp (κ * Real.sqrt (s * distance y)) := by
  let K := physicalT3PreparedSiteSlot G A k z ((a, JetMultiIndex.zero),0)
  have hMoment := physicalT3_preparedSiteSlot_firstMoment_ge_of_active_drop
    G A k z a χ η distance hδ hphase hχ hη
  calc
    _ ≤ (κ ^ 2 * s / 2) * ∑ y, ‖K y‖ * distance y :=
      mul_le_mul_of_nonneg_left hMoment (by positivity)
    _ = ∑ y, ‖K y‖ * (κ ^ 2 * (s * distance y) / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h := Real.pow_div_factorial_le_exp _
        (mul_nonneg hκ (Real.sqrt_nonneg (s * distance y))) 2
      simpa only [mul_pow, Real.sq_sqrt (mul_nonneg hs (hd y)), Nat.factorial_two,
        Nat.cast_ofNat] using h

/-- If the physical projector retains one frequency and removes another,
an inherited slot can have a nonzero receiving coefficient away from
its emitted site. Equality of the two site addresses would lose a
summand already at this single slot. -/
theorem physicalT3_preparedSiteSlot_exists_nonzero_offDiagonal
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) (a : Fin 4)
    (χ η : AddChar Q[T] ℂ)
    (hscale : (if k = 0 then (1 : ℂ) else (1 + z)^(-(1/2 : ℂ))) ≠ 0)
    (hχ : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
        (infraredLabelFlavor a, χ)) ≠ 0)
    (hη : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
        (infraredLabelFlavor a, η)) = 0) :
    ∃ y : Q[T], y ≠ 0 ∧ physicalT3PreparedSiteSlot G A k z ((a, JetMultiIndex.zero),0) y ≠ 0 := by
  by_contra! h
  let K := physicalT3PreparedSiteSlot G A k z ((a, JetMultiIndex.zero),0)
  have hpoint (θ : AddChar Q[T] ℂ) :
      (∑ y : Q[T], K y * finiteVolumeBBFCharge a θ y) = K 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · exact fun y _ hy => by rw [show K y = 0 from h y hy, zero_mul]
    · simp
  have hχ' := (hpoint χ).symm.trans (physicalT3_preparedSiteSlot_fourier G A k z a χ)
  have hη' := (hpoint η).symm.trans (physicalT3_preparedSiteSlot_fourier G A k z a η)
  apply hscale
  exact (by
    simpa only [physicalT3PreparationMultiplier, Equiv.apply_symm_apply, ite_eq_left hχ,
      ne_self_iff_false, hη, if_false] using hχ'.symm.trans hη')

end TiltedIsing.Impl.RG.Packet3
