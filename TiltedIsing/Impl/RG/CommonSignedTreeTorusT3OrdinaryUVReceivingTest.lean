-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVReceivingMultiplier
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Ring

/-! # Signed receiving tests for the principal UV quartic lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The diagonal multiplier in the two physical receiving masks. -/
@[expose] noncomputable def physicalT3UVReceivingMultiplier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (i : Fin G.modes) : ℂ :=
  let A := physicalNativeShellChart (movingNativeChart O)
  let keep (D : AdaptedInfraredCutoffData) (k : ℕ) :=
    coefficientRgRetainedCutoffModes D k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
  if i ∈ keep O 0 ∧ i ∈ keep A (if j = 0 then 0 else 1)
  then (physicalTorusUVJetFactor G S O j i)⁻¹ else 0

private theorem uvReceivingCoefficient_at_label
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j colour ω : Fin 2) (q : X[T]) (x : Q[T]) :
    let α := if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω
    let z := torusFirstStepModeQuotientEquiv T q
    physicalT3UVReceivingCoefficient G S O j colour q α x =
      (Fintype.card Q[T] : ℂ)⁻¹ * ∑ ψ : AddChar Q[T] ℂ,
        physicalT3UVReceivingMultiplier G S O j (G.grid.symm (ω, ψ)) *
          finiteVolumeBBFCharge α ψ (z - x) := by
  intro α z
  have hα : infraredLabelFlavor α = ω := by
    by_cases h : colour = 0 <;> fin_cases ω <;> simp [α, h] <;> decide
  rw [physicalT3_uvReceivingCoefficient_eq_fourier, hα]
  simp only [show α = (if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω) from rfl,
    ite_true]
  rfl

/-- At the original zero-jet receiving sites, the difference from
literal site evaluation is the inverse Fourier transform of the
receiving multiplier minus one. The omitted modes enter with value
minus one and have no relative-period factor. -/
theorem physicalT3_uvReceivingCoefficient_sub_siteDelta
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j colour ω : Fin 2) (q : X[T]) (x : Q[T]) :
    let α := if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω
    let z := torusFirstStepModeQuotientEquiv T q
    physicalT3UVReceivingCoefficient G S O j colour q α x - (if z = x then 1 else 0) =
      (Fintype.card Q[T] : ℂ)⁻¹ * ∑ ψ : AddChar Q[T] ℂ,
        (physicalT3UVReceivingMultiplier G S O j (G.grid.symm (ω, ψ)) - 1) *
          finiteVolumeBBFCharge α ψ (z - x) := by
  intro α z
  let N : ℂ := Fintype.card Q[T]
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcharge : (∑ ψ : AddChar Q[T] ℂ, finiteVolumeBBFCharge α ψ (z - x)) =
      if z = x then N else 0 := by
    by_cases h : α.val % 2 = 0
    · simpa only [finiteVolumeBBFCharge, ite_eq_left h, sub_eq_zero] using
        (AddChar.sum_apply_eq_ite (z - x))
    · simpa only [finiteVolumeBBFCharge, ite_eq_right h, AddChar.inv_apply, neg_eq_zero,
        sub_eq_zero] using (AddChar.sum_apply_eq_ite (-(z - x)))
  have hr : physicalT3UVReceivingCoefficient G S O j colour q α x =
      N⁻¹ * ∑ ψ : AddChar Q[T] ℂ,
        physicalT3UVReceivingMultiplier G S O j (G.grid.symm (ω, ψ)) *
          finiteVolumeBBFCharge α ψ (z - x) :=
    uvReceivingCoefficient_at_label G S O j colour ω q x
  rw [hr]
  change N⁻¹ * _ - _ = N⁻¹ * _
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub, hcharge]
  by_cases hx : z = x
  · simp only [hx, ite_true, inv_mul_cancel₀ hN]
  · simp only [hx, ite_false, mul_zero]

/-- On a complete receiving fibre, one zero-jet UV slot acts on a
charged character by the actual inverse jet factor on the intersection
of the masks. Subtracting the literal site evaluation leaves the
multiplier minus one, including the deleted modes. -/
theorem physicalT3_uvReceivingCoefficient_character_sub_site
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (colour : Fin 2) (ω : Fin 2) (q : X[T]) (χ : AddChar Q[T] ℂ) :
    let α := if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω
    let z := torusFirstStepModeQuotientEquiv T q
    let wave := finiteVolumeBBFCharge α χ
    (∑ x : Q[T], physicalT3UVReceivingCoefficient G S O j colour q α x * wave x) - wave z =
      (physicalT3UVReceivingMultiplier G S O j (G.grid.symm (ω, χ)) - 1) * wave z := by
  intro α z wave
  let μ (ψ : AddChar Q[T] ℂ) := physicalT3UVReceivingMultiplier G S O j (G.grid.symm (ω, ψ))
  have hc (ψ : AddChar Q[T] ℂ) :
      (∑ x : Q[T], finiteVolumeBBFCharge α ψ (z - x) * wave x) =
        if ψ = χ then (Fintype.card Q[T] : ℂ) * wave z else 0 := by
    let u := finiteVolumeBBFCharge α ψ
    have hterm (x : Q[T]) : u (z - x) * wave x = u z * ((u⁻¹ * wave) x) := by
      simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.mul_apply, AddChar.inv_apply]
      ring
    change (∑ x : Q[T], u (z - x) * wave x) = _
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    by_cases hp : ψ = χ
    · subst ψ
      change wave z * (∑ x : Q[T], (wave⁻¹ * wave) x) = _
      simp [mul_comm]
    · have hn : u⁻¹ * wave ≠ 1 := by
        intro he
        have hu : u = wave := inv_mul_eq_one.mp he
        apply hp
        by_cases h : α.val % 2 = 0
        · simpa only [u, wave, finiteVolumeBBFCharge, ite_eq_left h] using hu
        · simpa only [u, wave, finiteVolumeBBFCharge, ite_eq_right h, inv_inj] using hu
      rw [AddChar.sum_eq_zero_of_ne_one hn]
      simp [hp]
  have hsum : (∑ x : Q[T], physicalT3UVReceivingCoefficient G S O j colour q α x * wave x) =
      μ χ * wave z := by
    let N : ℂ := Fintype.card Q[T]
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc
      _ = N⁻¹ * ∑ x : Q[T], ∑ ψ : AddChar Q[T] ℂ,
          μ ψ * (finiteVolumeBBFCharge α ψ (z - x) * wave x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [uvReceivingCoefficient_at_label G S O j colour ω q x]
        simp only [N, mul_assoc, Finset.sum_mul]
        rfl
      _ = N⁻¹ * ∑ ψ : AddChar Q[T] ℂ, μ ψ *
          (∑ x : Q[T], finiteVolumeBBFCharge α ψ (z - x) * wave x) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = N⁻¹ * (μ χ * (N * wave z)) := by
        simp_rw [hc, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rfl
      _ = μ χ * wave z := by
        rw [← mul_assoc, mul_comm N⁻¹ (μ χ), mul_assoc, inv_mul_cancel_left₀ hN]
  rw [hsum]
  change μ χ * wave z - wave z = (μ χ - 1) * wave z
  ring

/-- A deleted mode gives a unit sized signed discrepancy from the
identity receiving operator, with the test summed over the complete
quotient fibre. -/
theorem physicalT3_uvReceivingCoefficient_character_sub_site_norm_of_deleted
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (j colour ω : Fin 2) (q : X[T]) (χ : AddChar Q[T] ℂ)
    (h : physicalT3UVReceivingMultiplier G S O j (G.grid.symm (ω, χ)) = 0) :
    let α := if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω
    let z := torusFirstStepModeQuotientEquiv T q
    let wave := finiteVolumeBBFCharge α χ
    ‖(∑ x : Q[T], physicalT3UVReceivingCoefficient G S O j colour q α x * wave x) - wave z‖ =
      1 := by
  intro α z wave
  rw [physicalT3_uvReceivingCoefficient_character_sub_site G S O j colour ω q χ, h]
  simp only [zero_sub, neg_mul, one_mul, norm_neg, AddChar.norm_apply]

end TiltedIsing.Impl.RG.Packet3
