-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatColumn
import TiltedIsing.Impl.RG.InfraredTorusFourier
import Mathlib.Tactic

/-! # The retained left stencil on the actual quotient patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical

/-- Multiplying the periodic covariance on the left by an interior
patch row gives the bare symbol times the fast multiplier. The row
keeps the labelled three orientations of the actual Berezin kernel.
This is the left counterpart of the existing column identity. -/
theorem physicalVacuumFirstChange_quotientLeftStencil_eq
    {T : RGTorusShape} {n t : ℕ} (S : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (i : Fin n) (hi : S.patch i ≠ none)
    (hinterior : ∀ d, ∃ j, S.patch j = S.patch i ∧
      (S.white j).val = quotientNeighbor (rgPeriodLattice T.basis) (S.black i).val d)
    (m : ℝ × ℝ → ℂ) (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let Γ := torusFirstStepModePeriodLattice T
    let M := torusFirstStepModeQuotientEquiv T
    let base := QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset 2))
    let K := torusEntropyPatches_actualBerezinPatchKernel T w y
    (∑ j, rgTorusPatchMatrix S K i j *
      (torusFirstStepModeGauge y *
        torusFirstStepMovingPeriodicRow T y m (M (S.white j).val.1 - q))) =
    torusFirstStepMovingPeriodicRow T y (fun k => kasteleynSymbol w k * m k)
      (M (S.black i).val.1 - q + base) := by
  classical
  intro Γ M base K
  let f (j : Fin n) := torusFirstStepModeGauge y *
    torusFirstStepMovingPeriodicRow T y m (M (S.white j).val.1 - q)
  let ix := rgBerezinCoordinateIndex T
  let b := ix.symm (S.black i).val.1
  let v (j : Fin n) := ix.symm (S.white j).val.1
  let hit (j : Fin n) (r : Fin 3) :=
    S.patch j = S.patch i ∧ (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).2 = v j
  let c (r : Fin 3) := rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b r)
  have hentry (j : Fin n) : rgTorusPatchMatrix S K i j =
      ∑ r : Fin 3, if hit j r then c r else 0 := by
    by_cases hp : S.patch j = S.patch i
    · simp [K, rgTorusPatchMatrix, hi, hp, hit, c,
        torusEntropyPatches_actualBerezinPatchKernel, b, v, ix,
        rgBerezinTorusKernel_apply_eq_directions]
    · simp [K, rgTorusPatchMatrix, hi, hp, hit]
  have he (r : Fin 3) :
      rgBerezinWhiteEndpoint (rgBerezinEdgeAt b r) =
        quotientNeighbor (rgPeriodLattice T.basis) (S.black i).val r := by
    have hb : rgBerezinBlackEndpoint (rgBerezinEdgeAt b r) = (S.black i).val := by
      change (ix (ix.symm (S.black i).val.1), true) = (S.black i).val
      exact Prod.ext (ix.apply_symm_apply _) (S.black i).property.symm
    change quotientNeighbor (rgPeriodLattice T.basis) (rgBerezinBlackEndpoint (rgBerezinEdgeAt b r)) r = _
    rw [hb]
  change (∑ j, rgTorusPatchMatrix S K i j * f j) = _
  simp_rw [hentry, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun r _ => ?_)).trans
    (torusFirstStep_movingPeriodicRow_kasteleynStencil T w y hy₀ hy₁ hy₂ m
      (M (S.black i).val.1 - q + base))
  obtain ⟨j,hj,hji⟩ := hinterior r
  have ht : hit j r := by
    refine ⟨hj,?_⟩
    change ix.symm (rgBerezinWhiteEndpoint (rgBerezinEdgeAt b r)).1 = _
    exact congrArg (ix.symm ∘ Prod.fst) ((he r).trans hji.symm)
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left ht]
    have hpos : (S.white j).val.1 = (S.black i).val.1 +
        QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset r) := by
      rw [hji]
      simp [quotientNeighbor, (S.black i).property]
    have hpos' : M (S.white j).val.1 - q = (M (S.black i).val.1 - q + base) +
        (QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset r)) - base) := by
      have hm : M (QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset r)) =
          QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset r)) :=
        torusFirstStepModeQuotientEquiv_mk T _
      rw [hpos, map_add, hm]
      abel
    simp only [f,hpos',c,rgBerezinEdgeCoefficient,rgBerezinEdgeAt,base,Γ]
    ring
  · intro k _ hk
    have hn : ¬hit k r := by
      intro hh
      have hval := ix.symm.injective (hh.2.symm.trans ht.2)
      apply hk
      apply S.white_injective
      apply Subtype.ext
      exact Prod.ext hval ((S.white k).property.trans (S.white j).property.symm)
    simp [hn]
  · simp

/-- Removing the constant multiplier from the complete stencil
subtracts a quotient delta, for every shift of the character grid. -/
theorem physicalVacuumFirstChange_periodicStencil_sub_delta
    (T : RGTorusShape) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    torusFirstStepMovingPeriodicRow T y m q - (if q = 0 then 1 else 0) =
      torusFirstStepMovingPeriodicRow T y (fun k => m k - 1) q := by
  classical
  let Γ := torusFirstStepModePeriodLattice T
  let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hcard : Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) = N :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hN : (N : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := HexCoord ⧸ rgPeriodLattice T.basis))
  unfold torusFirstStepMovingPeriodicRow
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub]
  have hsum : (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, χ (-q)) =
      if q = 0 then (N : ℂ) else 0 := by
    have h := AddChar.sum_apply_eq_ite (-q)
    by_cases hq : q = 0
    · simpa only [hq, neg_zero, ite_true, hcard] using h
    · have hn : -q ≠ 0 := fun h => hq (neg_eq_zero.mp h)
      rw [ite_eq_right hq]
      exact h.trans (ite_eq_right hn)
  have hz : (N : ℂ)⁻¹ * (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, χ (-q)) =
      if q = 0 then 1 else 0 := by
    rw [hsum]
    by_cases hq : q = 0 <;> simp [hq,hN]
  rw [← hz]

end TiltedIsing.Impl.RG.Packet3

