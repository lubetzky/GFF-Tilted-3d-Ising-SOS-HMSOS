-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarReceivingMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWeight
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalGauge
import Mathlib.Tactic

/-! # Bare planar field mass before summing the rooted histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The lifted phases have unit modulus. The two remaining volume
normalizations cancel on the external slots of the balanced choice. -/
theorem physicalFieldBarePlanarSiteUnit_prod_norm
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput} (h : UVPlaneFastTupleHistory P) :
    ∏ i : Fin h.degree, ‖physicalFieldBarePlanarSiteUnit G (h.emitter i).2‖ = 1 := by
  let f := lastModeFourierNormalization T
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let u : ℂ := ‖f⁻¹ * N‖
  have hf : f ≠ 0 := by
    unfold f lastModeFourierNormalization
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero (inv_ne_zero hf) hN))
  have hg : ‖torusFirstStepModeGauge G.twist‖ = 1 := by
    simp [torusFirstStepModeGauge, Complex.norm_exp, Complex.mul_re]
  have hunit (p : HexVertex) : (‖physicalFieldBarePlanarSiteUnit G p‖ : ℂ) = vertexGaugeFactor u p := by
    cases hp : p.2 <;> simp [physicalFieldBarePlanarSiteUnit, vertexGaugeFactor, hp, f, N, u,
      norm_mul, norm_inv, hg, torusFirstStepOrientationCharacter_norm, mul_comm]
  let label := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  have hprod := firstTreeRole_prod_external_eq_prod role h.1.property
    (fun l => vertexGaugeFactor u (label l)) hu
    (fun l hl => by
      simp only [role, firstTreeChoiceRole] at hl
      split_ifs at hl with h1 h2
      · simp only [Bool.not_eq_true'] at h2
        simp [vertexGaugeFactor, h2])
    (fun l hl => by
      simp only [role, firstTreeChoiceRole] at hl
      split_ifs at hl with h1 h2
      · simp only [Bool.not_eq_true'] at h2
        simp [vertexGaugeFactor, h2])
  have hcast : (↑(∏ i : Fin h.degree, ‖physicalFieldBarePlanarSiteUnit G (h.emitter i).2‖) : ℂ) = 1 := by
    push_cast
    simp_rw [hunit]
    change (∏ i, vertexGaugeFactor u (label (firstTreeRoleExternalSlot role h.1.property i))) = 1
    rw [hprod, vertexGaugeFactor_slot_prod hu P]
  exact_mod_cast hcast

/-- A complete planar chart word spends one sampled receiving mass per
slot and retains the diameter of its source anchors and lifted emitters. -/
theorem physicalFieldBarePlanarSmoothChart_norm_le_of_receivingMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (src : Fin l → Q[T]) {κ ρ s L : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hL : 0 ≤ L) :
    let a := κ * Real.sqrt s
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ L) →
    let z (i : Fin (n+2)) : Q[T] := torusFirstStepModeCoordinates (h.emitter (Fin.cast hn i)).2.1
    let b := physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h
    let t := 2 * L * ρ * Real.sqrt s
    ‖physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs‖ ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src z))) * ‖b‖ * t^(n+2) / s^2 := by
  intro a g hg z b t
  let P (i : Fin (n+2)) := (h.emitter (Fin.cast hn i)).2
  let recv i := physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O (P i))
  let B := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src z)))
  let price := (ρ * Real.sqrt s)^(n+2) / s^2
  let W (x : Q[T]) := Real.exp (a * Real.sqrt (infraredTorusDistance Γ[T] x))
  have hprice : 0 ≤ price := by unfold price; positivity
  have hrow (i : Fin (n+2)) :
      (∑ l : Fin 4, ∑ x : Q[T], W x * ‖recv i l (x+z i)‖) ≤ ‖physicalFieldBarePlanarSiteUnit G (P i)‖ * (2*L) := by
    have he := physicalFieldBarePlanarSmoothWave_weightedMass G S O hO (P i) a
    change (∑ l : Fin 4, ∑ x : Q[T], W x * ‖recv i l (x+z i)‖) = _ at he
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (Finset.sum_le_sum (fun f _ => hg f)).trans_eq (by simp)
  have hprod : ∏ i : Fin (n+2), ‖physicalFieldBarePlanarSiteUnit G (P i)‖ = 1 := by
    exact ((finCongr hn).prod_comp (fun i => ‖physicalFieldBarePlanarSiteUnit G (h.emitter i).2‖)).trans
      (physicalFieldBarePlanarSiteUnit_prod_norm G h)
  have hm := (physicalFieldBarePlanarSmoothChart_projected_word D β ξ w G S O e owner u h
    hn (Nat.lt_succ_self n) src κ ρ s hρ hs ∅ (by simp)).2
  rw [hm]
  let shift := Equiv.piCongrRight (fun i : Fin (n+2) => Equiv.addRight (z i))
  calc
    _ = ∑ l : Fin (n+2) → Fin 4, ∑ x : Fin (n+2) → Q[T], price *
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src (fun i => x i + z i)))) *
        ‖b * ∏ i, recv i (l i) (x i + z i)‖) := by
      refine Finset.sum_congr rfl fun l _ => (shift.sum_comp (fun x => price *
        (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src x))) *
          ‖b * ∏ i, recv i (l i) (x i)‖))).symm
    _ ≤ ∑ l : Fin (n+2) → Fin 4, ∑ x : Fin (n+2) → Q[T],
        (price * (B * ‖b‖)) * ∏ i, W (x i) * ‖recv i (l i) (x i + z i)‖ := by
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun x _ => ?_
      have hSpatial := physicalT3_uvSourcedDiameterWeight_le_of_receivingDisplacements Γ[T] src z x hκ hs.le
      change _ ≤ B * ∏ i, W (x i) at hSpatial
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSpatial (norm_nonneg _)) hprice).trans_eq ?_
      rw [norm_mul, norm_prod, Finset.prod_mul_distrib]
      ring
    _ = (price * (B * ‖b‖)) * ∏ i, ∑ l : Fin 4, ∑ x : Q[T], W x * ‖recv i l (x+z i)‖ := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.prod_sum]
      simp_rw [Fintype.prod_sum]
    _ ≤ (price * (B * ‖b‖)) * ∏ i, ‖physicalFieldBarePlanarSiteUnit G (P i)‖ * (2*L) := by
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => ?_) (fun i _ => hrow i)) ?_
      · positivity
      · exact mul_nonneg hprice (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    _ = _ := by
      rw [Finset.prod_mul_distrib, hprod, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp only [price, B, t]
      simp only [mul_pow]
      ring

end TiltedIsing.Impl.RG.Packet3
