-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothOutgoing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingSiteMass
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates

/-! # Weighted mass of the signed outgoing image row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The outgoing site row on the physical quotient is bounded in the
same weight by the lifted planar row, with the ordered colour factor. -/
theorem physicalT3_outerSiteLine_weightedMass_le_of_planar
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (p : Fin (Fintype.card X[T]) × Fin 2) {a : ℝ} (ha : 0 ≤ a) :
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let rB := r / Real.sqrt cut.cutoff.d.val
    let rW := r * Real.sqrt cut.cutoff.d.val
    let unit := physicalT3OuterOutgoingSiteUnit T G.twist rB rW (decide (p.2 = 0))
    let E := torusFirstStepModeQuotientEquiv T
    let z := E (rgBerezinCoordinateIndex T p.1)
    let g (x : Q[T]) := ∑' γ : Γ[T], physicalT3OuterSiteLine cut G.twist r p.2
      (o (rgBerezinCoordinateIndex T p.1)) (o (E.symm (x+z))) γ
    Summable (fun x => firstIntegrationSpatialWeight a x * ‖f x‖) →
    firstStepTorusWeightedNorm Γ[T] a g ≤
      ‖unit‖ * (if p.2 = 0 then |rB| else |rW|) * firstStepPlanarWeightedNorm a f := by
  classical
  intro f rB rW unit E z g hf
  let x := o (rgBerezinCoordinateIndex T p.1)
  let R := torusFirstStepModeCoordinates
  let dis (q : X[T]) (γ : Γ[T]) := R (if p.2 = 0 then o q - x else x - o q) + γ.val
  let W (q : Q[T]) := Real.exp (a * Real.sqrt (infraredTorusDistance Γ[T] q))
  let b (q : X[T]) (γ : Γ[T]) := physicalTorusOuterOutgoingImage cut G.twist r p.2 x
    (o q, p.2 = 0) γ
  let row (p : X[T] × Γ[T]) := firstIntegrationSpatialWeight a (dis p.1 p.2) * ‖b p.1 p.2‖
  have hsum : Summable row ∧ (∑' p, row p) =
      (if p.2 = 0 then |rB| else |rW|) * firstStepPlanarWeightedNorm a f :=
    physicalT3_outerOutgoingSiteImage_mass_of_weightedSummable cut a hf T G.twist r p.2 x o ho
  have hdist (q : X[T]) (γ : Γ[T]) :
      infraredTorusDistance Γ[T] (E q-z) ≤ momentumNorm ((dis q γ).1, (dis q γ).2) := by
    have hproj : (R (o q) : Q[T]) = E q := by
      rw [← torusFirstStepModeQuotientEquiv_mk T, ho q]
    have hpin : (R x : Q[T]) = z := by
      rw [← torusFirstStepModeQuotientEquiv_mk T, show (x : X[T]) = _ from ho _]
    have hγ : (γ.val : Q[T]) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr γ.property
    have hd := infraredTorusDistance_le_lift Γ[T] (dis q γ)
    by_cases hc : p.2 = 0
    · simpa only [dis, hc, ite_true, map_sub, QuotientAddGroup.mk_add,
        QuotientAddGroup.mk_sub, hγ, add_zero, hproj, hpin] using hd
    · simpa only [dis, hc, ite_false, map_sub, QuotientAddGroup.mk_add,
        QuotientAddGroup.mk_sub, hγ, add_zero, hproj, hpin, ← neg_sub z (E q),
        torusFirstTrees_quotientDistance_neg] using hd
  have hweight (q : X[T]) (γ : Γ[T]) : W (E q-z) ≤ firstIntegrationSpatialWeight a (dis q γ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdist q γ)) ha)
  have hrow (q : X[T]) :
      W (E q-z) * ‖g (E q-z)‖ ≤ ‖unit‖ * ∑' γ : Γ[T], row (q,γ) := by
    have hg : g (E q-z) = ∑' γ : Γ[T], unit * b q γ := by
      simp only [g, sub_add_cancel, AddEquiv.symm_apply_apply, physicalT3OuterSiteLine, b, unit, rB, rW, x]
    have habs := physicalT3_outerSiteLine_summable_norm G cut r G.sites p q o ho
    change Summable (fun γ : Γ[T] => ‖unit * b q γ‖) at habs
    calc
      _ ≤ W (E q-z) * ∑' γ : Γ[T], ‖unit * b q γ‖ := by
        rw [hg]
        exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm habs) (Real.exp_nonneg _)
      _ = ∑' γ : Γ[T], W (E q-z) * ‖unit * b q γ‖ := (tsum_mul_left).symm
      _ ≤ ∑' γ : Γ[T], ‖unit‖ * row (q,γ) := by
        refine (habs.mul_left _).tsum_le_tsum (fun γ => ?_)
          ((hsum.1.comp_injective (fun i j h => (Prod.mk.inj h).2)).mul_left _)
        rw [norm_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hweight q γ) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := tsum_mul_left
  let e : X[T] ≃ Q[T] := E.toEquiv.trans (Equiv.subRight z)
  change (∑ q : Q[T], W q * ‖g q‖) ≤ _
  rw [← Equiv.sum_comp e (fun q => W q * ‖g q‖)]
  calc
    _ ≤ ∑ q : X[T], ‖unit‖ * ∑' γ : Γ[T], row (q,γ) := Finset.sum_le_sum fun q _ => hrow q
    _ = ‖unit‖ * ∑' q : X[T], ∑' γ : Γ[T], row (q,γ) := by rw [tsum_fintype, Finset.mul_sum]
    _ = _ := by rw [← hsum.1.tsum_prod, hsum.2, mul_assoc]

end TiltedIsing.Impl.RG.Packet3
