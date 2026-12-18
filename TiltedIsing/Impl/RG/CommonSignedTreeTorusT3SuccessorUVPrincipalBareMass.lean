-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSelectedDisc
public import TiltedIsing.Impl.RG.FirstStepFamilyData
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLineBudgets

/-! # Bare fast line mass in the principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The original family envelope bounds both bare-fast orientations
on the principal section. Each fixed row or column visits a subset of
plane displacements once, independently of the number of section sites. -/
theorem uvPrincipalBareFast_mass_le_of_familyEnvelope
    {T : RGTorusShape} {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (z : ι)
    (o : X[T] → HexCoord) (ho : ∀ u, (o u : X[T]) = u)
    {a : ℝ} (ha : a ≤ C.rowExponent) :
    let x := torusFirstStepModeCoordinates ∘ o
    let mass (u v : X[T]) := firstIntegrationSpatialWeight a (x u - x v) *
      ‖K.covariance.kernel z (x u - x v)‖
    (∀ u, (∑ v, mass u v) ≤ C.rowMass) ∧ (∀ v, (∑ u, mass u v) ≤ C.rowMass) := by
  intro x mass
  have hx : Function.Injective x := by
    intro u v h
    have ho' : o u = o v := torusFirstStepModeCoordinates.injective h
    rw [← ho u, ← ho v, ho']
  let f (r : Pt) := firstIntegrationSpatialWeight a r * ‖K.covariance.kernel z r‖
  have hf (r : Pt) : 0 ≤ f r := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hm : (∑' r, ENNReal.ofReal (f r)) ≤ ENNReal.ofReal C.rowMass := by
    have h (r : Pt) : ‖(firstIntegrationSpatialWeight a r : ℂ) * K.covariance.kernel z r‖ = f r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ firstIntegrationSpatialWeight a r from Real.exp_nonneg _)]
    simpa only [h] using uvPlaneTuple_selectedFastMass_le_of_rowExponent K z ha
  have hfinite (d : X[T] → Pt) (hd : Function.Injective d) :
      (∑ u, f (d u)) ≤ C.rowMass := by
    apply (ENNReal.ofReal_le_ofReal_iff C.rowMass_pos.le).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => hf (d u))]
    exact (by simpa only [tsum_fintype] using
      ENNReal.tsum_comp_le_tsum_of_injective hd (fun r => ENNReal.ofReal (f r)) :
        (∑ u, ENNReal.ofReal (f (d u))) ≤ ∑' r, ENNReal.ofReal (f r)).trans hm
  exact ⟨fun u => hfinite (fun v => x u - x v) (fun _ _ h => hx (sub_right_inj.mp h)),
    fun v => hfinite (fun u => x u - x v) (fun _ _ h => hx (sub_left_inj.mp h))⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

