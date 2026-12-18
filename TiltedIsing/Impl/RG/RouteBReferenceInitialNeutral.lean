-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
import all TiltedIsing.Impl.RG.RouteBReferencePreparedNeutral
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBalance
import Mathlib.Tactic

/-! # Separate flavor support of the all-order reference endpoint -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- At every source order, a charged field word has zero coefficient
after sampling and exterior projection. The UV order coefficients
conserve each chirality separately. -/
theorem packet9RouteBReferenceAllOrderTaylorRun_initial_neutral
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (e : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    (packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin).initial e n a x = 0 := by
  classical
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  have hz (π : Equiv.Perm (Fin n)) :
      routeBReferencePhaseZeroOrderedSource G b g c W e n (a ∘ π) (x ∘ π) = 0 := by
    have hπ : (∑ i, referenceFlavorCharge ((a ∘ π) i).1) ≠ 0 := by
      rwa [show (∑ i, referenceFlavorCharge ((a ∘ π) i).1) =
        ∑ i, referenceFlavorCharge (a i).1 from Equiv.sum_comp π
          (fun i => referenceFlavorCharge (a i).1)]
    obtain ⟨v, hv⟩ : ∃ v : Fin 2, (∑ i, referenceFlavorCharge ((a ∘ π) i).1 v) ≠ 0 := by
      contrapose! hπ
      funext v
      simpa only [Finset.sum_apply, Pi.zero_apply] using hπ v
    unfold routeBReferencePhaseZeroOrderedSource
    split_ifs with hf hjet
    · let ω := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (v = 0)
        else !decide (v = 0)
      let α := packet7C3SeedLabelEquiv G n (fun i => referenceTorus_jetToLabel ((a ∘ π) i).1)
      have hcharge : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0)
          ≠ 0 :=
        (orientedSeedCharge G (a ∘ π) v).trans_ne (neg_ne_zero.mpr hv)
      have hzero (χ : Fin (e.1 :: e.2).length → Bool) :
          W n (e.1 :: e.2).length hf.1 χ α = 0 := by
        unfold W routeBReferenceUVMeasure
        exact referenceUV_sumCoefficients_eq_zero _ _
          (fun r => by rw [hV n _ hf.1 χ α ω hcharge r, smul_zero])
      refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero ?_))
      intro χ _
      refine mul_eq_zero.mpr (Or.inr ?_)
      change routeBReferenceMixedSample G n (e.1 :: e.2).length hf.1 b
        (W n (e.1 :: e.2).length hf.1 χ α) _ = 0
      rw [hzero χ]
      simp only [routeBReferenceMixedSample, routeB_slotSample, VectorMeasure.map_zero,
        VectorMeasure.integral_zero_vectorMeasure, integral_zero]
    · rfl
    · rfl
  change _ * (_ * jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource G b g c W e) n a x) = 0
  simp only [jetAntisymmetrize, hz, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
