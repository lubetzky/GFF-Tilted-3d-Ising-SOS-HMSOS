-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.RouteBSelectedPinnedSeedCharge
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusMarkKernelSymmetry

/-! # Charge convention of the prepared Route B seed -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 Packet3

private theorem summedUV_reverseCharge
    (D : AdaptedInfraredCutoffData) (g : ℝ) (V : RouteBReferenceOrders)
    (hV : V.PinnedViaUV D) {f m : ℕ} (hf : 2 ≤ f) (hm : 0 < m)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (hfin hfin') :
    routeBReferenceUVMeasure D g V f m hf χ α hfin =
      (-1 : ℂ)^m •
        routeBReferenceUVMeasure D g V f m hf χ (fun l => ((α l).1, !(α l).2)) hfin' := by
  unfold routeBReferenceUVMeasure
  simpa only [VectorMeasure.map_id] using
    (referenceUV_sumCoefficients_smul_map _ _ hfin' hfin ((-1 : ℂ)^m) id measurable_id
      (fun r => by
        rw [hV.reverseCharge hf χ α r (by omega), VectorMeasure.map_id, smul_comm]))

private theorem preparedSeed_reverseCharge
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
    prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin) f m β col =
      (-1 : ℂ)^m • prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
        f m (fun l => (((β l).1.1, !(β l).1.2), (β l).2)) col := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [prepared, sub_zero, packet9RouteBReferencePlaneSeed_apply D g c V hfin hf he]
  by_cases hβ : ∀ l, (β l).2 = JetMultiIndex.zero
  · simp only [ite_eq_left hβ]
    conv_rhs => rw [smul_comm]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [summedUV_reverseCharge D g V hV hf (Nat.succ_pos _) χ (fun l => (β l).1)
      (hfin f (m+1) hf χ _) (hfin f (m+1) hf χ _)]
    exact smul_comm _ _ _
  · simp only [ite_eq_right hβ, smul_zero]

/-- At positive source degree the prepared L4 seed in the unflipped field
convention agrees, after the normalized field permutation average, with
the receiver projection times the source sign. -/
theorem routeB_alternatingPreparedSeed_eq_signedReceiver
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let U := ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
      (B f m (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
        (fun x => x ∘ Sum.map π.symm id)
    (∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f m (β ∘ π) col).map (fun x => x ∘ Sum.map π.symm id)) =
      (-1 : ℂ)^m • U := by
  classical
  intro B U
  dsimp only [U]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  have h := preparedSeed_reverseCharge D g c V hV hfin hf he hm (β ∘ π) col
  change B f m (β ∘ π) col = _ at h
  rw [h, VectorMeasure.map_smul]
  exact smul_comm _ _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
