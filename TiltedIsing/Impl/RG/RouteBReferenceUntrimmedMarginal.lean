-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSingletonDiscPropagation
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationLimits
import all TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import TiltedIsing.Impl.RG.DensityInitialContractions
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferSuccessor

/-! # The normalized untrimmed zero-transfer marginal -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Transfer

private theorem normalizedOrderedSingleton_sourceLaw
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ)
    (ζ : ℂ) (B : JetKernel D.p) (hOrd : X.sourcePrepared j [] = B.value)
    (hLaw : SourceLaw (fun u => X.sourcePrepared j [u.1])) :
    SourceLaw (fun u => sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) [u.1])) := by
  intro e n a x
  let U := X.sourcePrepared j [e.1]
  let K := orderedField (X.paired j) (X.sourcePrepared j) [e.1]
  have hU : SourceRGRawExteriorField U := by
    refine ⟨fun n α y => (hLaw e n α y).1, fun n α y hCharge => ?_⟩
    exact (hLaw e n α y).2 fun h => hCharge ((jetKernelOneStep_balanced_iff_charge α).mp h.2.2)
  have hK : sourceRGRawNormalize ζ K = sourceRGRawAdd (sourceRGRawNormalize ζ U)
      (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction (X.paired j) B.value U)) := by
    change sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) [e.1]) = _
    rw [orderedField_singleton_eq_carry_add_marked, hOrd]
    funext n α x
    exact mul_add _ _ _
  have hExt : SourceRGRawExteriorField (sourceRGRawNormalize ζ K) := by
    rw [hK]
    exact sourceRGRawExteriorField.normalize_add hU
      (normalizedMarkedContraction_exterior (X.paired j) ζ B hU) ζ
  refine ⟨hExt.1 n a x, ?_⟩
  intro hn
  by_cases hDegree : 2 ≤ n
  · apply hExt.2
    intro hCharge
    have hBalanced := (jetKernelOneStep_balanced_iff_charge a).mpr hCharge
    obtain ⟨m, hm⟩ := infraredBalancedLabels_even _ hBalanced
    exact hn ⟨hDegree, ⟨m, hm.trans (two_mul m)⟩, hBalanced⟩
  · change ζ⁻¹^(n/2) * orderedField (X.paired j) (X.sourcePrepared j) [e.1] n a x = 0
    have hZero : X.sourcePrepared j [e.1] n a x = 0 := (hLaw e n a x).2 hn
    rw [Item5Observation.orderedField_eq_prepared_of_degree_lt_two _ _ _ (Nat.lt_of_not_ge hDegree),
      hZero, mul_zero]

/-- The actual normalized outgoing ordered field defines a finite
zero-transfer kernel before the local receiving subtraction. -/
theorem Item5PrimitivePrefix.zeroTransfer_untrimmedKernel_exists_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ σ c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ σ c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (ζ : ℂ) (hζ : ‖ζ⁻¹‖ ≤ 2)
    (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j))
    (hLaw : SourceLaw (fun u => X.sourcePrepared j [u.1]))
    (B : JetKernel D.p) (hOrd : X.sourcePrepared j [] = B.value)
    (hB : B.FiniteAt κ ρ σ) (hSmall : c₁ / cΓ * (B.normAt κ ρ σ).toReal ≤ 1 / 2)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) :
    let L (l : SourceWord) := sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) l)
    ∃ J : JetKernel D.p, J.FiniteAt κ ρ (σ / 2) ∧
      ∀ n a x, HasSum (fun t : Pt => L [(selectedPatchFourierCoord t,e)] n a x) (J.value n a x) := by
  intro L
  have hLCov : PhysicalT2SourceCovariant D.p L := by
    intro t l n a x
    have h := (hCov.orderedField (X.paired j)) t l n a x
    change ζ⁻¹^(n/2) * orderedField (X.paired j) (X.sourcePrepared j)
      (l.map (physicalT2ShiftEdge t)) n a (fun i => x i + t) =
      (ζ⁻¹^(n/2) * orderedField (X.paired j) (X.sourcePrepared j) l n a x) *
        renormalizedLatticeCharacter (jetWordMomentum D.p a) t
    rw [h, mul_assoc]
  exact routeB_zeroTransferKernel_exists_of_discMass L e hLCov
    (normalizedOrderedSingleton_sourceLaw X j ζ B hOrd hLaw) hκ.le hρ (half_pos G.scale_pos)
    (X.orderedField_singleton_halfDiscMass_of_discMass j e G hκ hρ ζ hζ hSelf hBranch B
      hOrd hB hSmall hDisc)

/-- All degrees except the bilinear pass unchanged from the normalized
untrimmed marginal into the receiving marginal. -/
theorem Item5PrimitivePrefix.zeroTransfer_succ_value_eq_untrimmed_of_degree_ne_two
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    (J K : JetKernel D.p) {n : ℕ} (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hJ : HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)] n a x)
      (J.value n a x))
    (hK : HasSum (fun t : Pt => sourceRGRawNormalize (1 + (X.history (j+1)).2)
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
        (K.value n a x)) :
    J.value n a x = K.value n a x := by
  refine hJ.unique (hK.congr_fun fun t => ?_)
  exact X.sourcePrepared_succ_singleton_of_degree_ne_two j _ hn a x

end TiltedIsing.Impl.RG.Packet3
