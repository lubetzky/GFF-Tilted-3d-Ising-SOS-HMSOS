-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioDegreeReserve

/-! # The incoming-ratio price on the empty selected birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Price the old-remainder ratio change at the actual empty selected
request. The degree allowance is available at the same field factorial
used by the complete color sum. A failed mask costs zero and the
predecessor keeps its original tag test. -/
theorem rootedRequestMass_emptyBirthSelected_env_of_ratioBounds
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hi : item5AllocationSlots v.2.1 k = [])
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (e : ENNReal) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell j
    let S := rootedChildSlot d pivot v k 0
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let localDiff := rootedSiblingLocal D K (Y.source j) d pivot v k 0 -
      rootedSiblingLocal D H (X.source j) d pivot v k 0
    let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions)))
    let mask := v.2.2.2.1.1 k = .regular ∧ d.mask k S.legs
    let R := ENNReal.ofReal (18 * ‖ξ - ζ‖) *
      ENNReal.ofReal ((17 / 16 : ℝ) ^ S.degree) * ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    Env (fun u p => e * rootedRequestMass X Y j d pivot v F κ τ k keep u p)
      (e * cover * ((if keep [] then ‖localDiff‖ₑ else 0) +
        (if mask then R * (X.addressRemainder j S).cutoffMass F w else 0))) := by
  intro X Y H K ζ ξ s S w localDiff cover mask R hζ hξ hmax
  refine (rootedRequestMass_emptyBirthSelected_env_of_originalCutoff P Q j d pivot v k hk hi
    F κ τ keep e).of_le (fun _ _ => le_rfl) ?_
  apply mul_le_mul_right
  apply add_le_add le_rfl
  let predecessor := (X.addressRemainder j S).cutoffMass F w
  change ‖(if mask then ξ⁻¹ ^ (S.degree / 2) else 0) -
      (if mask then ζ⁻¹ ^ (S.degree / 2) else 0)‖ₑ * predecessor ≤
    if mask then R * predecessor else 0
  by_cases hm : mask
  · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_left hm]
    refine mul_le_mul_left ?_ predecessor
    have hpow : (17 / 16 : ℝ) ^ (S.degree / 2 + S.degree / 2) ≤ (17 / 16 : ℝ) ^ S.degree :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold R
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (item5_unaryRatio_power_le hζ hξ hmax _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _))
  · simp only [hm, ite_false, sub_self, enorm_zero, zero_mul, le_refl]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
