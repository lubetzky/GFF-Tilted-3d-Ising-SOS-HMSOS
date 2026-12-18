-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthSelectedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptyRelativeSlice

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthLocalRecenter
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelBridge
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPrefixRecenter
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioDegreeReserve
import Mathlib.Tactic

/-! # Price the original ordinary birth request at its field pivot -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5BranchPlacementLabel (emptyBirthRelativeMass item5CenteredChild_eq_of_wordSlots)

/-- The selected child of an ordinary primitive birth has the same
relative mass majorant as an empty allocation in the sourced induction.
The Wick placements can move the pivot freely. The marked local has an
empty tag list and the ratio term retains the old predecessor's tags. -/
theorem cutoffMass_ordinaryBirthChild_le_relativeMass
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredAddress a []) (P Q : Item5PrimitivePrefix D)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (k : Fin (r + 1)) (hk : addr.2.2.2.2 = .inl k)
    (pivot : Fin (a.words k).length) (F : Item5Cutoff) (κ τ : ℝ)
    (keep : List (Option ℕ) → Prop) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let s := infraredScale D.shell j
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let α := Prod.fst ∘ z
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let x₀ := fun i => (z ((a.words k).get i)).2
    let xrel := fun i => x₀ i - x₀ pivot
    let c := addr.2.2.2.1 k (Finset.mem_univ k)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words k).get) *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x₀))) *
      (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) none
        (addr.childRequests (D := D) H K (X.source j) (Y.source j) mask l x k)).cutoffMass F w ≤
      emptyBirthRelativeMass X H K (X.source j) (Y.source j) a mask k c α xrel F κ τ keep := by
  intro X Y H K s ζ ξ z α w x₀ xrel c hζ hξ hmax
  let L := α ∘ (a.words k).get
  let d := (a.words k).length
  let u := item5CentresForChild a k α (fun i => (L i, xrel i))
  let t := x₀ pivot
  let B (J : Hist j) Γ v :=
    (item5CenteredChild a mask ((Item5CenteredState.localState D).component J Γ [] c) k v).2
  let R (J : Hist j) := if c = .regular ∧ mask k L then (1 + KernelChart.z J)⁻¹ ^ (d / 2) else 0
  have he := addr.cutoffMass_birthChild_eq (j := j) P Q mask l x k hk F w
  dsimp only at he
  have hword : (addr.childSlot l x k).word = [] := by simp [childSlot, subword]
  rw [hword] at he
  change _ =
    (Item5AddressFamily.single (B K (Y.source j) z - B H (X.source j) z)).cutoffMass F w +
      ‖R K - R H‖ₑ * (X.addressRemainder j ⟨[], d, L, x₀⟩).cutoffMass F w at he
  rw [he]
  have hsingle (v : ℂ) : (Item5AddressFamily.single v).cutoffMass F w =
      if keep [] then ‖v‖ₑ else 0 := by
    by_cases h : keep []
    all_goals simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, w,
      Item5AddressFamily.allSegmentsWeight, h]
  rw [hsingle]
  have htranslate : (fun i => xrel i + t) = x₀ := by
    funext i
    exact sub_add_cancel _ _
  have hword : z ∘ (a.words k).get =
      (fun i => ((u i).1, (u i).2 + t)) ∘ (a.words k).get := by
    funext i
    refine Prod.ext ?_ ?_
    · rfl
    change x₀ i = (u ((a.words k).get i)).2 + t
    rw [item5CentresForChild_word]
    exact (congrFun htranslate i).symm
  have hB (J : Hist j) Γ : B J Γ z = B J Γ (fun i => ((u i).1, (u i).2 + t)) :=
    congrArg Prod.snd (item5CenteredChild_eq_of_wordSlots a mask _ k hword)
  have hloc : ‖B K (Y.source j) z - B H (X.source j) z‖ₑ =
      ‖B K (Y.source j) u - B H (X.source j) u‖ₑ := by
    rw [hB K (Y.source j), hB H (X.source j)]
    exact item5_ordinaryLocalChild_sub_enorm_translate a mask H K (X.source j) (Y.source j) c k u t
  have hcover : wickSpatialLength (wickSpatialSites s x₀) =
      wickSpatialLength (wickSpatialSites s xrel) := by
    rw [← htranslate]
    exact wickSpatialLength_sites_translate s xrel t
  have hrec : (X.addressRemainder j ⟨[], d, L, x₀⟩).cutoffMass F w =
      (X.addressRemainder j ⟨[], d, L, xrel⟩).cutoffMass F w := by
    rw [← htranslate]
    exact X.addressRemainder_ordinary_recenter j F τ keep L xrel t
  rw [hloc, hcover, hrec]
  unfold emptyBirthRelativeMass
  apply mul_le_mul_right
  apply add_le_add le_rfl
  let pred := (X.addressRemainder j ⟨[], d, L, xrel⟩).cutoffMass F w
  change ‖R K - R H‖ₑ * pred ≤ if c = .regular ∧ mask k L then
    ENNReal.ofReal (18 * ‖KernelChart.z K - KernelChart.z H‖) *
      ENNReal.ofReal ((17 / 16 : ℝ) ^ d) * ‖ζ⁻¹ ^ (d / 2)‖ₑ * pred else 0
  by_cases hm : c = .regular ∧ mask k L
  · simp only [R, hm, ite_true, and_self]
    apply mul_le_mul_left
    have hp : (17 / 16 : ℝ) ^ (d / 2 + d / 2) ≤ (17 / 16 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiff : ξ - ζ = KernelChart.z K - KernelChart.z H := by dsimp [ξ, ζ]; ring
    rw [← hdiff, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (item5_unaryRatio_power_le hζ hξ hmax _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (norm_nonneg _))
  · simp only [R, hm, ite_false, sub_self, enorm_zero, zero_mul, le_refl]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
