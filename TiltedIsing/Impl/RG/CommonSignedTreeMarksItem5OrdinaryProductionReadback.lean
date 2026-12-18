-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionExterior
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionStep

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldColorExhaustion
import Mathlib.Tactic

/-! # Identification of the ordinary signed limit -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- At every shell on either chart the signed limit on original complete
addresses gives the canonical production coefficient at every retained
degree. The exchange of color and exterior sums uses the mass on the
original common cutoff. -/
theorem centeredFieldLimit_nil_eq_orderedField_of_cutoffMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ)
    {n : ℕ} (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt)
    {κ b c₁ cΓ R : ℝ}
    (hShell : D.loc = .sine → j ≠ 0 →
      Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R))
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    {cap : ENNReal} (hcap : cap < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨[], n + 2, a, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ cap)
    (ho : ∀ k l y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k l y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k l y)))
    (hs : ∀ f k l y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k l y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k l y))) :
    B.centeredFieldLimit j ⟨[], n + 2, a, x⟩ =
      orderedField (B.paired j) (B.sourcePrepared j) [] (n + 2) a x := by
  let s : Item5RemainderSlot := ⟨[], n + 2, a, x⟩
  let k (π : Equiv.Perm (Fin (n + 2))) := (s.exteriorProbe D π).weight
  let l (π : Equiv.Perm (Fin (n + 2))) := a ∘ π
  let y (π : Equiv.Perm (Fin (n + 2))) := fun i => x (π i) - x (π 0)
  let H : Hist j := fun i => B.history i.val
  let V := B.centeredProductionState j
  let I := Item5UnmarkedFieldAddress (n + 2) []
  let Z (π : Equiv.Perm (Fin (n + 2))) (i : I) :=
    if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
      Item5UnmarkedFieldAddress.coefficient V H (B.source j) (B.paired j) (l π) (y π) i else 0
  let P (π : Equiv.Perm (Fin (n + 2))) (d : Item5FieldColor (n + 2)) :=
    k π * d.unalternatedOrdinary (B.paired j) (B.sourcePrepared j []) (l π) (y π)
  have hprobe (π : Equiv.Perm (Fin (n + 2))) :
      Summable (P π) ∧ k π * (∑' i, Z π i) = ∑' d, P π d := by
    by_cases hz : k π = 0
    · simpa only [P, hz, zero_mul, tsum_zero, and_true] using
        (summable_zero : Summable (fun _ : Item5FieldColor (n + 2) => (0 : ℂ)))
    · have hsum : Summable (Z π) :=
        B.summable_exteriorProbe_of_cutoffMass_and_predecessorLimits hValid j s π hcap hmass hz
          (Nat.succ_ne_zero _) ho hs
      obtain ⟨hraw, heq⟩ := B.tsum_ordinaryCenteredLabels_eq_production_of_summable j
        (l π) (y π) hShell hκ hb hO hsum
      exact ⟨hraw.mul_left _, by rw [heq]; exact tsum_mul_left.symm⟩
  let K := D.input H (B.ordinaryPrefix j)
  have hDk (d : Item5FieldColor (n + 2)) :
      d.productionCoefficient (B.paired j) (B.sourcePrepared j) [] a x = ∑ π, P π d :=
    d.productionCoefficient_nil_eq_sum_exterior (B.paired j) K (B.sourcePrepared j) rfl a x
  have hsum : Summable (fun d : Item5FieldColor (n + 2) =>
      d.productionCoefficient (B.paired j) (B.sourcePrepared j) [] a x) :=
    (summable_sum (s := Finset.univ) (fun π _ => (hprobe π).1)).congr fun d => (hDk d).symm
  rw [Item5FieldColor.production_eq_tsum_colors (B.paired j) (B.sourcePrepared j) [] a x hsum]
  change _ + (∑ π, k π * ∑' i, Z π i) = _
  simp_rw [hDk]
  rw [Summable.tsum_finsetSum (fun π _ => (hprobe π).1)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun π _ => (hprobe π).2)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
