-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPlacements
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedChildMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointFubini
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointSeries
import Mathlib.Tactic

/-! # Signed tests of a parent with different preparations in its slots -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- The tested integrand at one rooted datum when each child can use its
own point kernel. The same connected Pfaffian occurs for every choice. -/
noncomputable def secondMixedParentSymbol {n d : ℕ}
    (K : Fin (n + 1) → PlaneKernel) (z : ℝ) (q : Probe 2 (2 * (d + 1)))
    (i : RootedTopWord d × PlaneWickDatum (n + 1) d)
    (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  secondOrderedWickSymbol (fun _ _ => 1) z q.color ⟨n, i⟩ k *
    ∏ j, K j (i.2.degree j) (secondParentInputWord ⟨n, i⟩ j)

/-- A single envelope dominates the signed symbols for every childwise
choice at a fixed order. The bound retains the full Pfaffian. -/
theorem secondMixedParentTest_summable_of_wickMass {n d : ℕ}
    (K : Fin (n + 1) → PlaneKernel) (Q : PlaneKernel) (z : ℝ)
    (q : Probe 2 (2 * (d + 1)))
    (hK : ∀ j m v, ‖K j m v‖ₑ ≤ ‖Q m v‖ₑ)
    (hMass : (∑' i, planeSecondWickMass Q z n d i) < ⊤) :
    Summable (fun i => torusPairing q (secondMixedParentSymbol K z q i)) := by
  let B (i : RootedTopWord d × PlaneWickDatum (n + 1) d) :=
    ((2 * (d + 1)).factorial : ℝ≥0∞) * planeSecondWickMass Q z n d i
  have hB : (∑' i, B i) < ⊤ := by
    rw [show (∑' i, B i) = ((2 * (d + 1)).factorial : ℝ≥0∞) *
      ∑' i, planeSecondWickMass Q z n d i from ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hMass
  let parentCount : Countable (SecondParentDatum d) := secondOrderedWickIndex_countable d
  let orderCount : Countable (RootedTopWord d × PlaneWickDatum (n + 1) d) :=
    Function.Injective.countable (f := fun i => (⟨n, i⟩ : SecondParentDatum d))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  have hcont (i) : Continuous (secondMixedParentSymbol K z q i) :=
    (continuous_secondOrderedWickSymbol _ _ _ _).mul continuous_const
  refine (torusPairing_hasSum_of_norm_bound q (secondMixedParentSymbol K z q) hcont
    (ENNReal.summable_toReal hB.ne) (fun i k => ?_)).summable
  rw [← toReal_enorm]
  apply ENNReal.toReal_mono ((ENNReal.le_tsum i).trans_lt hB).ne
  calc
    _ ≤ ‖secondOrderedWickSymbol Q z q.color ⟨n, i⟩ k‖ₑ := by
      rw [secondOrderedWickSymbol_factor Q z q.color k ⟨n, i⟩]
      simp only [secondMixedParentSymbol, enorm_mul, complex_enorm_prod]
      exact mul_le_mul' le_rfl (Finset.prod_le_prod fun j _ => hK j _ _)
    _ ≤ B i := enorm_secondOrderedWickSymbol_le Q z q.color ⟨n, i⟩ k

/-- The same mixed test with the first child held at zero. The weights
are evaluated at the child shapes before summing relative translations. -/
noncomputable def secondMixedRelativeTest {n d : ℕ}
    (K : Fin (n + 1) → PlaneKernel) (z : ℝ) (q : Probe 2 (2 * (d + 1)))
    (A : SecondParentRelativeDatum n d) : ℂ :=
  (((n + 1).factorial : ℂ)⁻¹ * ∏ j, K j (A.1 j).1 (A.1 j).2.val) *
    torusPairing q (secondPhasedParentSymbol z (secondParentRelativeLegs A) A.2.2 q.color)

private theorem secondMixedRelativeTest_eq_rooted {n d : ℕ}
    (K : Fin (n + 1) → PlaneKernel) (hK : ∀ j, PlaneTranslationInvariant (K j))
    (z : ℝ) (q : Probe 2 (2 * (d + 1))) (A : SecondParentRelativeDatum n d) :
    secondMixedRelativeTest K z q A = torusPairing q
      (secondMixedParentSymbol K z q (secondParentRelativeEquiv n d A)) := by
  let i := secondParentRelativeEquiv n d A
  let k₀ : PlaneKernel := fun _ _ => 1
  let v := secondParentRelativeLegs A
  have h₀ := torusPairing_secondParentRelativeSymbol_eq k₀ (fun _ _ _ => rfl) z A q
  have h₁ : secondParentRelativeSymbol k₀ z A q.color =
      fun k => ((n + 1).factorial : ℂ)⁻¹ * secondPhasedParentSymbol z v A.2.2 q.color k := by
    funext k
    simp only [secondParentRelativeSymbol, secondPhasedParentSymbol, k₀, one_mul, v, mul_assoc]
  let F := secondPhasedParentSymbol z v A.2.2 q.color
  let S := secondOrderedWickSymbol k₀ z q.color ⟨n, i⟩
  let B : ℂ := ((n + 1).factorial : ℂ)⁻¹
  have h₂ : B * torusPairing q F = torusPairing q S :=
    (torusPairing_const_mul q B F).symm.trans ((congrArg (torusPairing q) h₁).symm.trans h₀)
  have hv (j : Fin (n + 1)) :
      K j (i.2.degree j) (secondParentInputWord ⟨n, i⟩ j) =
        K j (A.1 j).1 (A.1 j).2.val := by
    have h := congrArg (fun T : PlaneTopRestoredDatum (n + 1) d =>
      K j (T.1 j) (fun b => T.2.1 ⟨j, b⟩)) (secondParentRelativeEquiv_restore n d A)
    change K j (i.2.degree j) (secondParentInputWord ⟨n, i⟩ j) =
      K j (A.1 j).1 (fun b => parentRootedLegs v A.2.2 ⟨j, b⟩) at h
    rw [h]
    let t := Fin.cases 0 A.2.1 j - (v (A.2.2 0)).1
    have hp (b : Fin (2 * ((A.1 j).1 + 1))) :
        parentRootedLegs v A.2.2 ⟨j, b⟩ =
          (((A.1 j).2.val b).1 + t, ((A.1 j).2.val b).2) := by
      refine Prod.ext ?_ rfl
      change ((A.1 j).2.val b).1 + Fin.cases 0 A.2.1 j - (v (A.2.2 0)).1 =
        ((A.1 j).2.val b).1 + (Fin.cases 0 A.2.1 j - (v (A.2.2 0)).1)
      abel
    simp_rw [hp]
    exact hK j _ _ _
  let P : ℂ := ∏ j, K j (A.1 j).1 (A.1 j).2.val
  have hS (k) : secondMixedParentSymbol K z q i k = P * S k := by
    unfold secondMixedParentSymbol
    rw [show (∏ j, K j (i.2.degree j) (secondParentInputWord ⟨n, i⟩ j)) = P from
      Finset.prod_congr rfl fun j _ => hv j]
    exact mul_comm _ _
  change (B * P) * torusPairing q F = torusPairing q (secondMixedParentSymbol K z q i)
  calc
    _ = P * (B * torusPairing q F) := by ring
    _ = P * torusPairing q S := congrArg (P * ·) h₂
    _ = _ := (torusPairing_const_mul q P S).symm.trans (congrArg (torusPairing q) (funext hS)).symm

/-- The signed mixed parent is absolutely summable in relative placement
coordinates under the Wick mass of its common envelope. -/
theorem secondMixedRelativeTest_summable_of_wickMass {n d : ℕ}
    (K : Fin (n + 1) → PlaneKernel) (Q : PlaneKernel) (z : ℝ)
    (q : Probe 2 (2 * (d + 1))) (hT : ∀ j, PlaneTranslationInvariant (K j))
    (hK : ∀ j m v, ‖K j m v‖ₑ ≤ ‖Q m v‖ₑ)
    (hMass : (∑' i, planeSecondWickMass Q z n d i) < ⊤) :
    Summable (secondMixedRelativeTest K z q) := by
  have h := (secondMixedParentTest_summable_of_wickMass K Q z q hK hMass).comp_injective
    (secondParentRelativeEquiv n d).injective
  exact h.congr fun A => (secondMixedRelativeTest_eq_rooted K hT z q A).symm

/-- A quadratic slot whose two ordered Majorana colours differ. -/
def MixedQuadraticChild (V : SecondChildShape) : Prop :=
  ∃ h : V.1 = 0,
    (V.2.val (Fin.cast (by rw [h]) (0 : Fin 2))).2 ≠
      (V.2.val (Fin.cast (by rw [h]) (1 : Fin 2))).2

/-- Restrict a branching parent to mixed quadratic words in one slot.
The signed relative sum vanishes even with different preparations in
the other slots. The fixed-order majorant is applied before summing the
child translations. -/
theorem secondMixedRelativeTest_mixedChild_hasSum_zero_of_wickMass {n d : ℕ}
    (K : Fin (n + 2) → PlaneKernel) (Q : PlaneKernel) (z : ℝ)
    (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (q : Probe 2 (2 * (d + 1))) (r : Fin (n + 2))
    (hT : ∀ j, PlaneTranslationInvariant (K j))
    (hK : ∀ j m v, ‖K j m v‖ₑ ≤ ‖Q m v‖ₑ)
    (hMass : (∑' i, planeSecondWickMass Q z (n + 1) d i) < ⊤) :
    HasSum (fun A : {A : SecondParentRelativeDatum (n + 1) d // MixedQuadraticChild (A.1 r)} =>
      secondMixedRelativeTest K z q A.val) 0 := by
  classical
  let J := Σ V : {V : Fin (n + 2) → SecondChildShape // MixedQuadraticChild (V r)},
    Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (V.val i).1)
  let E : J × (Fin (n + 1) → Position) ≃
      {A : SecondParentRelativeDatum (n + 1) d // MixedQuadraticChild (A.1 r)} :=
    ⟨fun x => ⟨⟨x.1.1.val, x.2, x.1.2⟩, x.1.1.property⟩,
      fun x => (⟨⟨x.val.1, x.property⟩, x.val.2.2⟩, x.val.2.1),
      fun _ => rfl, fun _ => rfl⟩
  let F (x : J × (Fin (n + 1) → Position)) := secondMixedRelativeTest K z q (E x).val
  have hS := secondMixedRelativeTest_summable_of_wickMass K Q z q hT hK hMass
  have hF : Summable F := hS.comp_injective (Subtype.val_injective.comp E.injective)
  have hSlice (x : J) : HasSum (fun t => F (x, t)) 0 := by
    obtain ⟨hr, hc⟩ := x.1.property
    obtain ⟨p, hp⟩ := exists_ne r
    let degree (i : Fin (n + 2)) := (x.1.val i).1
    let U (b : PlaneSlot degree) : Leg := (x.1.val b.1).2.val b.2
    let A : ℂ := ((n + 2).factorial : ℂ)⁻¹ * ∏ j, K j (x.1.val j).1 (x.1.val j).2.val
    let g (t : Fin (n + 1) → Position) :=
      A * torusPairing q (secondPhasedParentSymbol z (secondParentPlacedLegs U t) x.2 q.color)
    have hg : g = fun t => F (x, t) := rfl
    have hs : Summable g := hg.symm ▸ hF.prod_factor x
    exact hg ▸ secondMixedChild_relativeTest_hasSum_zero_of_summable
      (s := n + 1) (d := d) (degree := degree) r p hr hp.symm z hD hZ hz U hc x.2 q A hs
  have h₀ : (∑' x, F x) = 0 := by
    rw [hF.tsum_prod' (fun x => (hSlice x).summable)]
    simp only [fun x => (hSlice x).tsum_eq, tsum_zero]
  exact E.hasSum_iff.mp (h₀ ▸ hF.hasSum)

end TiltedIsing.Impl.Reference.GMT17Printed
