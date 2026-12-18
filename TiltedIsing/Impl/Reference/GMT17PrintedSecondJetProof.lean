-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedOrder
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeRegrouping
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondDiagonalBridge
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondQuarticBridge
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondQuarticBridge
import TiltedIsing.Impl.Reference.GMT17PrintedSecondActualPrefixMass
import Mathlib.Tactic

/-! # Second printed jets from the joint signed parent series -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

private def secondPrintedPlacedTreeEquiv :
    (Σ n, SecondPrintedParentPlacement n) ≃ Σ τ : ShellTree 1, τ.Positions 1 where
  toFun p := ⟨p.2.1.val, p.2.2⟩
  invFun p := ⟨secondParentOrder p.1, ⟨p.1, rfl⟩, p.2⟩
  left_inv p := by
    obtain ⟨n, ⟨τ, rfl⟩, p⟩ := p
    rfl
  right_inv _ := rfl

private def secondAllPrintedPlacement {d : ℕ} (i : Σ n, SecondCompleteRelativeIndex n d) :
    Option (Σ n, SecondPrintedParentPlacement n) :=
  (secondCompletePrintedPlacement i.2).map (Sigma.mk i.1)

private noncomputable def secondAllPrintedPlacementFiber {n d : ℕ}
    (p : SecondPrintedParentPlacement n) :
    {t : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement t = some p} ≃
      {t : Σ n, SecondCompleteRelativeIndex n d //
        secondAllPrintedPlacement t = some ⟨n, p⟩} := by
  let f (t : {t : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement t = some p}) :
      {t : Σ n, SecondCompleteRelativeIndex n d // secondAllPrintedPlacement t = some ⟨n, p⟩} :=
    ⟨⟨n, t.val⟩, by simp [secondAllPrintedPlacement, t.property]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
  · rintro ⟨⟨m, u⟩, h⟩
    unfold secondAllPrintedPlacement at h
    cases ht : secondCompletePrintedPlacement u with
    | none => simp only [ht, Option.map_none, reduceCtorEq] at h
    | some q =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      have hm : m = n := congrArg Sigma.fst h
      subst m
      exact ⟨⟨u, ht.trans (congrArg some (eq_of_heq (Sigma.mk.inj h).2))⟩, Subtype.ext rfl⟩

private theorem secondPrintedFast_summable :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 → ∀ d ≤ 1,
      ∀ q : Probe 2 (2 * (d + 1)),
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        Summable (fun τ : ShellTree 1 => torusPairing q (fun k => ∑' p : τ.Positions 1,
          (secondTreeFastWords a s τ 0 p).symbol d q.color k)) := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondCompleteRelativeTest_hasSum
  obtain ⟨r₂, hr₂, H₂⟩ := secondTreeFast_eq_printed_tree_fibers
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a w ha hw z hz d hd q s
  let f (t : Σ n, SecondCompleteRelativeIndex n d) :=
    torusPairing q (secondCompletePrintedSymbol a w z t.2 q.color)
  have hf : Summable f :=
    (H₁ a w (ha.trans (min_le_left _ _)) (hw.trans (min_le_left _ _)) z hz d hd q).summable.congr
      (fun t => (secondCompletePrintedTest_eq_relative a w z t.2 q).symm)
  have hm := hasSum_some_fibers_of_none_zero secondAllPrintedPlacement f hf (fun i hi => by
    apply secondCompletePrintedTest_eq_zero_of_no_placement a w z (hz.trans_lt (by norm_num)) i.2 q
    unfold secondAllPrintedPlacement at hi
    cases h : secondCompletePrintedPlacement i.2 with
    | none => rfl
    | some p => simp only [h, Option.map_some, reduceCtorEq] at hi)
  let E := secondPrintedPlacedTreeEquiv
  have hPlace := E.symm.summable_iff.mpr hm.summable
  refine hPlace.sigma.congr fun τ => ?_
  let n := secondParentOrder τ
  have he (p : τ.Positions 1) :
      (∑' t : {t : Σ n, SecondCompleteRelativeIndex n d //
          secondAllPrintedPlacement t = some (E.symm ⟨τ, p⟩)}, f t.val) =
        ∑' t : {t : SecondCompleteRelativeIndex n d //
          secondCompletePrintedPlacement t = some ⟨⟨τ, rfl⟩, p⟩},
          torusPairing q (secondCompletePrintedSymbol a w z t.val q.color) := by
    exact ((secondAllPrintedPlacementFiber ⟨⟨τ, rfl⟩, p⟩).tsum_eq (fun t => f t.val)).symm
  exact (tsum_congr he).trans
    (H₂ a w (ha.trans (min_le_right _ _)) (hw.trans (min_le_right _ _)) z hz d hd q n ⟨τ, rfl⟩)

private theorem secondPreparedPoint_test_hasSum_orders (a z : ℝ) {d : ℕ}
    (q : Probe 2 (2 * (d + 1))) (hZ : (z : ℂ) = planeRatio (secondIncomingPoint a))
    (hmass : (∑' n, ∑' i, planeSecondWickMass (planePrepared (secondIncomingPoint a)) z n d i) < ⊤) :
    HasSum (fun n : ℕ => ∑' i : RootedTopWord d × PlaneWickDatum (n + 1) d,
      torusPairing q (secondOrderedWickSymbol (planePrepared (secondIncomingPoint a))
        z q.color ⟨n, i⟩))
      (torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) q.color)) := by
  let K := planePrepared (secondIncomingPoint a)
  have hPoint := secondPointFast_test_hasSum_of_jointMass K z q hmass
  have hv : secondPointFast K (z : ℂ) 0 = secondOutgoingPoint a := by
    unfold secondOutgoingPoint
    exact congrArg (fun t => secondPointFast K t 0) hZ
  rw [← hv]
  exact hPoint.sigma (fun n => (hPoint.summable.sigma_factor n).hasSum)

private theorem secondPrintedFast_hasSum_prepared :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ,
      (z : ℂ) = planeRatio (secondIncomingPoint a) →
      (w : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      ∀ d ≤ 1, ∀ q : Probe 2 (2 * (d + 1)),
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        HasSum (fun τ : ShellTree 1 => torusPairing q (fun k => ∑' p : τ.Positions 1,
          (secondTreeFastWords a s τ 0 p).symbol d q.color k))
          (torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) q.color)) := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondTreeFast_hasSum_resolved_order
  obtain ⟨r₂, hr₂, H₂⟩ := secondResolvedOrder_eq_preparedOrder
  obtain ⟨r₃, hr₃, H₃⟩ := secondPrintedFast_summable
  obtain ⟨r₄, C, hr₄, hC, H₄⟩ := secondIncomingPoint_normalizedQuartic_le
  obtain ⟨r₅, _, _, _, hr₅, _, _, _, H₅⟩ := secondPreparedPoint_jointMass_le
  let R := min r₁ (min r₂ r₃)
  have hR : 0 < R := lt_min hr₁ (lt_min hr₂ hr₃)
  refine ⟨min (min r₄ r₅) (min R (R / C)), lt_min (lt_min hr₄ hr₅)
    (lt_min hR (div_pos hR hC)), ?_⟩
  intro a ha w z hZ hW d hd q s
  have ha₄ := (ha.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ha₅ := (ha.trans (min_le_left _ _)).trans (min_le_right _ _)
  have haR := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hwR : |w| ≤ R := by
    have hh := (H₄ a ha₄).2
    rw [← hW, Complex.norm_real, Real.norm_eq_abs] at hh
    have haC := (ha.trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [mul_comm C _] at hh
    exact hh.trans ((le_div_iff₀ hC).mp haC)
  have hhalf : ‖(z : ℂ)‖ ≤ 1 / 2 := by
    rw [hZ]
    exact (H₄ a ha₄).1
  let K := planePrepared (secondIncomingPoint a)
  let J (n : ℕ) := RootedTopWord d × PlaneWickDatum (n + 1) d
  have hmass : (∑' n, ∑' i : J n, planeSecondWickMass K z n d i) < ⊤ := by
    rw [hZ]
    obtain ⟨hTwo, hFour⟩ := H₅ a ha₅
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact hTwo.trans_lt ENNReal.ofReal_lt_top
    · exact hFour.trans_lt ENNReal.ofReal_lt_top
  let P (n : ℕ) := ∑' i : J n, torusPairing q (secondOrderedWickSymbol K z q.color ⟨n, i⟩)
  let F (τ : ShellTree 1) := torusPairing q (fun k => ∑' p : τ.Positions 1,
    (secondTreeFastWords a s τ 0 p).symbol d q.color k)
  have hf : Summable F := H₃ a w ((haR.trans (min_le_right _ _)).trans (min_le_right _ _))
    ((hwR.trans (min_le_right _ _)).trans (min_le_right _ _)) z hhalf d hd q
  have horder (n : ℕ) : HasSum (fun τ : {τ : ShellTree 1 // secondParentOrder τ = n} => F τ.val) (P n) := by
    have hEq : (∑' t : SecondCompleteRelativeIndex n d,
        torusPairing q (secondCompleteRelativeSymbol a w z t q.color)) = P n :=
      H₂ a w ((haR.trans (min_le_right _ _)).trans (min_le_left _ _))
        ((hwR.trans (min_le_right _ _)).trans (min_le_left _ _)) z hhalf hZ hW d hd q n
    rw [← hEq]
    exact H₁ a w (haR.trans (min_le_left _ _)) (hwR.trans (min_le_left _ _)) z hhalf d hd q n
  exact secondFast_hasSum_of_order hf (secondPreparedPoint_test_hasSum_orders a z q hZ hmass) horder

/-- The printed second successor has both conserving jets of the
native point expansion, with the isolated quartic carry counted once. -/
theorem secondJetIdentities : SecondDiagonalIdentity ∧ SecondQuarticIdentity := by
  obtain ⟨r, hr, H⟩ := secondPrintedFast_hasSum_prepared
  refine ⟨secondDiagonalIdentity_of_fast_hasSum ⟨r, hr, ?_⟩,
    secondQuarticIdentity_of_fast_hasSum ⟨r, hr, ?_⟩⟩
  · intro a ha w z hZ hW q hq
    rw [← hq]
    exact H a ha w z hZ hW 0 (by omega) q
  · intro a ha w z U hZ hW _ q hq
    rw [← hq]
    exact H a ha w z hZ hW 1 le_rfl q

end TiltedIsing.Impl.Reference.GMT17Printed
