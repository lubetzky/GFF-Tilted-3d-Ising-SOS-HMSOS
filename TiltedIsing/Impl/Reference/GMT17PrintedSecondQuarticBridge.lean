-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJetIdentities
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointTests
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointSeries
import TiltedIsing.Impl.Reference.GMT17PrintedCarryJets
import TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticMass
import Mathlib.Tactic

/-! # Reduction of the second quartic identity to the fast tree series -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native Filter
open scoped ENNReal

/-- The normalized point quartic carries the conserving germ of its torus
tests. This uses the quartic moment bound alone. -/
theorem secondPoint_quarticGerm_of_torusTests :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ V : Probe 2 4 → ℂ,
      (∀ q, q.color = id →
        V q = torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 1) id)) →
      HasConservingGerm V id (latticeOrderedQuartic (secondOutgoingPoint a)) := by
  obtain ⟨r, _, _, _, hr, _, _, _, H⟩ := secondPreparedPoint_rootedMoments_le
  refine ⟨r, hr, fun a ha V hV => ?_⟩
  let K := secondOutgoingPoint a
  have h₄ := (H a ha).2.1
  have hs : Summable (fun w : RootedTopWord 1 => ‖rootedTopWeight w * K 1 w.val‖) := by
    simpa only [K, secondOutgoingPoint, secondIncomingPoint, toReal_enorm] using ENNReal.summable_toReal (h₄.trans_lt ENNReal.ofReal_lt_top).ne
  have hA : PlaneAlternating K := secondPointFast_alternating _ _ _
  have hT : PlaneTranslationInvariant K := by
    apply secondPointFast_translationInvariant_of_translationInvariant
    apply secondPlanePrepared_translationInvariant_of_translationInvariant
    intro d w t
    exact congrArg₂ (· + ·) (planeBare_top_translationInvariant a d w t)
      (planeFastContribution_top_translationInvariant a d w t)
  have hG := hasConservingGerm_torusPairing_of_color (j := 2) (n := 3)
    (color := id) sum_fermiPoint_quartic (continuous_orderedPointDensity K id hs) (V := V) hV
  exact hG.congr (Eventually.of_forall fun p => topNativeOrderedDensity_quartic K hA hT hs.of_norm p)

/-- The printed parent insertion count minus one, matching the point Wick
series index. A unary inherited vertex has order zero. -/
def secondParentOrder : ShellTree 1 → ℕ
  | .inl _ => 0
  | .inr ⟨k, _⟩ => k + 1

/-- The tested fast quartic of one nontrivial printed tree. -/
noncomputable def secondTreeFastQuarticTest (a : ℝ) (s : ShellHistory 1) (q : Probe 2 4)
    (τ : ShellTree 1) : ℂ :=
  torusPairing q (fun k => ∑' p : τ.Positions 1, (secondTreeFastWords a s τ 0 p).symbol 1 q.color k)

/-- The point quartic tested at a fixed parent insertion count. -/
noncomputable def secondPointQuarticOrderTest (a z : ℝ) (q : Probe 2 4) (n : ℕ) : ℂ :=
  ∑' i : RootedTopWord 1 × PlaneWickDatum (n + 1) 1,
    torusPairing q (secondOrderedWickSymbol (planePrepared (secondIncomingPoint a))
      z q.color ⟨n, i⟩)

/-- The full quartic identity follows from reassembling just the fast
quartic tests. The all-slow unary continuation has zero quartic value
after the outer sum and the trivial tree carries exactly (w_1). -/
theorem secondQuarticIdentity_of_fast_hasSum
    (hFast : ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ (w z : ℝ) (U : Action 2),
      (z : ℂ) = planeRatio (secondIncomingPoint a) →
      (w : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      Functional.Step a 1 ![(bareCoordinate a, 0), (w, z)] U →
      ∀ q : Probe 2 4, q.color = id →
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        HasSum (secondTreeFastQuarticTest a s q)
          (torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 1) id))) :
    SecondQuarticIdentity := by
  obtain ⟨r₁, hr₁, HF⟩ := hFast
  obtain ⟨r₂, hr₂, HS⟩ := secondUnarySlow_quartic_germ_of_guards
  obtain ⟨r₃, hr₃, HP⟩ := secondPoint_quarticGerm_of_torusTests
  obtain ⟨r₄, _, hr₄, _, HR⟩ := secondPreparedKernel_pinned_support_mass_le 1 le_rfl 0
  let r := min r₁ (min r₂ (min r₃ r₄))
  refine ⟨r, lt_min hr₁ (lt_min hr₂ (lt_min hr₃ hr₄)), ?_⟩
  intro a ha w z U ell z₂ hz hw hStep hJets
  have ha₁ := ha.trans (min_le_left _ _)
  have ha₂ := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₃ := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₄ := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  have hsmall : ‖(z : ℂ)‖ ≤ 1 / 2 := by
    rw [hz]
    exact (HR a ha₄).1
  have hZ : ∀ i : Fin 2, 1 + (s i).2 ≠ 0 := by
    intro i
    fin_cases i
    · norm_num [s]
    · change 1 + z ≠ 0
      rw [Complex.norm_real, Real.norm_eq_abs] at hsmall
      linarith only [(abs_le.mp hsmall).1]
  obtain ⟨R, hR₀, hR, _⟩ := HS a ha₂ w z hZ hStep.1
  let L (q : Probe 2 4) := ∑' τ : ShellTree 0, torusPairing q (fun k => ∑' p : τ.Positions 0,
    (secondUnarySlowWords a s τ 0 p).symbol 1 q.color k)
  have htest (q : Probe 2 4) (hq : q.color = id) :
      U 1 q - localQuartic 2 w 1 q - L q =
        torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 1) id) := by
    let fast := torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 1) id)
    have hsf := hStep.second_slow_hasSum_of_fast_hasSum (hsmall.trans_lt (by norm_num))
      hZ 1 q fast (HF a ha₁ w z U hz hw hStep q hq)
    have hs₂ : (∑' τ : ShellTree 1, torusPairing q (fun k => ∑' p : τ.Positions 1,
        (secondTreeSlowWords a s τ 0 p).symbol 1 q.color k)) = L q := by
      let G (τ : ShellTree 1) := torusPairing q (fun k => ∑' p : τ.Positions 1,
        (secondTreeSlowWords a s τ 0 p).symbol 1 q.color k)
      have hs : Summable G := hsf.summable
      change (∑' τ, G τ) = _
      change Summable (fun τ : ShellTree 0 ⊕ (Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0) => G τ) at hs
      change (∑' τ : ShellTree 0 ⊕ (Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0), G τ) = _
      rw [(hs.comp_injective Sum.inl_injective).tsum_sum (hs.comp_injective Sum.inr_injective)]
      have hr (τ : Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0) : G (Sum.inr τ) = 0 := by
        simp [G, secondTreeSlowWords, TreeWords.symbol, torusPairing]
      simp only [hr, tsum_zero, add_zero]
      rfl
    have hs := hsf.tsum_eq
    change (∑' τ : ShellTree 1, torusPairing q (fun k => ∑' p : τ.Positions 1,
      (secondTreeSlowWords a s τ 0 p).symbol 1 q.color k)) =
      U 1 q - localQuartic 2 w 1 q - fast at hs
    rw [hs₂] at hs
    linear_combination -hs
  obtain ⟨F, _, hF, _, hℓ, _⟩ := hJets.sub_localQuartic w
  have hComp := hF.sub hR
  have hQ := HP a ha₃ (fun q => U 1 q - localQuartic 2 w 1 q - L q) htest
  have he := (hComp.eventuallyEq hQ).eq_of_nhds
  change F 0 - R 0 = latticeOrderedQuartic (secondOutgoingPoint a) 0 at he
  rw [hℓ, hR₀, sub_zero, Complex.ofReal_sub, latticeOrderedQuartic_zero] at he
  linear_combination he

private theorem secondFastQuarticTest_summable_of_slow {a w z : ℝ} {U : Action 2}
    (hsmall : ‖(z : ℂ)‖ < 1) (hStep : Functional.Step a 1 ![(bareCoordinate a, 0), (w, z)] U)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (q : Probe 2 4)
    (hs : Summable (fun τ : ShellTree 0 => torusPairing q (fun k => ∑' p : τ.Positions 0,
      (secondUnarySlowWords a ![(bareCoordinate a, 0), (w, z)] τ 0 p).symbol 1 q.color k))) :
    Summable (secondTreeFastQuarticTest a ![(bareCoordinate a, 0), (w, z)] q) := by
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  let S (τ : ShellTree 1) := torusPairing q (fun k => ∑' p : τ.Positions 1,
    (secondTreeSlowWords a s τ 0 p).symbol 1 q.color k)
  have hS : Summable S := by
    change Summable (fun τ : ShellTree 0 ⊕ (Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0) => S τ)
    apply Summable.sum _
    · exact hs
    · have hzero : (fun τ : Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0 => S (Sum.inr τ)) =
          fun _ => 0 := funext fun t => by simp [S, secondTreeSlowWords, TreeWords.symbol, torusPairing]
      simpa only [Function.comp_def, hzero] using
        (summable_zero : Summable (fun _ : Σ k : ℕ, Fin (k + 2) → Unit ⊕ ShellTree 0 => (0 : ℂ)))
  have hPrint := secondRecursiveTreeValue_hasSum_of_step hsmall hZ hStep 1 q
  refine (hPrint.summable.sub hS).congr fun τ => ?_
  change Functional.recursiveTreeValue a 1 s 1 (Sum.inr τ) q - S τ =
    secondTreeFastQuarticTest a s q τ
  rw [secondRecursiveTreeValue_eq_slow_add_fast a s hZ hStep.1]
  change S τ + secondTreeFastQuarticTest a s q τ - S τ = secondTreeFastQuarticTest a s q τ
  exact add_sub_cancel_left _ _

private theorem secondFast_hasSum_of_order {f : ShellTree 1 → ℂ} {g : ℕ → ℂ} {v : ℂ}
    (hf : Summable f) (hg : HasSum g v)
    (h : ∀ n, HasSum (fun τ : {τ : ShellTree 1 // secondParentOrder τ = n} => f τ.val) (g n)) :
    HasSum f v := by
  let E := Equiv.sigmaFiberEquiv secondParentOrder
  have hOrder := ((E.hasSum_iff.mpr hf.hasSum).sigma h)
  have he := hOrder.unique hg
  exact he ▸ hf.hasSum

private theorem secondPointQuarticOrderTest_hasSum_of_jointMass (a z : ℝ)
    (q : Probe 2 4) (hq : q.color = id) (hz : (z : ℂ) = planeRatio (secondIncomingPoint a))
    (hMass : (∑' n : ℕ, ∑' i, planeSecondWickMass (planePrepared (secondIncomingPoint a))
      (z : ℂ) n 1 i) < ⊤) :
    HasSum (secondPointQuarticOrderTest a z q)
      (torusPairing q (topNativeOrderedDensity (secondOutgoingPoint a) (d := 1) id)) := by
  let K := planePrepared (secondIncomingPoint a)
  have hPoint := secondPointFast_test_hasSum_of_jointMass K z q hMass
  have hV : secondPointFast K (z : ℂ) 0 = secondOutgoingPoint a := by
    rw [hz]
    rfl
  rw [hV, hq] at hPoint
  exact (hPoint.sigma fun n => (hPoint.summable.sigma_factor n).hasSum).congr_fun
    (fun n => by unfold secondPointQuarticOrderTest; rw [hq])

/-- The quartic fast identity can be proved at each insertion count
separately. The outer order regrouping follows from the printed Step,
the summable unary quartic series and the point moment bound. -/
theorem secondQuarticIdentity_of_fastOrder_hasSum
    (hOrder : ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w z : ℝ,
      (z : ℂ) = planeRatio (secondIncomingPoint a) →
      (w : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) →
      ∀ (q : Probe 2 4), q.color = id → ∀ n : ℕ,
        HasSum (fun τ : {τ : ShellTree 1 // secondParentOrder τ = n} =>
          secondTreeFastQuarticTest a ![(bareCoordinate a, 0), (w, z)] q τ.val)
          (secondPointQuarticOrderTest a z q n)) :
    SecondQuarticIdentity := by
  apply secondQuarticIdentity_of_fast_hasSum
  obtain ⟨r₁, hr₁, H⟩ := hOrder
  obtain ⟨r₂, hr₂, HS⟩ := secondUnarySlow_quartic_germ_of_guards
  obtain ⟨r₃, _, _, _, hr₃, _, _, _, HP⟩ := secondPreparedPoint_jointMass_le
  obtain ⟨r₄, _, hr₄, _, HR⟩ := secondPreparedKernel_pinned_support_mass_le 1 le_rfl 0
  refine ⟨min r₁ (min r₂ (min r₃ r₄)), lt_min hr₁ (lt_min hr₂ (lt_min hr₃ hr₄)), ?_⟩
  intro a ha w z U hz hw hStep q hq s
  have ha₁ := ha.trans (min_le_left _ _)
  have ha₂ := (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₃ := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₄ := ((ha.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  let K := planePrepared (secondIncomingPoint a)
  have hsmall : ‖(z : ℂ)‖ ≤ 1 / 2 := by
    rw [hz]
    exact (HR a ha₄).1
  have hZ : ∀ i : Fin 2, 1 + (s i).2 ≠ 0 := by
    intro i
    fin_cases i
    · norm_num [s]
    · change 1 + z ≠ 0
      rw [Complex.norm_real, Real.norm_eq_abs] at hsmall
      linarith only [(abs_le.mp hsmall).1]
  obtain ⟨_, _, _, hS⟩ := HS a ha₂ w z hZ hStep.1
  have hf := secondFastQuarticTest_summable_of_slow (hsmall.trans_lt (by norm_num)) hStep hZ q (hS q hq)
  have hMass : (∑' n : ℕ, ∑' i, planeSecondWickMass K (z : ℂ) n 1 i) < ⊤ := by
    rw [hz]
    exact (HP a ha₃).2.trans_lt ENNReal.ofReal_lt_top
  have hPoint := secondPointQuarticOrderTest_hasSum_of_jointMass a z q hq hz hMass
  exact secondFast_hasSum_of_order hf hPoint (H a ha₁ w z hz hw q hq)

end TiltedIsing.Impl.Reference.GMT17Printed
