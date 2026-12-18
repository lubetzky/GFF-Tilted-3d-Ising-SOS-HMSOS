-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
import Mathlib.Tactic

/-! # The tested germ of the full unary diagonal remainder -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem fieldSymbol_wrapMomentum (c : Fin 4) (k : Momentum) (F : PlaneField) :
    fieldSymbol c (wrapMomentum k) F = fieldSymbol c k F := by
  obtain ⟨m, hm⟩ := wrapMomentum_residual k
  let s : Momentum := (2 * Real.pi * (m.1 : ℝ), 2 * Real.pi * (m.2 : ℝ))
  have hs : -k = -wrapMomentum k + -s := by
    change k - wrapMomentum k = s at hm
    rw [← hm]
    abel
  have hr (x : Position) : positionCharacter (-s) x = 1 := by
    have h := positionCharacter_reciprocal (-m) x
    simpa only [s, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, Int.cast_neg, mul_neg] using h
  simp only [fieldSymbol, Finsupp.linearCombination_apply]
  apply congrArg (fun v => F.sum v)
  funext b
  split_ifs
  · rw [hs, positionCharacter_add_momentum, hr, mul_one]
  · rfl

private theorem diagonal_torus_symbol_eq (P : TreeWords) (p : FreeMomenta 1) :
    P.symbol 0 (fun _ => 0) (torusConservingMomenta (fun _ => 0) p) =
      P.symbol 0 (fun _ => 0) (conservingMomenta p) := by
  classical
  have he (F : Fin 2 → PlaneField) :
      wordSymbol F (fun _ => 0) (torusConservingMomenta (fun _ => 0) p) =
        wordSymbol F (fun _ => 0) (conservingMomenta p) := by
    unfold wordSymbol
    congr 1
    ext i j
    fin_cases j
    · have hz : ((0, 0) : Momentum) - p 0 = -p 0 := zero_sub _
      simp [torusConservingMomenta, conservingMomenta, fermiPoint, fieldSymbol_wrapMomentum, hz]
    · rfl
  simp only [TreeWords.symbol, he]

private noncomputable def canonicalUnaryDiagonal (a z : ℝ) (u : TopCanonicalPlacement 0)
    (k : Fin 2 → Momentum) : ℂ :=
  let v := (topContourPlacementDatum u.1.2 u.2).1
  rescaleEven z 0 * topPlacedCoefficient a u *
    (if (v.val 0).2 = 0 ∧ (v.val 1).2 = 0 then diagonalRemainderWave (k 1) (v.val 1).1 else 0)

private theorem continuous_canonicalUnaryDiagonal (a z : ℝ) (u : TopCanonicalPlacement 0) :
    Continuous (canonicalUnaryDiagonal a z u) := by
  let v := (topContourPlacementDatum u.1.2 u.2).1
  change Continuous (fun k : Fin 2 → Momentum => rescaleEven z 0 * topPlacedCoefficient a u *
    (if (v.val 0).2 = 0 ∧ (v.val 1).2 = 0 then diagonalRemainderWave (k 1) (v.val 1).1 else 0))
  by_cases h : (v.val 0).2 = 0 ∧ (v.val 1).2 = 0
  · simp only [h.1, h.2, true_and, ite_true]
    unfold diagonalRemainderWave diagonalWave positionCharacter
    fun_prop
  · simp only [h, ite_false, mul_zero]
    exact continuous_const

private theorem norm_canonicalUnaryDiagonal_le (a z : ℝ) (u : TopCanonicalPlacement 0)
    (k : Fin 2 → Momentum) :
    ‖canonicalUnaryDiagonal a z u k‖ ≤ (4 * ‖rescaleEven z 0‖) *
      ‖rootedTopWeight (topContourPlacementDatum u.1.2 u.2).1 * topPlacedCoefficient a u‖ := by
  unfold canonicalUnaryDiagonal
  dsimp only
  simp only [norm_mul, norm_rootedTopWeight]
  split_ifs
  · refine (mul_le_mul_of_nonneg_left (norm_diagonalRemainderWave_le _ _) (by positivity)).trans_eq ?_
    ring
  · simp only [norm_zero, mul_zero]
    positivity

private noncomputable def placedUnaryDiagonal (a z : ℝ) (i : TopRelativePlacement 0)
    (k : Fin 2 → Momentum) : ℂ :=
  ∑ c : topPlacementChoices i, canonicalUnaryDiagonal a z ((topCanonicalPlacementEquiv 0).symm ⟨i, c⟩) k

private theorem placedUnaryDiagonal_eq (a w z : ℝ) {s : ℕ}
    (ends : Fin (s + 1) → BareEndpoint) (v : ShellTree.Positions 0 ⟨s, ends⟩)
    (p : FreeMomenta 1) :
    placedUnaryDiagonal a z ⟨⟨s, ends⟩, topPlacementEquiv ends v⟩
        (torusConservingMomenta (fun _ => 0) p) =
      (secondUnarySlowWords a ![(bareCoordinate a, 0), (w, z)] ⟨s, ends⟩ 0 v).symbol 0
        (fun _ => 0) (torusConservingMomenta (fun _ => 0) p) := by
  classical
  have hResp := secondUnarySlow_diagonal_placement_eq_response a w z ⟨s, ends⟩ v p
  rw [diagonal_torus_symbol_eq, hResp]
  let L := (diagonalRemainderResponse (p 0)).toMultilinearMap
  change _ = rescaleEven z 0 * (topFastChildWords a ends v).response 0 L
  rw [topFastChild_response_eq_rooted (d := 0) a ends v L
    (diagonalRemainderResponse_permute (p 0)) (diagonalRemainderResponse_translate (p 0))]
  rw [placedUnaryDiagonal, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
  let u : TopCanonicalPlacement 0 := ⟨⟨s, ends⟩, e, c, topPlacementEquiv ends v⟩
  let W := (topContourPlacementDatum ends u.2).1
  change canonicalUnaryDiagonal a z u (torusConservingMomenta (fun _ => 0) p) =
    rescaleEven z 0 * (topPlacedCoefficient a u *
      diagonalRemainderResponse (p 0) (fun i => planeFieldAt (W.val i)))
  rw [diagonalRemainderResponse_point, quadraticRemainderWord_symbol_eq_relative, W.property, sub_zero]
  exact (mul_assoc _ _ _)

/-- The complete tested unary diagonal series has a conserving germ
whose horizontal derivative vanishes at zero. -/
theorem secondUnarySlow_diagonal_germ_of_guards :
    ∃ r > 0, ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ w z : ℝ, let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        (∀ i : Fin 2, 1 + (s i).2 ≠ 0) →
        (∀ i : Fin 2, dressingDefined i.val (s i).2) →
        ∃ R : FreeMomenta 1 → ℂ,
          HasDerivAt (R ∘ horizontal) 0 0 ∧
          HasConservingGerm
            (fun q : Probe 2 2 => ∑' τ : ShellTree 0, torusPairing q (fun k => ∑' v : τ.Positions 0,
              (secondUnarySlowWords a s τ 0 v).symbol 0 q.color k))
            (fun _ => 0) R ∧
          ∀ q : Probe 2 2, q.color = (fun _ => 0) →
            Summable (fun τ : ShellTree 0 => torusPairing q (fun k => ∑' v : τ.Positions 0,
              (secondUnarySlowWords a s τ 0 v).symbol 0 q.color k)) := by
  obtain ⟨r₁, hr₁, H₁⟩ := rootedTopWick_norm_summable_allDegrees
  obtain ⟨r₂, hr₂, H₂⟩ := topRootedDiagonalRemainder_horizontal_hasDerivAt
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a ha w z s hZ hD
  classical
  let endpointCount : Countable BareEndpoint := bareEndpoint_countable
  let treeCount : Countable (ShellTree 0) :=
    show Countable (Σ s : ℕ, Fin (s + 1) → BareEndpoint) from inferInstance
  let placementCount : Countable (TopRelativePlacement 0) :=
    show Countable (Σ τ : ShellTree 0, Fin τ.1 → Position) from inferInstance
  let C := canonicalUnaryDiagonal a z
  let F := placedUnaryDiagonal a z
  let A (k : Fin 2 → Momentum) := ∑' i, F i k
  let E := topCanonicalPlacementEquiv 0
  let M (u : TopCanonicalPlacement 0) := (4 * ‖rescaleEven z 0‖) *
    ‖rootedTopWeight (topContourPlacementDatum u.1.2 u.2).1 * topPlacedCoefficient a u‖
  let B (i : TopRelativePlacement 0) := ∑ c : topPlacementChoices i, M (E.symm ⟨i, c⟩)
  have hM : Summable M := (topPlacedCoefficient_weighted_norm_summable
    (H₁ a (ha.trans (min_le_left _ _)) 0)).mul_left _
  have hB : Summable B := by
    apply (hM.comp_injective E.symm.injective).sigma.congr
    intro i
    exact tsum_fintype _
  have hF (i) : Continuous (F i) :=
    continuous_finsetSum _ fun c _ => continuous_canonicalUnaryDiagonal a z (E.symm ⟨i, c⟩)
  have hb (i k) : ‖F i k‖ ≤ B i :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ =>
      norm_canonicalUnaryDiagonal_le a z (E.symm ⟨i, c⟩) k)
  have hDeriv : HasDerivAt (A ∘ conservingMomenta ∘ horizontal) 0 0 := by
    refine (H₂ a (ha.trans (min_le_right _ _)) z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    let k := conservingMomenta (horizontal t)
    have hs : Summable (fun u => C u k) :=
      hM.of_norm_bounded fun u => norm_canonicalUnaryDiagonal_le a z u k
    have hv := ((E.symm.hasSum_iff.mpr hs.hasSum).sigma fun i =>
      (hasSum_fintype (fun c : topPlacementChoices i => C (E.symm ⟨i, c⟩) k))).tsum_eq
    exact hv
  have hSum (q : Probe 2 2) (hq : q.color = (fun _ => 0)) :
      HasSum (fun τ : ShellTree 0 => torusPairing q (fun k => ∑' v : τ.Positions 0,
        (secondUnarySlowWords a s τ 0 v).symbol 0 q.color k)) (torusPairing q A) := by
    have hT := torusPairing_hasSum_of_norm_bound q F hF hB hb
    refine (hT.sigma fun τ => (hT.summable.sigma_factor τ).hasSum).congr_fun ?_
    rintro ⟨n, ends⟩
    let τ : ShellTree 0 := ⟨n, ends⟩
    have hmass : Summable (fun v : τ.Positions 0 =>
        (secondUnarySlowWords a s τ 0 v).symbolMass 0) :=
      (secondTree_summable_symbolMass_parts a s hZ hD (Sum.inl τ) 0).1
    let count : Countable (τ.Positions 0) := τ.countable_positions 0
    have hSlow := treeWords_hasSum_torusPairing_of_symbolMass (secondUnarySlowWords a s τ 0) q hmass
    refine hSlow.tsum_eq.symm.trans ((tsum_congr fun v => ?_).trans
      ((topPlacementEquiv ends).tsum_eq (fun t => torusPairing q (F ⟨τ, t⟩))))
    symm
    unfold torusPairing
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with p
    dsimp only
    exact congrArg (fun x : ℂ => x * ∏ i, (q.packet i).density (torusConservingMomenta q.color p i))
      (by rw [hq]; exact placedUnaryDiagonal_eq a w z ends v p)
  refine ⟨A ∘ conservingMomenta, hDeriv, ?_, fun q hq => (hSum q hq).summable⟩
  exact hasConservingGerm_torusPairing_of_color sum_fermiPoint_diagonal
    (continuous_tsum hF hB hb) (fun q hq => (hSum q hq).tsum_eq)

end TiltedIsing.Impl.Reference.GMT17Printed
