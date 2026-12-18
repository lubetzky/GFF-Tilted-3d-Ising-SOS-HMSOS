-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryQuarticSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import all TiltedIsing.Impl.Reference.GMT17PrintedTopSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
import Mathlib.Tactic

/-! # Quartic cancellation after the outer unary sum -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private def quarticCarryPlacement : TopRelativePlacement 1 :=
  ⟨GN.bareEndpoint 1 .plaquette, fun i => Fin.elim0 i⟩

private noncomputable def quarticTopPlacementSymbol (a : ℝ) (i : TopRelativePlacement 1)
    (k : Fin 4 → Momentum) : ℂ := by
  classical
  exact (if i = quarticCarryPlacement then bareSymbol a 1 id k else 0) +
    topOrderedPlacementSymbol a i id k

private theorem quarticTopPlacementSymbol_continuous (a : ℝ) (i : TopRelativePlacement 1) :
    Continuous (quarticTopPlacementSymbol a i) := by
  unfold quarticTopPlacementSymbol
  apply Continuous.add _ (continuous_topOrderedPlacementSymbol a i id)
  split_ifs
  · exact continuous_const.mul (continuous_contourSymbol _ _)
  · exact continuous_const

private theorem quarticTopPlacementSymbol_torus (a w : ℝ) {k : ℕ}
    (endpoints : Fin (k + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨k, endpoints⟩)
    (u : FreeMomenta 3) :
    quarticTopPlacementSymbol a ⟨⟨k, endpoints⟩, topPlacementEquiv endpoints p⟩
      (torusConservingMomenta id u) =
      (ShellTree.words a 0 (fun _ => (w, 0)) ⟨k, endpoints⟩ 0 p).symbol 1 id
        (torusConservingMomenta id u) := by
  classical
  rw [top_words_eq_append, TreeWords.symbol_append_eq]
  unfold quarticTopPlacementSymbol
  rw [topOrderedPlacementSymbol_torus]
  congr 1
  · cases k with
    | zero =>
      have he : endpoints = fun _ => endpoints 0 := funext fun i => congrArg endpoints (Fin.eq_zero i)
      rcases h : endpoints 0 with _ | ⟨b, l⟩
      · have hplace : (⟨⟨0, endpoints⟩, topPlacementEquiv endpoints p⟩ : TopRelativePlacement 1) =
            quarticCarryPlacement := by
          apply Sigma.ext
          · exact Sigma.ext rfl (heq_of_eq (he.trans (congrArg (fun e _ => e) h)))
          · change HEq (topPlacementEquiv endpoints p : Fin 0 → Position) (quarticCarryPlacement).2
            exact heq_of_eq (Subsingleton.elim _ _)
        rw [ite_eq_left hplace, ite_eq_left rfl]
        exact (BareEndpoint.words_symbol a .plaquette _ _).symm
      · have hne : (⟨⟨0, endpoints⟩, topPlacementEquiv endpoints p⟩ : TopRelativePlacement 1) ≠
            quarticCarryPlacement := by
          intro hh
          have hh' := congrArg (fun i : TopRelativePlacement 1 => i.1.2 0) hh
          change endpoints 0 = BareEndpoint.plaquette at hh'
          rw [h] at hh'
          cases hh'
        rw [ite_eq_right hne, ite_eq_left rfl]
        exact (BareEndpoint.words_symbol_other_degree a _ (by simp [BareEndpoint.degree]) _ _).symm
    | succ k =>
      rw [ite_eq_right (fun h => Nat.succ_ne_zero k (congrArg (fun i : TopRelativePlacement 1 => i.1.1) h)),
        ite_eq_right (Nat.succ_ne_zero k)]
      rfl
  · rw [contractFastWords_symbol_top]
    rfl

private theorem quarticTopPlacementSymbol_has_bound {a : ℝ}
    (h : Summable (fun i : Σ s, RootedTopWord 1 × PlaneWickDatum (s + 1) 1 =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖)) :
    ∃ B : TopRelativePlacement 1 → ℝ, Summable B ∧
      ∀ i k, ‖quarticTopPlacementSymbol a i k‖ ≤ B i := by
  classical
  let C : ℝ := ‖BareEndpoint.plaquette.activity a‖ *
    (Nat.factorial 4 * ∏ i : Fin 4, fieldMass (bareFieldAt (BareEndpoint.plaquette.sites i)))
  let b (i : TopRelativePlacement 1) : ℝ := if i = quarticCarryPlacement then C else 0
  refine ⟨fun i => b i + topOrderedPlacementBound a i,
    (hasSum_single quarticCarryPlacement (f := b) (fun i hi => ite_eq_right hi)).summable.add
      (topOrderedPlacementBound_summable h), ?_⟩
  intro i k
  unfold quarticTopPlacementSymbol
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_topOrderedPlacementSymbol_le a i id k))
  by_cases hi : i = quarticCarryPlacement
  · rw [ite_eq_left hi, show b i = C by simp [b, hi]]
    change ‖BareEndpoint.plaquette.activity a * contourSymbol BareEndpoint.plaquette.sites id k‖ ≤ _
    rw [norm_mul, ← show wordSymbol (fun i : Fin 4 => bareFieldAt (BareEndpoint.plaquette.sites i)) id k =
      contourSymbol BareEndpoint.plaquette.sites id k by
        unfold wordSymbol contourSymbol
        simp only [fieldSymbol_bareFieldAt]
        rfl]
    exact mul_le_mul_of_nonneg_left (norm_wordSymbol_le _ _ _) (norm_nonneg _)
  · simp [hi, b]

/-- On the same small bare interval as the top placement bounds, the entire
all-slow unary quartic sum has a conserving germ that is zero at the origin.
The branch with a nonempty fast complement is excluded from this sum. -/
theorem secondUnarySlow_quartic_germ_of_guards :
    ∃ r > 0, ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ w₁ z₁ : ℝ,
        (∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w₁, z₁)] i).2 ≠ 0) →
        (∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w₁, z₁)] i).2) →
        ∃ R : FreeMomenta 3 → ℂ,
        R 0 = 0 ∧
        HasConservingGerm
          (fun q : Probe 2 4 => ∑' τ : ShellTree 0,
            torusPairing q (fun k => ∑' p : τ.Positions 0,
              (secondUnarySlowWords a ![(bareCoordinate a, 0), (w₁, z₁)] τ 0 p).symbol 1 q.color k))
          id R ∧
        ∀ q : Probe 2 4, q.color = id →
          Summable (fun τ : ShellTree 0 => torusPairing q (fun k => ∑' p : τ.Positions 0,
            (secondUnarySlowWords a ![(bareCoordinate a, 0), (w₁, z₁)] τ 0 p).symbol 1 q.color k)) := by
  obtain ⟨r, hr, H⟩ := rootedTopWick_norm_summable_allDegrees
  refine ⟨r, hr, fun a ha w z hZ hD => ?_⟩
  let S : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  let F (i : TopRelativePlacement 1) (k : Fin 4 → Momentum) :=
    rescaleEven z 1 * (quarticTopPlacementSymbol a i k - quarticTopPlacementSymbol a i 0)
  let A (k : Fin 4 → Momentum) := ∑' i, F i k
  obtain ⟨B, hB, hFB⟩ := quarticTopPlacementSymbol_has_bound (H a ha 1)
  let M (i : TopRelativePlacement 1) := (2 * ‖rescaleEven z 1‖) * B i
  have hM := hB.mul_left (2 * ‖rescaleEven z 1‖)
  have hcont (i) : Continuous (F i) :=
    ((quarticTopPlacementSymbol_continuous a i).sub continuous_const).const_mul _
  have hb (i) (k) : ‖F i k‖ ≤ M i := by
    dsimp only [F]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hFB i k) (hFB i 0))) (norm_nonneg _)).trans_eq ?_
    unfold M
    ring
  have hSum (q : Probe 2 4) (hq : q.color = id) :
      HasSum (fun τ : ShellTree 0 => torusPairing q (fun k => ∑' p : τ.Positions 0,
        (secondUnarySlowWords a S τ 0 p).symbol 1 q.color k)) (torusPairing q A) := by
    let endpointCount : Countable BareEndpoint := bareEndpoint_countable
    let treeCount : Countable (ShellTree 0) :=
      show Countable (Σ s : ℕ, Fin (s + 1) → BareEndpoint) from inferInstance
    let placementCount : Countable (TopRelativePlacement 1) :=
      show Countable (Σ τ : ShellTree 0, Fin τ.1 → Position) from inferInstance
    have hT := torusPairing_hasSum_of_norm_bound q F hcont hM hb
    have hTest (τ : ShellTree 0) :
        (∑' t : Fin τ.1 → Position, torusPairing q (F ⟨τ, t⟩)) =
          torusPairing q (fun k => ∑' p : τ.Positions 0,
            (secondUnarySlowWords a S τ 0 p).symbol 1 q.color k) := by
      rcases τ with ⟨s, endpoints⟩
      let τ : ShellTree 0 := ⟨s, endpoints⟩
      let E := topPlacementEquiv endpoints
      let P (p : τ.Positions 0) := secondUnarySlowWords a S τ 0 p
      have hp (p : τ.Positions 0) (u : FreeMomenta 3) :
          F ⟨τ, E p⟩ (torusConservingMomenta q.color u) =
            (P p).symbol 1 q.color (torusConservingMomenta q.color u) := by
        rw [hq]
        have hcentral : conservingMomenta (0 : FreeMomenta 3) 0 ∈ centralCell := by
          rw [conservingMomenta_zero, Pi.zero_apply]
          exact mem_of_mem_nhds centralCell_mem_nhds_zero
        have h0 := (torusConservingMomenta_eq_of_mem (color := (id : Fin 4 → Fin 4))
          (m := (1, 1)) sum_fermiPoint_quartic hcentral).trans (conservingMomenta_zero 3)
        have hzero := quarticTopPlacementSymbol_torus a (bareCoordinate a) endpoints p 0
        rw [h0] at hzero
        have hHist : S ∘ Fin.castSucc = fun _ => (bareCoordinate a, 0) := by
          funext i
          fin_cases i
          rfl
        have hPrep := secondUnarySlowWords_quartic_symbol_torus a S τ 0 p u
        dsimp only at hPrep
        rw [hHist] at hPrep
        change rescaleEven z 1 *
          (quarticTopPlacementSymbol a ⟨⟨s, endpoints⟩, topPlacementEquiv endpoints p⟩
            (torusConservingMomenta id u) -
            quarticTopPlacementSymbol a ⟨⟨s, endpoints⟩, topPlacementEquiv endpoints p⟩ 0) =
          _
        rw [quarticTopPlacementSymbol_torus a (bareCoordinate a) endpoints p u, hzero]
        exact hPrep.symm
      let count : Countable (τ.Positions 0) := τ.countable_positions 0
      have hmass : Summable (fun p : τ.Positions 0 => (P p).symbolMass 1) :=
        (secondTree_summable_symbolMass_parts a S hZ hD (Sum.inl τ) 1).1
      have hSlow := treeWords_hasSum_torusPairing_of_symbolMass P q hmass
      let v := fun p : τ.Positions 0 => torusPairing q ((P p).symbol 1 q.color)
      have hpair (p : τ.Positions 0) : torusPairing q (F ⟨τ, E p⟩) = v p := by
        unfold torusPairing v
        congr 1
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with u
        exact congrArg (fun v => v * ∏ i,
          (q.packet i).density (torusConservingMomenta q.color u i)) (hp p u)
      calc
        _ = ∑' p : τ.Positions 0, torusPairing q (F ⟨τ, E p⟩) :=
          (E.tsum_eq (fun t => torusPairing q (F ⟨τ, t⟩))).symm
        _ = ∑' p : τ.Positions 0, v p := tsum_congr hpair
        _ = _ := hSlow.tsum_eq
    exact (hT.sigma fun τ => (hT.summable.sigma_factor τ).hasSum).congr_fun fun t => (hTest t).symm
  refine ⟨A ∘ conservingMomenta, by simp [A, F, conservingMomenta_zero], ?_, ?_⟩
  · exact hasConservingGerm_torusPairing_of_color (m := (1, 1)) sum_fermiPoint_quartic
      (continuous_tsum hcont hM hb) (fun q hq => (hSum q hq).tsum_eq)
  · exact fun q hq => (hSum q hq).summable

end TiltedIsing.Impl.Reference.GMT17Printed
