-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryClassSums

/-! # The ordered leaf of the grouped table under charge exchange

If the rows of the flipped and alternated vertex table `X` and of the alternated table `B` agree up
to `(-1)^n` on every shape with retained legs `γ`, then the ordered leaves of the grouped tables
satisfy `leaf VX γ = (-1)^n * leaf VB (flip γ)`. The proof regroups both leaves into row sums
(`routeB_orderedSeedLeaf_hasSum_rows`), removes the local alternation (`routeB_legRows_sum_alternated`),
and exchanges the charges (`routeB_rows_classExchange`). -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

theorem routeBJetZero_permuteLegFields {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out) (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    RouteBJetZero s ↔ RouteBJetZero (s.permuteLegFields π) := by
  constructor
  · intro h v l
    exact h v ((π v).symm l)
  · intro h v l
    have h1 := h v (π v l)
    change (s.legs v ((π v).symm (π v l))).2 = _ at h1
    rwa [Equiv.symm_apply_apply] at h1

theorem routeB_keyedRows_alternated
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {f n : ℕ} (γ : Fin f → Bool × Bool) (k : RouteBShapeKey n)
    (κ : Fin f ⊕ Fin n → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (Z : SelectedPlaneWords) (col : Fin n → Fin 3) :
    ∑' c : RouteBKeyedFibre n γ k, ∑ σ, routeBFieldProfileJetRow D g j c.1 κ
        (routeBReceiverAlternated (routeBFlipWords Z)) col σ =
      ∑' c : RouteBKeyedFibre n γ k, ∑ σ, routeBFieldProfileJetRow D g j c.1 κ Z col σ :=
  routeB_legRows_sum_alternated D g j hz RouteBJetZero
    (fun s π => routeBJetZero_permuteLegFields s π) k κ hκ Z col

/-- The ordered leaf of the grouped table under charge exchange. -/
theorem routeB_leaf_eq_of_rowComparison
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (X B VX VB : SelectedPlaneWords)
    (hX : RouteBGroupedLeafTable D g j M X VX) (hB : RouteBGroupedLeafTable D g j M B VB)
    {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : n ≤ M) (γ : Fin f → Bool × Bool)
    (col : Fin n → Fin 3) (κ : Fin f ⊕ Fin n → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (hRow : ∀ (s : SelectedPlaneShape (m := n) (routeBJetLegs γ fun _ => JetMultiIndex.zero))
      (σ : Equiv.Perm (Fin s.q)),
      routeBFieldProfileJetRow D g j s κ (routeBReceiverAlternated (routeBFlipWords X)) col σ =
        (-1 : ℂ)^n * routeBFieldProfileJetRow D g j s κ (routeBReceiverAlternated B) col σ) :
    routeBOrderedSeedLeaf D VX col γ κ =
      (-1 : ℂ)^n * routeBOrderedSeedLeaf D VB col (routeBFlipColours γ) κ := by
  classical
  have hXsum := routeB_orderedSeedLeaf_hasSum_rows D g j M X VX hX hf he hn γ col κ hκ
  have hBsum := routeB_orderedSeedLeaf_hasSum_rows D g j M B VB hB hf he hn
    (routeBFlipColours γ) col κ hκ
  have hBsum' : HasSum (fun c : RouteBJetlessShape n γ =>
      ∑ σ : Equiv.Perm (Fin c.1.q), routeBFieldProfileJetRow D g j c.1 κ (routeBFlipWords B) col σ)
      (routeBRowArea D * routeBOrderedSeedLeaf D VB col (routeBFlipColours γ) κ) := by
    have h := ((routeBClassExchangeEquiv n γ).hasSum_iff).2 hBsum
    convert h using 1
    funext c
    exact (routeB_rows_classExchange D g j γ κ hκ B col c).symm
  have hXk := routeB_class_hasSum_keyed γ
    (fun s => ∑ σ : Equiv.Perm (Fin s.q), routeBFieldProfileJetRow D g j s κ X col σ) hXsum
  have hBk := routeB_class_hasSum_keyed γ
    (fun s => ∑ σ : Equiv.Perm (Fin s.q),
      routeBFieldProfileJetRow D g j s κ (routeBFlipWords B) col σ) hBsum'
  have hAltB : routeBReceiverAlternated (routeBFlipWords (routeBFlipWords B)) =
      routeBReceiverAlternated B := by rw [routeBFlipWords_flipWords]
  have hKey (k : RouteBShapeKey n) :
      ∑' c : RouteBKeyedFibre n γ k, ∑ σ : Equiv.Perm (Fin c.1.q),
        routeBFieldProfileJetRow D g j c.1 κ X col σ =
      (-1 : ℂ)^n * ∑' c : RouteBKeyedFibre n γ k, ∑ σ : Equiv.Perm (Fin c.1.q),
        routeBFieldProfileJetRow D g j c.1 κ (routeBFlipWords B) col σ := by
    rw [← routeB_keyedRows_alternated D g j hz γ k κ hκ X col,
      ← routeB_keyedRows_alternated D g j hz γ k κ hκ (routeBFlipWords B) col, hAltB,
      ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => hRow c.1 σ
  have hXk' : HasSum (fun k : RouteBShapeKey n => (-1 : ℂ)^n * ∑' c : RouteBKeyedFibre n γ k,
      ∑ σ : Equiv.Perm (Fin c.1.q),
        routeBFieldProfileJetRow D g j c.1 κ (routeBFlipWords B) col σ)
      (routeBRowArea D * routeBOrderedSeedLeaf D VX col γ κ) := by
    convert hXk using 1
    funext k
    exact (hKey k).symm
  have hEq := hXk'.unique (hBk.mul_left ((-1 : ℂ)^n))
  have hArea : routeBRowArea D ≠ 0 := by
    unfold routeBRowArea
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (packet7InitialRadius_half_pos D).ne')
  apply mul_left_cancel₀ hArea
  rw [hEq]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
