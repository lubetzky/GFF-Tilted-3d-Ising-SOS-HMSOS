-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCanonicalSeed
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftReadout
import all TiltedIsing.Impl.RG.UVPositiveFieldCoefficientLimit
import all TiltedIsing.Impl.Reference.C3WardOrdinaryUniformCutoff
import all TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
import all TiltedIsing.Impl.Reference.GMT20UVProjectedLog

/-! # Cutoff convergence of the ordinary seed at its physical period -/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private theorem seedPair_order_zero (w : Window) (n : ℤ × ℤ)
    (hn : n ∈ irModes (packet7InitialRadius w.D) w.L) :
    let a := irEquiv (packet7InitialRadius w.D) w.L (⟨n, hn⟩, 1)
    seedCoeff w w.L 0 {phiIdx a false, phiIdx a true} = 0 := by
  intro a
  have hWrap (o : Slots 2 0) :
      referenceUV_wrappedCoefficientReanchor w.L o (0 : VM 2 0) = 0 := by
    simp [referenceUV_wrappedCoefficientReanchor]
  have hL (β : Fin 2 → Bool × Bool) :
      (lift w 0 (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane = 0 := by
    unfold lift
    simp only [ordered_no_vertices, hWrap,
      treeLift, VectorMeasure.withDensity_zero_vectorMeasure, VectorMeasure.map_zero, Finset.sum_const_zero,
      smul_zero, referenceUV_symmetrizeCoefficient]
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr w.pos.ne'))
  rw [seedCoeff_pair_of_finite w w.pos 0 n hn (fun β => by rw [hL, VectorMeasure.variation_zero]; infer_instance), mul_zero]
  simp only [hL, packet7C3UVQuadraticTest, VectorMeasure.map_zero, twoPointFourier,
    VectorMeasure.integral_zero_vectorMeasure, neg_zero, ite_self, Finset.sum_const_zero]

private theorem seedPair_succ_eq_wardOrder (w : Window) (g : ℝ) (r : ℕ)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hcut : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top M n)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) w.L)
    (hSide : 1 ≤ packet7InitialRadius w.D / 2 * w.L) :
    let a := irEquiv (packet7InitialRadius w.D) w.L (⟨n, hn⟩, 1)
    let S := ({phiIdx a false, phiIdx a true} : Finset _)
    (g : ℂ)^(r+1) * seedCoeff w w.L (r+1) S =
      packet7C3WardUVOrder w.D (g : ℂ) w.L w.M (r+1) Fin.elim0 Fin.elim0 S := by
  intro a S
  have hS : S.Nonempty := ⟨phiIdx a false, Finset.mem_insert_self ..⟩
  rw [finiteWindow_seedCoeff_eq_canonicalTaylor w (Nat.succ_pos r)
    k hk top M hM hcut hN htop n hn hSide,
    ← wardOrder_eq_taylor_of_nonempty w.D w.pos w.M hN (r+1) hS,
    ← wardOrdinaryOrder_eq_emptyWord, ← wardOrdinaryOrder_eq_emptyWord,
    ← wardOrdinaryOrder_mul, mul_one]

private theorem ordinaryPair_eq_tsum (w : Window) (g : ℝ) (n : ℤ × ℤ)
    (hn : n ∈ irModes (packet7InitialRadius w.D) w.L) :
    let a := irEquiv (packet7InitialRadius w.D) w.L (⟨n, hn⟩, 1)
    let S := ({phiIdx a false, phiIdx a true} : Finset _)
    Summable (fun r : ℕ => (g : ℂ)^(r+1) * seedCoeff w w.L (r+1) S) →
    (basis _).coord S (ordinary w g 0 w.L) =
      ∑' r : ℕ, (g : ℂ)^(r+1) * seedCoeff w w.L (r+1) S := by
  intro a S hSum
  let f (Q : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (r : ℕ) :=
    (g : ℂ)^r * seedCoeff w w.L r Q
  have hCoord : (basis _).coord S (ordinary w g 0 w.L) = ∑' r, f S r :=
    coord_sum_scaled_basis (fun Q => ∑' r, f Q r) S
  have hz : f S 0 = 0 := by
    change (g : ℂ)^0 * seedCoeff w w.L 0 S = 0
    rw [show seedCoeff w w.L 0 S = 0 from seedPair_order_zero w n hn, mul_zero]
  have ht : (∑' r, f S r) = f S 0 + ∑' r : ℕ, f S (r+1) := tsum_eq_zero_add' hSum
  rw [hz, zero_add] at ht
  exact hCoord.trans ht

/-- At the physical period, the ordinary quadratic seed converges to the
same signed quadratic coordinate of the native UV restart. The coupling
disc is chosen for a compact set of widths before the period and the mode. -/
theorem finiteWindow_ordinaryPair_tendsto_nativeRestart
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ packet7InitialRadius D / 2 * L →
      ∀ (g : ℝ), ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius D) L),
      let c := packet7InitialRadius D
      let a := irEquiv c L (⟨n, hn⟩, 1)
      let S := ({phiIdx a false, phiIdx a true} : Finset _)
      Tendsto (fun N : ℕ => (basis _).coord S (ordinary ⟨D,L,hL,N⟩ g 0 L))
        atTop (𝓝 ((basis _).coord S (gmt20NativeUVRestart (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian (g : ℂ) L))) := by
  obtain ⟨γ₁, hγ₁, hDom⟩ := packet7C3WardUVOrder_shiftedPositiveSeries_cutoff_on_compact K hK hpos
  obtain ⟨γ₂, hγ₂, hRestart⟩ := packet7C3WardUVRestart_coord_hasSum_orders_on_compact K hK hpos
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro D hWidth L hL hSide g hg n hn c a S
  have hcard : 2 ≤ S.card := (Finset.card_pair (phiIdx_false_lt_true a).ne).ge
  obtain ⟨B, hB, hBound, -⟩ := hDom D hWidth L hL hSide 1 (by omega)
    (Fin.elim0 : Fin 0 → ℤˣ) Fin.elim0 (fun i => Fin.elim0 i) S hcard (g : ℂ)
    (hg.trans_le (min_le_left _ _))
  obtain ⟨b, hb, hbSum⟩ := hRestart D hWidth L hL hSide (g : ℂ)
    (hg.trans_le (min_le_right _ _)) S hcard
  let A (N : ℤ) (r : ℕ) := packet7C3WardUVOrder D (g : ℂ) L N (r+1) Fin.elim0 Fin.elim0 S
  have hABound : ∀ᶠ N : ℤ in atTop, ∀ r, ‖A N r‖ ≤ B r := by
    have hEmpty : (fun i : Fin 0 => packet7C3WardPeriodizedFourier D L (Fin.elim0 i)) =
        (Fin.elim0 : Fin 0 → _) := Subsingleton.elim _ _
    simpa only [A, hEmpty] using hBound
  have hCut := tendsto_natCast_atTop_atTop (R := ℤ)
  have hlim : Tendsto (fun N : ℕ => ∑' r, A N r) atTop (𝓝 (∑' r, b r)) :=
    (tendsto_tsum_of_dominated_convergence hB hb hABound).comp hCut
  have hRadius := hCut.eventually (eventually_initialRadius_le_uvRadius D)
  obtain ⟨_, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  have hEq : ∀ᶠ N : ℕ in atTop, (∑' r, A N r) =
      (basis _).coord S (ordinary ⟨D,L,hL,N⟩ g 0 L) := by
    filter_upwards [hRadius, hCut.eventually hABound, eventually_ge_atTop ((k+2).toNat)]
      with N hN hNB hlarge
    let w : Window := ⟨D,L,hL,N⟩
    let M := ((N : ℤ)-k-1).toNat
    have hcut : (N : ℤ) = (M : ℤ) + k + 1 := by dsimp [M]; omega
    have hM : 1 ≤ M := by omega
    let F (r : ℕ) := (g : ℂ)^r * seedCoeff w L r S
    have hF (r : ℕ) : F (r+1) = A N r :=
      seedPair_succ_eq_wardOrder w g r k hk top M hM hcut hN (htop L hL M) n hn hSide
    have hSumA : Summable (A N) := (hB.of_nonneg_of_le (fun _ => norm_nonneg _) hNB).of_norm
    have hSumF : Summable (fun r => F (r+1)) := hSumA.congr fun r => (hF r).symm
    exact (tsum_congr fun r => (hF r).symm).trans
      (ordinaryPair_eq_tsum w g n hn hSumF).symm
  rw [← hbSum.tsum_eq]
  exact hlim.congr' hEq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
