-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import all TiltedIsing.Impl.Reference.GMT20UVKineticPlanarSeries
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Kinetic mesh of the actual finite-window seed -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- The scale-zero ordinary jet on the auxiliary period is the signed
four-mode mesh of the lifted quadratic coefficients, summed over bare orders. -/
theorem finiteWindowSeed_gradTwo_eq_sum_liftedMesh_of_pairSums (w : Window) (g : ℝ)
    {B : ℝ} (hB : 0 < B)
    (hmode : ∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius w.D) B)
    (hfinite : ∀ r (β : Fin 2 → Bool × Bool),
      IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation)
    (hsum : ∀ (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) B),
      let a := irEquiv (packet7InitialRadius w.D) B (⟨n, hn⟩, (1 : ℤˣ))
      Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r {phiIdx a false, phiIdx a true})) :
    let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
    ((finiteLocalValues (packet7InitialRadius w.D) B (ordinary w g 0 B)).grad 1).2 =
      - ∑' r : ℕ, (g : ℂ)^r * ∑ β : Fin 2 → Bool × Bool,
        if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
            (β 0 = (true, false) ∧ β 1 = (true, true)) then
          twoPointFourierMeshTwo B
            ((lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map d)
        else 0 := by
  classical
  intro d
  let c := packet7InitialRadius w.D
  let F (n : ℤ × ℤ) (r : ℕ) :=
    (g : ℂ)^r * ∑ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest
      (adaptedMode B n) β (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane
  have hFourier (n : ℤ × ℤ) (hn : n ∈ irModes c B) :
      Summable (F n) ∧ twoPointKernel c B (ordinary w g 0 B) n 1 = - ∑' r, F n r := by
    let a := irEquiv c B (⟨n, hn⟩, (1 : ℤˣ))
    let S : Finset (Fin (4 * irDim c B)) := {phiIdx a false, phiIdx a true}
    have hcoord : (basis _).repr (ordinary w g 0 B) S =
        ∑' r, (g : ℂ)^r * seedCoeff w B r S := by
      simp [ordinary, seed, Module.Basis.repr_self, Finsupp.single_apply]
    have hop (r : ℕ) : (B : ℂ)^2 * ((g : ℂ)^r * seedCoeff w B r S) = F n r := by
      rw [mul_left_comm]
      exact congrArg ((g : ℂ)^r * ·) (seedCoeff_pair_of_finite w hB r n hn (hfinite r))
    have hS := hsum n hn
    refine ⟨(hS.mul_left ((B : ℂ)^2)).congr hop, ?_⟩
    unfold twoPointKernel pairCoeff
    rw [dite_eq_left hn]
    change (B : ℂ)^2 * -(basis _).repr (ordinary w g 0 B) S = _
    rw [hcoord, mul_neg, ← hS.tsum_mul_left]
    exact congrArg Neg.neg (tsum_congr hop)
  obtain ⟨s₀, e₀⟩ := hFourier (0,0) (hmode _ (by simp))
  obtain ⟨s₁, e₁⟩ := hFourier (0,-1) (hmode _ (by simp))
  obtain ⟨s₂, e₂⟩ := hFourier (-1,0) (hmode _ (by simp))
  obtain ⟨s₃, e₃⟩ := hFourier (-1,-1) (hmode _ (by simp))
  change ((B : ℂ) / (4 * Real.pi)) *
    (twoPointKernel c B (ordinary w g 0 B) (0,0) 1 -
      twoPointKernel c B (ordinary w g 0 B) (0,-1) 1 +
      twoPointKernel c B (ordinary w g 0 B) (-1,0) 1 -
      twoPointKernel c B (ordinary w g 0 B) (-1,-1) 1) = _
  rw [e₀, e₁, e₂, e₃]
  rw [show -(∑' r, F (0,0) r) - -(∑' r, F (0,-1) r) +
      -(∑' r, F (-1,0) r) - -(∑' r, F (-1,-1) r) =
    -((∑' r, F (0,0) r) - (∑' r, F (0,-1) r) +
      (∑' r, F (-1,0) r) - (∑' r, F (-1,-1) r)) by abel]
  rw [mul_neg, ← s₀.tsum_sub s₁, ← (s₀.sub s₁).tsum_add s₂,
    ← ((s₀.sub s₁).add s₂).tsum_sub s₃,
    ← (((s₀.sub s₁).add s₂).sub s₃).tsum_mul_left]
  congr 1
  apply tsum_congr
  intro r
  simp only [Pi.sub_apply, Pi.add_apply, F, ← mul_sub, ← mul_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [mul_left_comm, Finset.mul_sum]
  exact congrArg ((g : ℂ)^r * ·)
    (Finset.sum_congr rfl fun β _ =>
      packet7C3UVQuadraticTest_fourMode B β
        (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane)

/-- The scale-zero ordinary jet on the auxiliary period is the signed
four-mode mesh of the lifted quadratic coefficients, summed over bare orders. -/
theorem finiteWindowSeed_gradTwo_eq_sum_liftedMesh (w : Window) (g : ℝ)
    {B : ℝ} (hB : 0 < B)
    (hmode : ∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius w.D) B)
    (hfinite : ∀ r (β : Fin 2 → Bool × Bool),
      IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation)
    (hsum : ∀ S, Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r S)) :
    let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
    ((finiteLocalValues (packet7InitialRadius w.D) B (ordinary w g 0 B)).grad 1).2 =
      - ∑' r : ℕ, (g : ℂ)^r * ∑ β : Fin 2 → Bool × Bool,
        if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
            (β 0 = (true, false) ∧ β 1 = (true, true)) then
          twoPointFourierMeshTwo B
            ((lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map d)
        else 0 := by
  exact finiteWindowSeed_gradTwo_eq_sum_liftedMesh_of_pairSums w g hB hmode hfinite
    (fun _ _ => hsum _)

/-- The scale-zero ratio of a fixed physical window is the signed moment
of that window's lifted quadratic orders when their auxiliary meshes
are summed on a common second-moment budget. -/
theorem finiteWindowSeed_zAt_zero_eq_of_pairSums_and_displacementMass
    (w : Window) (g : ℝ) (M : ℕ → ℝ)
    (hM : ∀ r, 0 ≤ M r) (hSum : Summable (fun r => ‖(g : ℂ)‖^r * M r))
    (hseed : ∀ᶠ B : ℝ in atTop,
      ∀ (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) B),
        let a := irEquiv (packet7InitialRadius w.D) B (⟨n, hn⟩, (1 : ℤˣ))
        Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r {phiIdx a false, phiIdx a true}))
    (hfinite : ∀ r (β : Fin 2 → Bool × Bool),
      IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation)
    (hmass : ∀ r (β : Fin 2 → Bool × Bool),
      let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
        (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal (M r)) :
    let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
    zAt w g 0 = (∑' r : ℕ, (g : ℂ)^r * ∑ β : Fin 2 → Bool × Bool,
        if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
            (β 0 = (true, false) ∧ β 1 = (true, true)) then
          twoPointFourierFirstMomentTwo
            ((lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map d)
        else 0) / ((packet7C3Parameters w.D).sqrtDisc : ℂ) := by
  classical
  intro d
  let c := packet7InitialRadius w.D
  let μ (r : ℕ) (β : Fin 2 → Bool × Bool) :=
    (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map d
  let keep (β : Fin 2 → Bool × Bool) :=
    (β 0 = (true, true) ∧ β 1 = (true, false)) ∨ (β 0 = (true, false) ∧ β 1 = (true, true))
  let J (r : ℕ) := (g : ℂ)^r * ∑ β, if keep β then twoPointFourierFirstMomentTwo (μ r β) else 0
  let F (B : ℝ) (r : ℕ) :=
    (g : ℂ)^r * ∑ β, if keep β then twoPointFourierMeshTwo B (μ r β) else 0
  have hfin (r : ℕ) (β : Fin 2 → Bool × Bool) : IsFiniteMeasure (μ r β).variation := by
    have h := hmass r β
    exact ⟨(show (μ r β).variation Set.univ ≤ _ from by
      rw [← lintegral_one]
      exact (lintegral_mono fun _ => le_self_add).trans h).trans_lt ENNReal.ofReal_lt_top⟩
  have hW (r : ℕ) (β : Fin 2 → Bool × Bool) :=
    wardKinetic_weight_bound (μ r β) (hM r) (hmass r β)
  have hLimit (r : ℕ) : Tendsto (fun B => F B r) atTop (𝓝 (J r)) := by
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro β _
    by_cases h : keep β
    · simp only [if_pos h]
      letI := hfin r β
      exact twoPointFourierMeshTwo_tendsto_firstMoment (μ r β)
        (wardKinetic_second_moment (μ r β) (hM r) (hmass r β)).1
    · simp only [if_neg h]
      exact tendsto_const_nhds
  have hDom : ∀ᶠ B : ℝ in atTop, ∀ r, ‖F B r‖ ≤
      (Fintype.card (Fin 2 → Bool × Bool) : ℝ) * (‖(g : ℂ)‖^r * M r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB r
    rw [show F B r = (g : ℂ)^r * _ from rfl, norm_mul, norm_pow]
    have hβ (β : Fin 2 → Bool × Bool) :
        ‖if keep β then twoPointFourierMeshTwo B (μ r β) else 0‖ ≤ M r := by
      split_ifs
      · letI := hfin r β
        exact (norm_mesh_le (μ r β) (hW r β).1 hB).trans (hW r β).2
      · simpa only [norm_zero] using hM r
    have hs : ‖∑ β, if keep β then twoPointFourierMeshTwo B (μ r β) else 0‖ ≤
        (Fintype.card (Fin 2 → Bool × Bool) : ℝ) * M r := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => hβ β).trans_eq ?_)
      simp [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  have hSeries := tendsto_tsum_of_dominated_convergence
    (hSum.mul_left (Fintype.card (Fin 2 → Bool × Bool) : ℝ)) hLimit hDom
  let N : Finset (ℤ × ℤ) := {(0, 0), (0, -1), (-1, 0), (-1, -1)}
  have hModes : ∀ᶠ B : ℝ in atTop, ∀ n ∈ N, n ∈ irModes c B :=
    (N.eventually_all).mpr fun n _ =>
      wardKinetic_mode_eventually c (by dsimp only [c]; linarith [TiltedIsing.Impl.Reference.Packet7R1.packet7InitialRadius_half_pos w.D]) n
  have hj : Tendsto (fun B => ((finiteLocalValues c B (ordinary w g 0 B)).grad 1).2)
      atTop (𝓝 (-∑' r, J r)) := by
    refine hSeries.neg.congr' ?_
    filter_upwards [hModes, hseed, eventually_gt_atTop (0 : ℝ)] with B hmode hb hB
    exact (finiteWindowSeed_gradTwo_eq_sum_liftedMesh_of_pairSums w g hB hmode hfinite hb).symm
  unfold zAt localAt scalarRatio limitLocalValues
  change -(limUnder atTop (fun B => ((finiteLocalValues c B (ordinary w g 0 B)).grad 1).2)) /
    ((packet7C3Parameters w.D).sqrtDisc : ℂ) =
      (∑' r, J r) / ((packet7C3Parameters w.D).sqrtDisc : ℂ)
  rw [hj.limUnder_eq, neg_neg]

/-- The scale-zero ratio of a fixed physical window is the signed moment
of that window's lifted quadratic orders when their auxiliary meshes
are summed on a common second-moment budget. -/
theorem finiteWindowSeed_zAt_zero_eq_of_displacementMass
    (w : Window) (g : ℝ) (M : ℕ → ℝ)
    (hM : ∀ r, 0 ≤ M r) (hSum : Summable (fun r => ‖(g : ℂ)‖^r * M r))
    (hseed : ∀ᶠ B : ℝ in atTop, ∀ S,
      Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r S))
    (hfinite : ∀ r (β : Fin 2 → Bool × Bool),
      IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation)
    (hmass : ∀ r (β : Fin 2 → Bool × Bool),
      let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
        (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal (M r)) :
    let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
    zAt w g 0 = (∑' r : ℕ, (g : ℂ)^r * ∑ β : Fin 2 → Bool × Bool,
        if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
            (β 0 = (true, false) ∧ β 1 = (true, true)) then
          twoPointFourierFirstMomentTwo
            ((lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map d)
        else 0) / ((packet7C3Parameters w.D).sqrtDisc : ℂ) := by
  exact finiteWindowSeed_zAt_zero_eq_of_pairSums_and_displacementMass w g M hM hSum
    (hseed.mono fun _ h _ _ => h _) hfinite hmass

/-- Only the actual tested pair coordinates of the auxiliary seed enter
the kinetic stencil. Their coupling series are absolutely summable from
the common quadratic moment budget. -/
theorem finiteWindowSeed_pairSummable_of_displacementMass
    (w : Window) (g : ℝ) (M : ℕ → ℝ)
    (hM : ∀ r, 0 ≤ M r) (hSum : Summable (fun r => ‖(g : ℂ)‖^r * M r))
    (hfinite : ∀ r (β : Fin 2 → Bool × Bool),
      IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation)
    (hmass : ∀ r (β : Fin 2 → Bool × Bool),
      let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
        (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal (M r))
    {B : ℝ} (hB : 0 < B) (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) B) :
    let a := irEquiv (packet7InitialRadius w.D) B (⟨n, hn⟩, (1 : ℤˣ))
    Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r {phiIdx a false, phiIdx a true}) := by
  intro a
  let F (r : ℕ) :=
    (g : ℂ)^r * ∑ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest (adaptedMode B n) β
      (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane
  have htest (r β) :
      ‖packet7C3UVQuadraticTest (adaptedMode B n) β
        (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane‖ ≤ M r := by
    let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
      (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
    have hW := wardKinetic_weight_bound μ (hM r) (hmass r β)
    unfold packet7C3UVQuadraticTest
    split_ifs
    · exact (norm_fourier_le μ hW.1 _).trans hW.2
    · rw [norm_neg]
      exact (norm_fourier_le μ hW.1 _).trans hW.2
    · simpa only [norm_zero] using hM r
  have hF : Summable F := by
    apply Summable.of_norm
    refine (hSum.mul_left (Fintype.card (Fin 2 → Bool × Bool) : ℝ)).of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_
    intro r
    unfold F
    rw [norm_mul, norm_pow]
    let T (β : Fin 2 → Bool × Bool) := packet7C3UVQuadraticTest (adaptedMode B n) β
      (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane
    have h : ‖∑ β, T β‖ ≤ (Fintype.card (Fin 2 → Bool × Bool) : ℝ) * M r := by
      refine (norm_sum_le Finset.univ T).trans ((Finset.sum_le_sum fun β _ => htest r β).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  have hB₀ : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  refine (hF.mul_left (((B : ℂ)^2)⁻¹)).congr fun r => ?_
  have hop : (B : ℂ)^2 * ((g : ℂ)^r * seedCoeff w B r {phiIdx a false, phiIdx a true}) = F r := by
    rw [mul_left_comm]
    exact congrArg ((g : ℂ)^r * ·) (seedCoeff_pair_of_finite w hB r n hn (hfinite r))
  rw [← hop, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hB₀), one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
