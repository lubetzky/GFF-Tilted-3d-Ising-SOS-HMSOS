-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedKinetic
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticReadout
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import TiltedIsing.Impl.Reference.C3WardUVKineticMoment
import Mathlib.Tactic

/-! # Physical-period approximation to the scale-zero window ratio -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- The signed physical-period kinetic mesh approximates the auxiliary-period ratio with
an inverse-period error. Both readouts start from the same finite-window lift. -/
theorem finiteWindowSeed_zAt_zero_sub_physicalMesh_le_of_pairSums_and_displacementMass
    (w : Window) (g : ℝ) (hL : 1 ≤ w.L) (M : ℕ → ℝ)
    (hM : ∀ r, 0 ≤ M r) (hSum : Summable (fun r => ‖(g : ℂ)‖^r * M r))
    (hseed : ∀ᶠ B : ℝ in atTop,
      ∀ (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) B),
        let a := irEquiv (packet7InitialRadius w.D) B (⟨n, hn⟩, (1 : ℤˣ))
        Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r {phiIdx a false, phiIdx a true}))
    (hmode : ∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius w.D) w.L)
    (hsumL : ∀ (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) w.L),
      let a := irEquiv (packet7InitialRadius w.D) w.L (⟨n, hn⟩, (1 : ℤˣ))
      Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w w.L r {phiIdx a false, phiIdx a true}))
    (hmass : ∀ r (β : Fin 2 → Bool × Bool),
      let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
        (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal (M r)) :
    let P := packet7C3Parameters w.D
    ‖zAt w g 0 - P.scalarRatio (finiteLocalValues (packet7InitialRadius w.D) w.L
      (ordinary w g 0 w.L))‖ ≤
      ((Fintype.card (Fin 2 → Bool × Bool) : ℝ) * (6 * Real.pi / w.L)) *
        (∑' r, ‖(g : ℂ)‖^r * M r) / ‖(P.sqrtDisc : ℂ)‖ := by
  classical
  intro P
  let μ (r : ℕ) (β : Fin 2 → Bool × Bool) :=
    (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
      (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
  let keep (β : Fin 2 → Bool × Bool) :=
    (β 0 = (true, true) ∧ β 1 = (true, false)) ∨ (β 0 = (true, false) ∧ β 1 = (true, true))
  let F (r : ℕ) := (g : ℂ)^r * ∑ β, if keep β then twoPointFourierMeshTwo w.L (μ r β) else 0
  let J (r : ℕ) := (g : ℂ)^r * ∑ β, if keep β then twoPointFourierFirstMomentTwo (μ r β) else 0
  have hfinite (r β) := quadraticLift_finite w r hL β
  have hμ (r β) : IsFiniteMeasure (μ r β).variation := by
    letI := hfinite r β
    infer_instance
  have hz : zAt w g 0 = (∑' r, J r) / (P.sqrtDisc : ℂ) :=
    finiteWindowSeed_zAt_zero_eq_of_pairSums_and_displacementMass w g M hM hSum hseed hfinite hmass
  have hGrad : ((finiteLocalValues (packet7InitialRadius w.D) w.L
      (ordinary w g 0 w.L)).grad 1).2 = -(∑' r, F r) :=
    finiteWindowSeed_gradTwo_eq_sum_liftedMesh_of_pairSums w g w.pos hmode hfinite hsumL
  let d := 6 * Real.pi / w.L
  let n : ℝ := Fintype.card (Fin 2 → Bool × Bool)
  have hd : 0 ≤ d := div_nonneg (by positivity) w.pos.le
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hF (r : ℕ) : ‖F r‖ ≤ n * (‖(g : ℂ)‖^r * M r) := by
    rw [show F r = (g : ℂ)^r * _ from rfl, norm_mul, norm_pow]
    have hb (β : Fin 2 → Bool × Bool) :
        ‖if keep β then twoPointFourierMeshTwo w.L (μ r β) else 0‖ ≤ M r := by
      split_ifs
      · letI := hμ r β
        have hW := wardKinetic_weight_bound (μ r β) (hM r) (hmass r β)
        exact (norm_mesh_le (μ r β) hW.1 w.pos).trans hW.2
      · simpa only [norm_zero] using hM r
    have hβ : ‖∑ β, if keep β then twoPointFourierMeshTwo w.L (μ r β) else 0‖ ≤ n * M r := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => hb β).trans_eq ?_)
      simp [n, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hβ (by positivity)).trans_eq (by ring)
  have hErr (r : ℕ) : ‖J r - F r‖ ≤ (n*d) * (‖(g : ℂ)‖^r * M r) := by
    rw [show J r - F r = (g : ℂ)^r * (∑ β, if keep β then
        twoPointFourierFirstMomentTwo (μ r β) - twoPointFourierMeshTwo w.L (μ r β) else 0) by
      dsimp only [J, F]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((g : ℂ)^r * ·) (Finset.sum_congr rfl fun β _ => by split_ifs <;> simp),
      norm_mul, norm_pow]
    have hb (β : Fin 2 → Bool × Bool) :
        ‖if keep β then twoPointFourierFirstMomentTwo (μ r β) -
          twoPointFourierMeshTwo w.L (μ r β) else 0‖ ≤ d * M r := by
      split_ifs
      · letI := hμ r β
        obtain ⟨hi, hBound⟩ := wardKinetic_second_moment (μ r β) (hM r) (hmass r β)
        rw [norm_sub_rev]
        exact (norm_twoPointFourierMeshTwo_sub_firstMoment_le (μ r β) hi w.pos).trans
          (mul_le_mul_of_nonneg_left hBound hd)
      · simpa only [norm_zero] using mul_nonneg hd (hM r)
    have hβ : ‖∑ β, if keep β then twoPointFourierFirstMomentTwo (μ r β) -
        twoPointFourierMeshTwo w.L (μ r β) else 0‖ ≤ n * (d * M r) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => hb β).trans_eq ?_)
      simp [n, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hβ (by positivity)).trans_eq (by ring)
  have hSF : Summable F := Summable.of_norm_bounded (hSum.mul_left n) hF
  have hSD : Summable (J - F) := Summable.of_norm_bounded (hSum.mul_left (n*d)) hErr
  have hSJ : Summable J := by simpa only [Pi.sub_apply, sub_add_cancel] using hSD.add hSF
  have hb := tsum_of_norm_bounded (hSum.mul_left (n*d)).hasSum hErr
  rw [hz, scalarRatio, hGrad, neg_neg, ← sub_div, norm_div, ← hSJ.tsum_sub hSF]
  exact div_le_div_of_nonneg_right (by simpa only [hSum.tsum_mul_left] using hb) (norm_nonneg _)

/-- The signed physical-period kinetic mesh approximates the auxiliary-period ratio with
an inverse-period error. Both readouts start from the same finite-window lift. -/
theorem finiteWindowSeed_zAt_zero_sub_physicalMesh_le_of_displacementMass
    (w : Window) (g : ℝ) (hL : 1 ≤ w.L) (M : ℕ → ℝ)
    (hM : ∀ r, 0 ≤ M r) (hSum : Summable (fun r => ‖(g : ℂ)‖^r * M r))
    (hseed : ∀ᶠ B : ℝ in atTop, ∀ S,
      Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r S))
    (hmode : ∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius w.D) w.L)
    (hsumL : ∀ S, Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w w.L r S))
    (hmass : ∀ r (β : Fin 2 → Bool × Bool),
      let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
        (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal (M r)) :
    let P := packet7C3Parameters w.D
    ‖zAt w g 0 - P.scalarRatio (finiteLocalValues (packet7InitialRadius w.D) w.L
      (ordinary w g 0 w.L))‖ ≤
      ((Fintype.card (Fin 2 → Bool × Bool) : ℝ) * (6 * Real.pi / w.L)) *
        (∑' r, ‖(g : ℂ)‖^r * M r) / ‖(P.sqrtDisc : ℂ)‖ := by
  exact finiteWindowSeed_zAt_zero_sub_physicalMesh_le_of_pairSums_and_displacementMass
    w g hL M hM hSum (hseed.mono fun _ h _ _ => h _) hmode (fun _ _ => hsumL _) hmass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
