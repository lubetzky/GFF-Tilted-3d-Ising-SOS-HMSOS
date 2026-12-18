-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import Mathlib.Tactic

/-! # Winding cost on actual lifted ultraviolet tree lines -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped BigOperators

private theorem lastMode_sqrtNorm_sub_le {X : Type*} [SeminormedAddCommGroup X]
    (x y z : X) :
    Real.sqrt ‖x - z‖ ≤ Real.sqrt ‖x - y‖ + Real.sqrt ‖y - z‖ := by
  have hn : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    calc
      ‖x - z‖ = ‖(x - y) + (y - z)‖ := by rw [show (x - y) + (y - z) = x - z by abel]
      _ ≤ _ := norm_add_le _ _
  have h := Real.sqrt_le_sqrt hn
  have a := Real.sq_sqrt (norm_nonneg (x - y))
  have b := Real.sq_sqrt (norm_nonneg (y - z))
  have c := Real.sq_sqrt (add_nonneg (norm_nonneg (x - y)) (norm_nonneg (y - z)))
  refine h.trans ((sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_)
  nlinarith [mul_nonneg (Real.sqrt_nonneg ‖x - y‖) (Real.sqrt_nonneg ‖y - z‖)]

/-- The distance from a port to the root is paid by the child edges and
the in-pattern hops along a decreasing parent path. Each pattern is
charged at most once per path (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_liftedPort_rootPath_le {V X : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (P : V → Set X) (x₀ : X) (hx₀ : x₀ ∈ P root)
    (child parent : {v : V // v ≠ root} → X)
    (hchild : ∀ v, child v ∈ P v.val)
    (hparent : ∀ v, parent v ∈ P (renormalizedAnchorParent G hc root v))
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (hhop : ∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ b v)
    (v : V) (x : X) (hx : x ∈ P v) :
    Real.sqrt ‖x - x₀‖ ≤
      (∑ u, b u) + ∑ u, Real.sqrt ‖child u - parent u‖ := by
  classical
  let cost (u : V) := b u + if hu : u = root then 0
    else Real.sqrt ‖child ⟨u, hu⟩ - parent ⟨u, hu⟩‖
  have hc₀ (u) : 0 ≤ cost u := by
    dsimp only [cost]
    exact add_nonneg (hb u) (by split <;> positivity)
  let level (n : ℕ) := Finset.univ.filter (fun u => G.dist u root ≤ n)
  have hroute (v : V) (x : X) (hx : x ∈ P v) :
      Real.sqrt ‖x - x₀‖ ≤ ∑ u ∈ level (G.dist v root), cost u := by
    induction hn : G.dist v root using Nat.strong_induction_on generalizing v x with
    | h n ih =>
      by_cases hv : v = root
      · subst v
        exact (hhop root x x₀ hx hx₀).trans (by
          simpa only [cost, dite_eq_left, add_zero] using
            (Finset.single_le_sum (s := level n) (fun u _ => hc₀ u)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ root, hn.le⟩)))
      · let k : {v : V // v ≠ root} := ⟨v, hv⟩
        let p := renormalizedAnchorParent G hc root k
        have hp : G.dist p root < n := hn ▸ renormalizedAnchorParent_decreases G hc root k
        have hs : level (G.dist p root) ⊆ (level n).erase v := by
          intro u hu
          have hu' := (Finset.mem_filter.mp hu).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, hu'.trans hp.le⟩⟩
          rintro rfl
          omega
        have hvn : v ∈ level n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.le⟩
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => hc₀ u)
        have hsplit := Finset.sum_erase_add (level n) cost hvn
        have hr := ih (G.dist p root) hp p (parent k) (hparent k) rfl
        have ht := lastMode_sqrtNorm_sub_le x (child k) x₀
        have ht' := lastMode_sqrtNorm_sub_le (child k) (parent k) x₀
        have hk : cost v = b v + Real.sqrt ‖child k - parent k‖ := by simp [cost, hv, k]
        linarith [hhop v x (child k) hx (hchild k)]
  refine (hroute v x hx).trans ?_
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (level (G.dist v root)))
    (fun u _ _ => hc₀ u)
  refine hsum.trans_eq ?_
  unfold cost
  rw [Finset.sum_add_distrib]
  congr 1
  let f (u : V) := if hu : u = root then 0 else Real.sqrt ‖child ⟨u, hu⟩ - parent ⟨u, hu⟩‖
  change (∑ u, f u) = _
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ root), show f root = 0 by simp [f],
    add_zero]
  refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩) ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_univ _
  · exact fun _ _ _ _ h => congrArg Subtype.val h
  · intro u _
    exact ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, Subtype.ext rfl⟩
  · intro u hu
    simp [f, (Finset.mem_erase.mp hu).1]

/-- A nonprincipal residual image is paid for by its marked line and
the two root paths through the same lifted tree. The pattern reserve
and the tree-line lengths occur with multiplicity at most two
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_liftedPort_winding_le {V X : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (P : V → Set X) (x₀ : X) (hx₀ : x₀ ∈ P root)
    (child parent : {v : V // v ≠ root} → X)
    (hchild : ∀ v, child v ∈ P v.val)
    (hparent : ∀ v, parent v ∈ P (renormalizedAnchorParent G hc root v))
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (hhop : ∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ b v)
    (v w : V) (x y γ : X) (hx : x ∈ P v) (hy : y ∈ P w) :
    Real.sqrt ‖γ‖ ≤ Real.sqrt ‖x - y + γ‖ +
      2 * (∑ u, b u) + 2 * ∑ u, Real.sqrt ‖child u - parent u‖ := by
  have hg := lastMode_sqrtNorm_sub_le γ (x - y + γ) 0
  rw [show γ - (x - y + γ) = -(x - y) by abel, norm_neg, sub_zero, sub_zero] at hg
  have hxy := lastMode_sqrtNorm_sub_le x x₀ y
  rw [← norm_neg (x₀ - y), neg_sub] at hxy
  linarith [lastMode_liftedPort_rootPath_le G hc root P x₀ hx₀ child parent hchild hparent
      b hb hhop v x hx,
    lastMode_liftedPort_rootPath_le G hc root P x₀ hx₀ child parent hchild hparent b hb hhop w y hy]

/-- A nonzero mode-lattice period gives the stretched exponential cost
of the residual image, using the actual ports of each lifted pattern.
The two path costs can be absorbed in the tree-line and pattern weights
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_liftedPort_modePeriodRate_le
    {Ξ : Type} {V : Type*} [TopologicalSpace Ξ] [Fintype V] [DecidableEq V]
    (A : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (P : V → Set ℂ) (x₀ : ℂ) (hx₀ : x₀ ∈ P root)
    (child parent : {v : V // v ≠ root} → ℂ)
    (hchild : ∀ v, child v ∈ P v.val)
    (hparent : ∀ v, parent v ∈ P (renormalizedAnchorParent G hc root v))
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (hhop : ∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ b v)
    (v w : V) (x y : ℂ) (hx : x ∈ P v) (hy : y ∈ P w)
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0)
    (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) ≤
      Real.exp (a * Real.sqrt ‖x - y + jetShellSite γ.val‖) *
        (∏ u, Real.exp (2 * a * b u)) *
          ∏ u, Real.exp (2 * a * Real.sqrt ‖child u - parent u‖) := by
  let e := torusFirstStep_periodModeEquiv T
  let p := e.symm γ
  have hp : p.val ≠ 0 := by
    intro hp
    apply hγ
    calc
      γ = e p := (e.apply_symm_apply γ).symm
      _ = 0 := by rw [show p = 0 from Subtype.ext hp, map_zero]
  have hval : γ.val = torusFirstStepModeCoordinates p.val := by
    rw [← e.apply_symm_apply γ]
    rfl
  have hnorm : ‖jetShellSite γ.val‖ = ‖jetShellSite p.val‖ := by
    rw [hval]
    simp [torusFirstStepModeCoordinates, jetShellSite, Complex.norm_def, Complex.normSq_apply]
  have hper := torusFirstStep_period_jetShellSite_lower A hT p.val p.property hp
  have hw := lastMode_liftedPort_winding_le G hc root P x₀ hx₀ child parent hchild hparent
    b hb hhop v w x y (jetShellSite γ.val) hx hy
  have hper' : (T.scale : ℝ) / (6 * A.shapeConstant) ≤ ‖jetShellSite γ.val‖ := by
    rwa [hnorm]
  have h := (Real.sqrt_le_sqrt hper').trans hw
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [mul_add, Finset.mul_sum, ← mul_assoc, mul_comm a 2] using
    mul_le_mul_of_nonneg_left h ha

end TiltedIsing.Impl.Transfer
