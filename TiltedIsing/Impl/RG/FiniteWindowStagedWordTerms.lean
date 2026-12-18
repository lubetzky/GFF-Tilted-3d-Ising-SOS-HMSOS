-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordFree
import Mathlib.Tactic

/-! # The terms of a Wick contraction 

For a term `t` with `f` legs and a balanced proper subset `s` of the legs (`s ≠ univ`) the
contraction of the legs in `s` is again a term `t_s` (`exists_contractionTerm`): the legs of `sᶜ`,
the kernel contracted against the Wick weight `ε_s Θ_s` (`exists_contractedKernel`), with total
variation at most `(A s)^{|s|/2} (2 s)^{d_s}` times the original, `d_s` the derivatives on the legs
of `s` (Gram--Hadamard, `norm_theta_stagedJets_le`). The coordinate of `t_s` at a mask monomial
`S` is the integral of `ε_s Θ_s` times the coordinate of the wedge of the jets of the legs of `sᶜ`
against the kernel of `t`. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG MeasureTheory
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- Reindexing a sum along the increasing enumeration of a finite subset (PROVEN). -/
theorem sum_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) (g : α → ℕ) :
    ∑ k : Fin s.card, g (s.orderEmbOfFin rfl k) = ∑ l ∈ s, g l := by
  rw [← Finset.sum_coe_sort s g]
  exact Equiv.sum_comp (s.orderIsoOfFin rfl).toEquiv (fun i : s => g i)

/-- A subset `s` of the legs is *balanced* if it has as many `φ^-`-type as `φ^+`-type legs. -/
def StagedBalanced {f : ℕ} (β : Fin f → Bool × Bool) (s : Finset (Fin f)) : Prop :=
  2 * (Finset.univ.filter (fun k : Fin s.card => (β (s.orderEmbOfFin rfl k)).2 = true)).card =
    s.card

/-- The Wick weight of the legs in `s`: the Gaussian functional of the wedge of the integrated
parts of their jets. -/
def stagedTheta (w : Window) (j : ℕ) (z : ℂ) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (s : Finset (Fin f)) (y : Fin f → ℝ × ℝ) : ℂ :=
  gaussianCovarianceFunctional (Matrix.diagonal (stagedShellCov w j z))
    (ExteriorAlgebra.ιMulti ℂ s.card (fun k => xiGen (shiftGen
      (stagedJet w (β (s.orderEmbOfFin rfl k)) (dirs (s.orderEmbOfFin rfl k))
        (y (s.orderEmbOfFin rfl k))))))

theorem measurable_stagedTheta (w : Window) (j : ℕ) (z : ℂ) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (s : Finset (Fin f)) :
    Measurable (stagedTheta w j z β dirs s) :=
  measurable_theta w j z β dirs s

/-- The wedge of the jets of the legs in the complement of `s`. -/
def stagedWedgeOn (w : Window) {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (ℝ × ℝ))
    (s : Finset (Fin f)) (y : Fin f → ℝ × ℝ) : Alg (irDim (packet7InitialRadius w.D) w.L) :=
  stagedWedge w (fun k : Fin sᶜ.card => β (sᶜ.orderEmbOfFin rfl k))
    (fun k => dirs (sᶜ.orderEmbOfFin rfl k)) (fun k => y (sᶜ.orderEmbOfFin rfl k))

theorem StagedTerm.rdirs_dir {w : Window} (t : StagedTerm w) (l : Fin t.f) :
    ∀ v ∈ t.rdirs l, v = (1, 0) ∨ v = (0, 1) := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
  fin_cases i
  · left; rfl
  · right; rfl

theorem StagedTerm.length_rdirs {w : Window} (t : StagedTerm w) (l : Fin t.f) :
    (t.rdirs l).length = (t.dirs l).length := by
  simp [StagedTerm.rdirs]

theorem norm_intCast_units (e : ℤˣ) : ‖((e : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- **The Wick weight of a balanced set of legs of a term** (PROVEN, premise `‖z‖ ≤ 1/2`). -/
theorem norm_stagedTheta_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (t : StagedTerm w)
    (s : Finset (Fin t.f)) (hbal : StagedBalanced t.β s) (y : Fin t.f → ℝ × ℝ) :
    ‖stagedTheta w j z t.β t.rdirs s y‖ ≤
      (stagedCovConst * stagedScale j) ^ (s.card / 2) *
        (2 * stagedScale j) ^ ∑ l ∈ s, (t.dirs l).length := by
  have h := norm_theta_stagedJets_le w j hz t.β t.rdirs t.rdirs_dir y s
  unfold StagedBalanced at hbal
  rw [if_pos hbal] at h
  refine h.trans_eq ?_
  congr 1
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [StagedTerm.length_rdirs]
  exact sum_orderEmbOfFin s (fun l => (t.dirs l).length)

/-- **A contraction of a term is a term** (PROVEN). -/
theorem exists_contractionTerm (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (t : StagedTerm w)
    (e : ℤˣ) (s : Finset (Fin t.f)) (hbal : StagedBalanced t.β s) (hne : s.card ≠ t.f) :
    ∃ t' : StagedTerm w, t'.coeff = t.coeff ∧ t'.f = sᶜ.card ∧
      ordinaryJetOrder t'.dirs + ∑ l ∈ s, (t.dirs l).length = ordinaryJetOrder t.dirs ∧
      t'.kernel.variation Set.univ ≤
        ENNReal.ofReal ((stagedCovConst * stagedScale j) ^ (s.card / 2) *
          (2 * stagedScale j) ^ ∑ l ∈ s, (t.dirs l).length) * t.kernel.variation Set.univ ∧
      ∀ S, t'.value S = t.coeff *
        ∫ᵛ y, ((e : ℤ) : ℂ) * (stagedTheta w j z t.β t.rdirs s (fun l => y (Sum.inl l)) *
            (basis _).coord S (stagedWedgeOn w t.β t.rdirs s (fun l => y (Sum.inl l))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel] := by
  classical
  have hfv := t.finite_variation
  have hscard : s.card = 2 * (Finset.univ.filter
      (fun k : Fin s.card => (t.β (s.orderEmbOfFin rfl k)).2 = true)).card := hbal.symm
  have hcompl : sᶜ.card = t.f - s.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hsle : s.card ≤ t.f := by
    simpa using Finset.card_le_univ s
  have hf := t.even_f
  obtain ⟨n, hn⟩ := hf
  have hceven : Even sᶜ.card := ⟨n - (Finset.univ.filter
      (fun k : Fin s.card => (t.β (s.orderEmbOfFin rfl k)).2 = true)).card, by omega⟩
  have hc2 : 2 ≤ sᶜ.card := by
    obtain ⟨m', hm'⟩ := hceven
    have : sᶜ.card ≠ 0 := by omega
    omega
  let ec := sᶜ.orderEmbOfFin (rfl : sᶜ.card = sᶜ.card)
  let D : Pos t.f 0 → ℂ := fun x =>
    ((e : ℤ) : ℂ) * stagedTheta w j z t.β t.rdirs s (fun l => x (Sum.inl l))
  let M : ℝ := (stagedCovConst * stagedScale j) ^ (s.card / 2) *
    (2 * stagedScale j) ^ ∑ l ∈ s, (t.dirs l).length
  have hinl : Measurable (fun (x : Pos t.f 0) (l : Fin t.f) => x (Sum.inl l)) :=
    Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l)
  have hΘ : Measurable (fun x : Pos t.f 0 =>
      stagedTheta w j z t.β t.rdirs s (fun l => x (Sum.inl l))) :=
    (measurable_stagedTheta w j z t.β t.rdirs s).comp hinl
  have hD : Measurable D := hΘ.const_mul _
  have hM : ∀ x, ‖D x‖ ≤ M := by
    intro x
    simp only [D, norm_mul, norm_intCast_units, one_mul]
    exact norm_stagedTheta_le w j hz t s hbal _
  obtain ⟨K', hK'fin, hK'var, hK'int⟩ := exists_contractedKernel ec t.kernel D hD M hM
  refine ⟨⟨sᶜ.card, hc2, hceven, fun l => t.β (ec l), fun l => t.dirs (ec l), K', t.coeff,
    fun l => t.dirs_len _, hK'fin⟩, rfl, rfl, ?_, hK'var, ?_⟩
  · have h1 : ordinaryJetOrder (fun l : Fin sᶜ.card => t.dirs (ec l)) =
        ∑ l ∈ sᶜ, (t.dirs l).length := by
      unfold ordinaryJetOrder
      exact sum_orderEmbOfFin sᶜ (fun l => (t.dirs l).length)
    have h2 : ordinaryJetOrder t.dirs = ∑ l, (t.dirs l).length := rfl
    change ordinaryJetOrder (fun l : Fin sᶜ.card => t.dirs (ec l)) + _ = _
    rw [h1, h2, add_comm]
    exact Finset.sum_add_sum_compl s (fun l => (t.dirs l).length)
  · intro S
    obtain ⟨hGm, C, hC⟩ := stagedWedge_coord_measurable_bounded w
      (fun l : Fin sᶜ.card => t.β (ec l)) (fun l => t.rdirs (ec l)) S
    have h3 := hK'int _ hGm C hC
    refine congrArg (fun q => t.coeff * q) (h3.trans ?_)
    refine congrArg (fun q : Pos t.f 0 → ℂ => ∫ᵛ y, q y ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel])
      (funext fun x => ?_)
    have hkeep : (basis _).coord S (stagedWedge w (fun l : Fin sᶜ.card => t.β (ec l))
        (fun l => t.rdirs (ec l)) (fun l => keepLegs ec x (Sum.inl l))) =
        (basis _).coord S (stagedWedgeOn w t.β t.rdirs s (fun l => x (Sum.inl l))) := rfl
    simp only [D]
    rw [hkeep]
    ring

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
