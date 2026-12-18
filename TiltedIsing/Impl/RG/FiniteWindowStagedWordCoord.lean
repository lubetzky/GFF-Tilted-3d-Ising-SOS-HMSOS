-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedTheta
public import TiltedIsing.Impl.RG.FiniteWindowStagedKernel
public import TiltedIsing.Impl.RG.FiniteWindowStagedUnaryBound
import Mathlib.Tactic

/-! # The coordinates of the free step of a term 

For a term `t` of a presentation (plain localized word), with kernel `K`, coefficient `c`,
legs `f`, the coordinate of the free step `F_j (value t)` at a monomial `S` is
`c ∫ coord_S (F (J_1(y_1) ∧ ⋯ ∧ J_f(y_f))) dK(y)` (`stagedFreeStep_value_coord`): no restoration,
no conservation. Also: the vector presented by a term is fixed by the low-mode projection
(`StagedTerm.projection_value`), for the coordinates of a wedge of `φ`-block vectors vanish off the
`φ`-block (`coord_ιMulti_eq_zero_of_not_phi`) and off the degree `f`. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The coordinates of an image of `phiEmbed` vanish off the `φ`-block (PROVEN; the argument of the
repository's private `coord_phiEmbed_eq_zero_of_not_all_phi`). -/
theorem coord_phiEmbed_eq_zero_of_not_phi {m : ℕ} (Y : TiltedIsing.Impl.Grassmann.Algebra m)
    (u : Finset (Fin (4 * m))) (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis m).coord u (phiEmbed Y) = 0 := by
  rw [← (monomialBasis m).sum_repr Y, map_sum, map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  have hne : S.map (phiEmb m) ≠ u := by
    intro h
    apply hu
    rw [← h]
    intro l hl
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hl
    exact k.isLt
  simp [phiEmbed_monomialBasis, Ne.symm hne]

/-- **The coordinates of a wedge of `φ`-block vectors vanish off the `φ`-block** (PROVEN). -/
theorem coord_ιMulti_eq_zero_of_not_phi {m f : ℕ} (J : Fin f → Gen m)
    (hJ : ∀ l i, ¬ InPhiBlock i → J l i = 0) (u : Finset (Fin (4 * m)))
    (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis m).coord u (ExteriorAlgebra.ιMulti ℂ f J) = 0 := by
  classical
  let v : Fin f → GeneratorSpace m := fun l => phiGen (shiftGen (J l))
  have hfun : (⇑phiEmbedGen ∘ v) = J :=
    funext fun l => phiEmbedGen_phiGen_shiftGen (J l) (hJ l)
  have he : phiEmbed (ExteriorAlgebra.ιMulti ℂ f v) = ExteriorAlgebra.ιMulti ℂ f J := by
    rw [phiEmbed, ExteriorAlgebra.map_apply_ιMulti, hfun]
  rw [← he]
  exact coord_phiEmbed_eq_zero_of_not_phi _ u hu

/-- The wedge of the jets of `f` legs (colours `β`, derivative directions `dirs`) at positions
`y`. -/
def stagedWedge (w : Window) {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (ℝ × ℝ))
    (y : Fin f → ℝ × ℝ) : Alg (irDim (packet7InitialRadius w.D) w.L) :=
  ExteriorAlgebra.ιMulti ℂ f (fun l => stagedJet w (β l) (dirs l) (y l))

/-- The derivative directions of a term as vectors of the plane. -/
def StagedTerm.rdirs {w : Window} (t : StagedTerm w) (l : Fin t.f) : List (ℝ × ℝ) :=
  (t.dirs l).map ![(1, 0), (0, 1)]

theorem coord_stagedWedge_eq_zero_of_not_phi (w : Window) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (y : Fin f → ℝ × ℝ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (hu : ¬ ∀ l ∈ u, InPhiBlock l) : (basis _).coord u (stagedWedge w β dirs y) = 0 :=
  coord_ιMulti_eq_zero_of_not_phi _ (fun _ i hi => stagedJet_eq_zero_of_not_phi w _ _ _ i hi) u hu

/-- **A coordinate of a wedge of jets is a bounded measurable function of the positions**
(PROVEN; the repository's `finiteWindowTransferTest_measurable_bounded` for no transfers). -/
theorem stagedWedge_coord_measurable_bounded (w : Window) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ))
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    Measurable (fun y : Pos f 0 => (basis _).coord u (stagedWedge w β dirs (fun l => y (Sum.inl l)))) ∧
      ∃ B : ℝ, ∀ y : Pos f 0,
        ‖(basis _).coord u (stagedWedge w β dirs (fun l => y (Sum.inl l)))‖ ≤ B := by
  obtain ⟨hF, B, hB⟩ := finiteWindowTransferTest_measurable_bounded (packet7InitialRadius w.D) w.L
    (stagedTorus w) (stagedFieldUnit w) u β dirs (fun i : Fin 0 => i.elim0)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hF hB
  exact ⟨hF, B, hB⟩

/-- **The vector presented by a term is fixed by the low-mode projection** (PROVEN): a nonzero
coordinate of a term is at a monomial of the mask. -/
theorem StagedTerm.mask_of_value_ne_zero {w : Window} (t : StagedTerm w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (h : t.value S ≠ 0) :
    stagedLowModeMask w S := by
  classical
  have hcard : S.card = t.f := by
    by_contra hc
    exact h (t.value_apply_of_card_ne S hc)
  have hphi : ∀ l ∈ S, InPhiBlock l := by
    by_contra hc
    apply h
    rw [StagedTerm.value_apply]
    have : (fun y : Pos t.f 0 => (basis _).coord S (ExteriorAlgebra.ιMulti ℂ t.f
        (fun l => stagedJet w (t.β l) ((t.dirs l).map ![(1, 0), (0, 1)]) (y (Sum.inl l))))) =
        fun _ => 0 :=
      funext fun y => coord_stagedWedge_eq_zero_of_not_phi w t.β t.rdirs _ S hc
    rw [this, VectorMeasure.integral_zero, mul_zero]
  refine ⟨?_, hphi, ?_⟩
  · rw [← Finset.card_pos, hcard]
    have := t.two_le
    omega
  · rw [hcard]
    exact t.even_f

theorem StagedTerm.projection_value {w : Window} (t : StagedTerm w) :
    stagedLowModeProjection w t.value = t.value := by
  classical
  funext S
  rw [stagedLowModeProjection_apply]
  by_cases hS : stagedLowModeMask w S
  · simp [hS]
  · have : t.value S = 0 := by
      by_contra h
      exact hS (t.mask_of_value_ne_zero S h)
    simp [hS, this]

theorem packet9ShellOfCoordinates_eq_sum {n : ℕ} (a : Finset (Fin (4 * n)) → ℂ) :
    packet9ShellOfCoordinates a = ∑ u, a u • basis n u := by
  classical
  rw [packet9ShellOfCoordinates, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rfl

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
