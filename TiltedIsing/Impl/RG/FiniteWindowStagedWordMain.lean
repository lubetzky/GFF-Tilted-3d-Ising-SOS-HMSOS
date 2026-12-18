-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordProof
import Mathlib.Tactic

/-! # The word-level contraction: assembly 

`packet9StagedWordContraction` (PROVEN under the guards `‖z_j‖ ≤ 1/2`, `‖z_{j+1}‖ ≤ 1/201`, which
are hypotheses of the statement `Packet9StagedWordContraction`, supplied by the `Step`):
see `FiniteWindowStagedWordProof` for the road map. Consequences:
`packet9StagedFreeContraction_of_guards` (the free part of the unary remainder, with
`c₀ = 8 A_word / H²`, `H ≥ 20 √A_word`) and `packet9PreparedStepBounds_one_of_base` (the `n = 1`
clause of `Packet9PreparedStepBounds` for `stagedSeminormOf`, with the base-vertex part the only
remaining hypothesis). -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG MeasureTheory
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- A coordinate of the wedge of the jets of the legs in `sᶜ` is a bounded measurable function of
the positions of all legs (PROVEN). -/
theorem stagedWedgeOn_coord_measurable_bounded (w : Window) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (s : Finset (Fin f))
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    Measurable (fun x : Pos f 0 =>
      (basis _).coord S (stagedWedgeOn w β dirs s (fun l => x (Sum.inl l)))) ∧
      ∃ C : ℝ, ∀ x : Pos f 0,
        ‖(basis _).coord S (stagedWedgeOn w β dirs s (fun l => x (Sum.inl l)))‖ ≤ C := by
  obtain ⟨hGm, C, hC⟩ := stagedWedge_coord_measurable_bounded w
    (fun l : Fin sᶜ.card => β (sᶜ.orderEmbOfFin rfl l))
    (fun l => dirs (sᶜ.orderEmbOfFin rfl l)) S
  have hk : Measurable (keepLegs (f := f) (f' := sᶜ.card) (fun l => sᶜ.orderEmbOfFin rfl l)) :=
    measurable_keepLegs _
  have heq : (fun x : Pos f 0 => (basis _).coord S (stagedWedgeOn w β dirs s (fun l => x (Sum.inl l)))) =
      (fun y' : Pos sᶜ.card 0 => (basis _).coord S (stagedWedge w
        (fun l : Fin sᶜ.card => β (sᶜ.orderEmbOfFin rfl l))
        (fun l => dirs (sᶜ.orderEmbOfFin rfl l)) (fun l => y' (Sum.inl l)))) ∘
        keepLegs (f := f) (f' := sᶜ.card) (fun l => sᶜ.orderEmbOfFin rfl l) := by
    funext x
    rfl
  refine ⟨by rw [heq]; exact hGm.comp hk, C, fun x => ?_⟩
  have h := congrFun heq x
  simp only [Function.comp_apply] at h
  rw [h]
  exact hC _

/-- The summands of the contraction expansion are integrable against the kernel (PROVEN). -/
theorem integrable_contractionIntegrand (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (t : StagedTerm w) (e : ℤˣ) (s : Finset (Fin t.f)) (hbal : StagedBalanced t.β s)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    t.kernel.Integrable (fun y : Pos t.f 0 => ((e : ℤ) : ℂ) *
      (stagedTheta w j z t.β t.rdirs s (fun l => y (Sum.inl l)) *
        (basis _).coord S (stagedWedgeOn w t.β t.rdirs s (fun l => y (Sum.inl l))))) := by
  classical
  have hfv := t.finite_variation
  have hinl : Measurable (fun (x : Pos t.f 0) (l : Fin t.f) => x (Sum.inl l)) :=
    Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l)
  have hΘ : Measurable (fun x : Pos t.f 0 =>
      stagedTheta w j z t.β t.rdirs s (fun l => x (Sum.inl l))) :=
    (measurable_stagedTheta w j z t.β t.rdirs s).comp hinl
  obtain ⟨hW, C, hC⟩ := stagedWedgeOn_coord_measurable_bounded w t.β t.rdirs s S
  refine Integrable.of_bound ((hΘ.mul hW).const_mul _).aestronglyMeasurable
    (((stagedCovConst * stagedScale j) ^ (s.card / 2) *
      (2 * stagedScale j) ^ ∑ l ∈ s, (t.dirs l).length) * C)
    (Filter.Eventually.of_forall fun x => ?_)
  have hΘb := norm_stagedTheta_le w j hz t s hbal (fun l => x (Sum.inl l))
  have hWb := hC x
  rw [norm_mul, norm_mul, norm_intCast_units, one_mul]
  exact mul_le_mul hΘb hWb (norm_nonneg _) ((norm_nonneg _).trans hΘb)

/-- **A contraction term, rescaled and read at the next stage** (PROVEN, `H > 0`,
`‖z‖ ≤ 1/2`, `‖z'‖ ≤ 1/201`). -/
theorem exists_contractionTerm_scaled (w : Window) {H : ℝ} (hH : 0 < H) (j : ℕ) {z z' : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hz' : ‖z'‖ ≤ 1 / 201) (t : StagedTerm w) (e : ℤˣ)
    (s : Finset (Fin t.f)) (hbal : StagedBalanced t.β s) (hne : s.card ≠ t.f) :
    ∃ t' : StagedTerm w,
      (∀ S, t'.value S = t.coeff *
        ∫ᵛ y, ((e : ℤ) : ℂ) * (stagedTheta w j z t.β t.rdirs s (fun l => y (Sum.inl l)) *
            (basis _).coord S (stagedWedgeOn w t.β t.rdirs s (fun l => y (Sum.inl l))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel]) ∧
      (t'.scale (((1 + z')⁻¹) ^ (t'.f / 2))).mass H (j + 1) ≤
        ENNReal.ofReal ((201 / 400) ^ (t.f / 2 - s.card / 2) *
          (stagedWordConst / H ^ 2) ^ (s.card / 2)) * t.mass H j := by
  obtain ⟨t', hc, hf, hjet, hK, hval⟩ := exists_contractionTerm w j hz t e s hbal hne
  have hseven : Even s.card := by
    unfold StagedBalanced at hbal
    exact Nat.even_iff.2 (by omega)
  exact ⟨t', hval, StagedTerm.mass_contraction_le hH j hz' t t' s hseven hc hf hjet hK⟩

/-- **The combinatorial sum** (PROVEN): the sum over the balanced proper nonempty subsets `s` of
the legs of `(201/400)^{n-|s|/2} x^{|s|/2}` is at most `stagedWickRatio x n`, `f = 2n`. -/
theorem sum_contractionSets_le {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ s ∈ contractionSets β, (201 / 400 : ℝ) ^ (f / 2 - s.card / 2) * x ^ (s.card / 2) ≤
      stagedWickRatio x (f / 2) := by
  classical
  obtain ⟨n, hn⟩ := hf
  have hfn : f / 2 = n := by omega
  have hf2 : f = 2 * n := by omega
  rw [hfn]
  unfold stagedWickRatio
  have hevenS : ∀ s ∈ contractionSets β, s.card = 2 * (s.card / 2) := fun s hs => by
    obtain ⟨-, -, hb⟩ := (mem_contractionSets β s).1 hs
    unfold StagedBalanced at hb
    omega
  have hmaps : ∀ s ∈ contractionSets β, s.card / 2 ∈ Finset.Icc 1 n := by
    intro s hs
    obtain ⟨h0, -, -⟩ := (mem_contractionSets β s).1 hs
    have h1 : 0 < s.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
    have h2 : s.card ≤ f := by simpa using Finset.card_le_univ s
    have h3 := hevenS s hs
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun p _ => ?_
  have hterm : ∀ s ∈ (contractionSets β).filter (fun s => s.card / 2 = p),
      (201 / 400 : ℝ) ^ (n - s.card / 2) * x ^ (s.card / 2) =
        (201 / 400 : ℝ) ^ (n - p) * x ^ p := by
    intro s hs
    rw [(Finset.mem_filter.1 hs).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((contractionSets β).filter (fun s => s.card / 2 = p)).card ≤
      (2 * n).choose (2 * p) := by
    calc _ ≤ (Finset.powersetCard (2 * p) (Finset.univ : Finset (Fin f))).card := by
          refine Finset.card_le_card fun s hs => ?_
          rw [Finset.mem_powersetCard]
          obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
          exact ⟨Finset.subset_univ _, by have := hevenS s hs1; omega⟩
      _ = (2 * n).choose (2 * p) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hf2]
  have hnn : 0 ≤ (201 / 400 : ℝ) ^ (n - p) * x ^ p := by positivity
  calc _ ≤ ((2 * n).choose (2 * p) : ℝ) * ((201 / 400 : ℝ) ^ (n - p) * x ^ p) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hnn
    _ = _ := by ring

/-- A word's projected free Wick remainder has a finite presentation at
an independently prescribed incoming covariance ratio and outgoing divisor. -/
theorem packet9StagedWordContraction_atPrescribedRatios
    (w : Window) {H : ℝ} (hH : 0 < H) (j : ℕ) {z zNext : ℂ}
    (hz0 : ‖z‖ ≤ 1 / 2) (hz1 : ‖zNext‖ ≤ 1 / 201) (t : StagedTerm w) :
    ∃ l' : List (StagedTerm w),
      stagedListValue l' = stagedLowModeProjection w (stagedFieldDivision w (1 + zNext)⁻¹
        (stagedFreeStep w j z t.value - t.value)) ∧
      stagedListMass H (j + 1) l' ≤
        ENNReal.ofReal (stagedWickRatio (stagedWordConst / H ^ 2) (t.f / 2)) * t.mass H j := by
  classical
  obtain ⟨ε, hexp⟩ := exists_pointwise_expansion w j hz0 t
  have hBterm : ∀ s ∈ contractionSets t.β, ∃ t' : StagedTerm w,
      (∀ S, t'.value S = t.coeff *
        ∫ᵛ y, ((ε s : ℤ) : ℂ) * (stagedTheta w j z t.β t.rdirs s
              (fun l => y (Sum.inl l)) *
            (basis _).coord S (stagedWedgeOn w t.β t.rdirs s (fun l => y (Sum.inl l))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel]) ∧
      (t'.scale (((1 + zNext)⁻¹) ^ (t'.f / 2))).mass H (j + 1) ≤
        ENNReal.ofReal ((201 / 400) ^ (t.f / 2 - s.card / 2) *
          (stagedWordConst / H ^ 2) ^ (s.card / 2)) * t.mass H j := by
    intro s hs
    obtain ⟨-, hnec, hbal⟩ := (mem_contractionSets t.β s).1 hs
    exact exists_contractionTerm_scaled w hH j hz0 hz1 t (ε s) s hbal hnec
  haveI : Nonempty (StagedTerm w) := ⟨t⟩
  choose! T hTval hTmass using hBterm
  -- the sum of the values of the contraction terms is the projected free remainder
  have key : ∑ s ∈ contractionSets t.β, (T s).value = stagedLowModeProjection w
      (stagedFreeStep w j z t.value - t.value) := by
    funext S
    rw [stagedLowModeProjection_apply]
    by_cases hS : stagedLowModeMask w S
    · rw [if_pos hS, Pi.sub_apply, Finset.sum_apply,
        stagedFreeStep_value_coord w j z t S]
      have hV : t.value S = t.coeff *
          ∫ᵛ y, (basis _).coord S (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l)))
            ∂[ContinuousLinearMap.mul ℝ ℂ; t.kernel] := t.value_apply S
      rw [hV, Finset.sum_congr rfl fun s hs => hTval s hs S]
      have hfv := t.finite_variation
      obtain ⟨hΦm, CΦ, hCΦ⟩ := stagedWedge_coord_measurable_bounded w t.β t.rdirs S
      have hΦint : t.kernel.Integrable
          (fun y : Pos t.f 0 => (basis _).coord S
            (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l)))) :=
        Integrable.of_bound hΦm.aestronglyMeasurable CΦ (Filter.Eventually.of_forall hCΦ)
      have hbint : ∀ s ∈ contractionSets t.β, t.kernel.Integrable
          (fun y : Pos t.f 0 => ((ε s : ℤ) : ℂ) * (stagedTheta w j z t.β t.rdirs s
              (fun l => y (Sum.inl l)) *
            (basis _).coord S (stagedWedgeOn w t.β t.rdirs s (fun l => y (Sum.inl l))))) :=
        fun s hs => integrable_contractionIntegrand w j hz0 t (ε s) s
          ((mem_contractionSets t.β s).1 hs).2.2 S
      have hfun : (fun y : Pos t.f 0 => (basis _).coord S (partialWick (stagedShellCov w j z)
            (substitute (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l)))))) =
          fun y => (basis _).coord S (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l))) +
            ∑ s ∈ contractionSets t.β, ((ε s : ℤ) : ℂ) * (stagedTheta w j z t.β t.rdirs s
              (fun l => y (Sum.inl l)) *
            (basis _).coord S (stagedWedgeOn w t.β t.rdirs s (fun l => y (Sum.inl l)))) :=
        funext fun y => hexp S hS.1 _
      rw [hfun, VectorMeasure.integral_fun_add hΦint
        (VectorMeasure.Integrable.fun_finsetSum _ hbint),
        VectorMeasure.integral_finsetSum _ hbint]
      simp only [← Finset.mul_sum]
      ring
    · rw [if_neg hS, Finset.sum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_contra h
      exact hS ((T s).mask_of_value_ne_zero S h)
  refine ⟨(contractionSets t.β).toList.map fun s =>
      (T s).scale (((1 + zNext)⁻¹) ^ ((T s).f / 2)), ?_, ?_⟩
  · rw [stagedListValue_map_toList,
      stagedLowModeProjection_fieldDivision, ← key, map_sum]
    exact Finset.sum_congr rfl fun s _ => (StagedTerm.fieldDivision_value _ _).symm
  · rw [stagedListMass_map_toList]
    have hr : ∀ s ∈ contractionSets t.β, 0 ≤ (201 / 400 : ℝ) ^ (t.f / 2 - s.card / 2) *
        (stagedWordConst / H ^ 2) ^ (s.card / 2) := fun s _ => by
      have := stagedWordConst_pos
      positivity
    calc _ ≤ ∑ s ∈ contractionSets t.β, ENNReal.ofReal ((201 / 400 : ℝ) ^ (t.f / 2 - s.card / 2) *
          (stagedWordConst / H ^ 2) ^ (s.card / 2)) * t.mass H j :=
          Finset.sum_le_sum fun s hs => hTmass s hs
      _ = ENNReal.ofReal (∑ s ∈ contractionSets t.β, (201 / 400 : ℝ) ^ (t.f / 2 - s.card / 2) *
          (stagedWordConst / H ^ 2) ^ (s.card / 2)) * t.mass H j := by
          rw [ENNReal.ofReal_sum_of_nonneg hr, Finset.sum_mul]
      _ ≤ ENNReal.ofReal (stagedWickRatio (stagedWordConst / H ^ 2) (t.f / 2)) * t.mass H j := by
          gcongr
          exact sum_contractionSets_le t.even_f t.β (by have := stagedWordConst_pos; positivity)

/-- The free Wick remainder on the selected finite-window ratios. -/
theorem packet9StagedWordContraction (w : Window) (g : ℝ) {H : ℝ} (hH : 0 < H) (j : ℕ) :
    Packet9StagedWordContraction w g H j stagedWordConst := by
  intro hz0 hz1 t
  obtain ⟨l, hValue, hMass⟩ := packet9StagedWordContraction_atPrescribedRatios w hH j hz0 hz1 t
  refine ⟨l, ?_, hMass⟩
  rw [stagedFreeRemainder_apply]
  exact hValue

/-- The guard `‖z_{j+1}‖ ≤ 1/201` in the form of the step (PROVEN). -/
theorem stagedStepZ_norm_le (w : Window) (g : ℝ) (j : ℕ)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201) :
    ‖stagedStepZ w g j‖ ≤ 1 / 201 := by
  unfold stagedStepZ
  split_ifs with h
  · exact hz h
  · simp

/-- **The free part of the unary remainder** (PROVEN, under the guards `‖z_j‖ ≤ 1/2` and
`‖z_{j+1}‖ ≤ 1/201`, hypotheses supplied by the `Step`): `c₀ = 8 A_word / H²` for every
`H ≥ 20 √A_word`, uniformly in the window, `j`, `T`. -/
theorem packet9StagedFreeContraction_of_guards (w : Window) (g : ℝ) {H : ℝ} (j : ℕ)
    (hfin : ∀ i (y : PreparedCoords w),
      stagedNuExt w H i (stagedLowModeProjection w y) ≠ ⊤)
    (T : Set (PreparedCoords w)) (hH : 20 * Real.sqrt stagedWordConst ≤ H)
    (hz0 : ‖zAt w g j‖ ≤ 1 / 2)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201) :
    Packet9StagedFreeContraction w g H j hfin T (8 * (stagedWordConst / H ^ 2)) := by
  have hpos : 0 < H := lt_of_lt_of_le
    (by have := Real.sqrt_pos.2 stagedWordConst_pos; positivity) hH
  exact packet9StagedFreeContraction_of_word w g H j hfin T stagedWordConst_pos
    (stagedUnary_H0 stagedWordConst_pos hH) hz0 (stagedStepZ_norm_le w g j hz)
    (packet9StagedWordContraction w g hpos j)

/-- **The `n = 1` clause of `Packet9PreparedStepBounds` for `stagedSeminormOf`** (PROVEN UNDER
FURTHER ASSUMPTIONS: only the base-vertex part `Packet9StagedBaseContraction` and the guards
`‖z_j‖ ≤ 1/2`, `‖z_{j+1}‖ ≤ 1/201` are hypotheses; the free part is proved): `c 1 = 201/400 +
8 A_word / H² + c₁`. -/
theorem packet9PreparedStepBounds_one_of_base (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    {H : ℝ} (j : ℕ) (hH : 20 * Real.sqrt stagedWordConst ≤ H)
    (hz0 : ‖zAt w g j‖ ≤ 1 / 2)
    (hz : j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201)
    (T : Set (PreparedCoords w)) (c₁ : ℝ)
    (hbase : Packet9StagedBaseContraction w g F H j (packet9StagedHfin H w) T c₁) :
    ∀ y : Fin 1 → PreparedCoords w, (∀ i, y i ∈ T) →
      stagedSeminormOf w H (j + 1)
        (iteratedFDeriv ℂ 1 (packet9PreparedStep w g j)
          (packet9PreparedShellCoordinates w g F j 0) y) ≤
      (201 / 400 + (8 * (stagedWordConst / H ^ 2) + c₁)) * ∏ i, stagedSeminormOf w H j (y i) := by
  have hH0 : 0 ≤ H := le_trans
    (by have := Real.sqrt_nonneg stagedWordConst; positivity) hH
  exact packet9PreparedStepBounds_one_of_free_base w g F H hH0 j hz T _ c₁
    (packet9StagedFreeContraction_of_guards w g j (packet9StagedHfin H w) T hH hz0 hz) hbase

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
