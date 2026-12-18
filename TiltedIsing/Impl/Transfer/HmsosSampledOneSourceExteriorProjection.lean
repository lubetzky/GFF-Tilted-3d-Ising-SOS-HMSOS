-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import TiltedIsing.Impl.RG.JetKernelTruncation
import Mathlib.Tactic

/-! # Contractive exterior projection in the marked coefficient space -/

public section

namespace TiltedIsing.Impl.RG

/-- Keep the balanced, positive even exterior field. The positive
source degrees use the normalized alternating projection. -/
@[expose] noncomputable def sourceRGRawExteriorProject (U : SourceRGRawKernel) :
    SourceRGRawKernel := by
  classical
  exact fun n α x =>
    if (∃ k, n = 2 * k + 2) ∧ (∑ l, jetKernelOneStepColorCharge (α l)) = 0 then
      jetKernelOneStepAlternating (U n) α x
    else 0

/-- The projected representative has the exterior sign and charge
regardless of the initial choice of a coefficient representative. -/
theorem sourceRGRawExteriorProject_exterior (U : SourceRGRawKernel) :
    SourceRGRawExteriorField (sourceRGRawExteriorProject U) := by
  classical
  refine ⟨?_, ?_⟩
  · intro n α x π
    have h : (∑ l, jetKernelOneStepColorCharge ((α ∘ π) l)) =
        ∑ l, jetKernelOneStepColorCharge (α l) := Equiv.sum_comp π (fun l => jetKernelOneStepColorCharge (α l))
    simp only [sourceRGRawExteriorProject, h]
    split_ifs
    · exact jetKernelOneStepAlternating_comp _ _ _ _
    · rw [mul_zero]
  · intro n α x ha
    simp only [sourceRGRawExteriorProject, ha, and_false, ite_false]

private theorem sourceRGRawAnchoredRemainderWeight_permute
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) (π : Equiv.Perm (Fin (2 * i.1 + 2))) :
    sourceRGRawAnchoredRemainderWeight 0 κ ρ s ⟨i.1, i.2.1 ∘ π, i.2.2 ∘ π⟩ =
      sourceRGRawAnchoredRemainderWeight 0 κ ρ s i := by
  let n := 2 * i.1 + 2
  let e : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquiv n).trans ((Equiv.optionCongr π).trans (finSuccEquiv n).symm)
  have he : (Fin.cons 0 (i.2.2 ∘ π) : Fin (n + 1) → ℤ × ℤ) = Fin.cons 0 i.2.2 ∘ e := by
    funext j
    refine Fin.cases ?_ (fun t => ?_) j
    · simp [e]
    · simp [e]
  have hd : jetPositionDiameter (Fin.cons 0 (i.2.2 ∘ π)) =
      jetPositionDiameter (Fin.cons 0 i.2.2) := by rw [he, jetPositionDiameter_permute]
  have hsum : (∑ l, ‖rgIntegerDisplacement ((i.2.2 ∘ π) l)‖) =
      ∑ l, ‖rgIntegerDisplacement (i.2.2 l)‖ := Equiv.sum_comp π (fun l => ‖rgIntegerDisplacement (i.2.2 l)‖)
  simp only [sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
    sourceRGRawSourceWeight, jetPositionWeight, hd, jetWordOrder_comp,
    jetPositionDiameter_permute, hsum]

private noncomputable def sourceRGRawExteriorCoefficients
    (v : SourceRGRawSourceSpace) (i : SourceRGRawSourceIndex) : ℂ := by
  classical
  exact
    if (∑ l, jetKernelOneStepColorCharge (i.2.1 l)) = 0 then
      jetKernelOneStepAlternating (fun α x => v ⟨i.1, α, x⟩) i.2.1 i.2.2
    else 0

private theorem sourceRGRawExteriorCoefficients_mass
    (v : SourceRGRawSourceSpace) :
    Summable (fun i => ‖sourceRGRawExteriorCoefficients v i‖) ∧
      (∑' i, ‖sourceRGRawExteriorCoefficients v i‖) ≤ ‖v‖ := by
  classical
  let I := SourceRGRawSourceIndex
  let f := sourceRGRawExteriorCoefficients
  let fiber (k : ℕ) := (Fin (2 * k + 2) → JetLeg) × (Fin (2 * k + 2) → ℤ × ℤ)
  let e (k : ℕ) (π : Equiv.Perm (Fin (2 * k + 2))) : fiber k ≃ fiber k :=
    (jetOccurrencePermute π).prodCongr (jetOccurrencePermute π)
  have hv : Summable (fun i : I => ‖v i‖) := by simpa using v.2.summable
  obtain ⟨hrows, hB⟩ := (summable_sigma_of_nonneg (fun i : I => norm_nonneg (v i))).mp hv
  let B (k : ℕ) := ∑' u : fiber k, ‖v ⟨k, u⟩‖
  let major (k : ℕ) (u : fiber k) :=
    ((2 * k + 2).factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin (2 * k + 2)), ‖v ⟨k, e k π u⟩‖
  have hperm (k : ℕ) (π : Equiv.Perm (Fin (2 * k + 2))) :
      Summable (fun u : fiber k => ‖v ⟨k, e k π u⟩‖) := (hrows k).comp_injective (e k π).injective
  have hm (k : ℕ) : Summable (major k) := by
    apply Summable.mul_left
    let g (t : Finset (Equiv.Perm (Fin (2 * k + 2)))) := fun u : fiber k =>
      ∑ π ∈ t, ‖v ⟨k, e k π u⟩‖
    suffices ∀ t, Summable (g t) by exact this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp [g]
    | @insert a t ha ih =>
      exact ((hperm k a).add ih).congr (fun u => by dsimp only [g]; rw [Finset.sum_insert ha])
  have hmajor (k : ℕ) : ∑' u, major k u = B k := by
    unfold major
    rw [tsum_mul_left, Summable.tsum_finsetSum
      (fun π _ => hperm k π)]
    simp only [fun π => (e k π).tsum_eq (fun u : fiber k => ‖v ⟨k, u⟩‖), B,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.factorial_ne_zero]
  have hb (k : ℕ) (u : fiber k) : ‖f v ⟨k, u⟩‖ ≤ major k u := by
    unfold f sourceRGRawExteriorCoefficients
    split
    · rw [jetKernelOneStepAlternating, norm_mul, norm_inv, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      apply Finset.sum_le_sum
      intro π _
      have hπ : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      rw [norm_mul, hπ, one_mul]
      rfl
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hrow k : Summable (fun u : fiber k => ‖f v ⟨k, u⟩‖) :=
    (hm k).of_nonneg_of_le (fun _ => norm_nonneg _) (hb k)
  have hle k : (∑' u : fiber k, ‖f v ⟨k, u⟩‖) ≤ B k :=
    ((hrow k).tsum_le_tsum (hb k) (hm k)).trans_eq (hmajor k)
  have hs := hB.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) hle
  have hf : Summable (fun i : I => ‖f v i‖) := summable_sigma_of_nonneg
    (fun _ => norm_nonneg _) |>.mpr ⟨hrow, hs⟩
  refine ⟨hf, ?_⟩
  have heq : (∑' i : I, ‖v i‖) = ‖v‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    rfl
  calc
    _ = ∑' k, ∑' u : fiber k, ‖f v ⟨k, u⟩‖ := by
      exact hf.tsum_sigma' hrow
    _ ≤ ∑' k, B k := hs.tsum_le_tsum hle hB
    _ = ∑' i : I, ‖v i‖ := (hv.tsum_sigma' hrows).symm
    _ = _ := heq

/-- The weighted exterior projection is a contraction. Its action
on the state of a representative is the state of the same projected
kernel, with no dependence on the shell or the source weight. -/
theorem sourceRGRawExteriorProjection_exists :
    ∃ P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace, ‖P‖ ≤ 1 ∧
      ∀ (κ ρ s : ℝ) (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace),
        (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
          U (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, P v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
          sourceRGRawExteriorProject U (2 * i.1 + 2) i.2.1 i.2.2 := by
  classical
  let f := sourceRGRawExteriorCoefficients
  have hsum := sourceRGRawExteriorCoefficients_mass
  have ha (v w : SourceRGRawSourceSpace) (i : SourceRGRawSourceIndex) :
      (v + w) i = v i + w i := rfl
  have hc (c : ℂ) (v : SourceRGRawSourceSpace) (i : SourceRGRawSourceIndex) : (c • v) i = c * v i := rfl
  let P : SourceRGRawSourceSpace →ₗ[ℂ] SourceRGRawSourceSpace :=
    { toFun := fun v => ⟨f v, memℓp_gen (by simpa using (hsum v).1)⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        funext i
        change f (v + w) i = f v i + f w i
        simp only [f, sourceRGRawExteriorCoefficients]
        split
        · simp only [jetKernelOneStepAlternating, ha, mul_add,
            Finset.sum_add_distrib]
        · rw [add_zero]
      map_smul' := by
        intro c v
        apply Subtype.ext
        funext i
        change f (c • v) i = c * f v i
        simp only [f, sourceRGRawExteriorCoefficients]
        split
        · simp only [jetKernelOneStepAlternating, hc]
          rw [mul_left_comm c]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ c _)
        · rw [mul_zero] }
  have hP (v : SourceRGRawSourceSpace) : ‖P v‖ ≤ 1 * ‖v‖ := by
    conv_lhs => rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [one_mul, ENNReal.toReal_one, div_one, Real.rpow_one]
    change (∑' i, ‖f v i‖) ≤ ‖v‖
    exact (hsum v).2
  refine ⟨P.mkContinuous 1 hP, P.mkContinuous_norm_le zero_le_one hP, ?_⟩
  intro κ ρ s U v hv i
  change f v i = _
  simp only [f, sourceRGRawExteriorCoefficients, sourceRGRawExteriorProject, show (∃ k, 2 * i.1 + 2 = 2 * k + 2) from ⟨i.1, rfl⟩,
    true_and]
  split
  · simp only [jetKernelOneStepAlternating, hv, sourceRGRawAnchoredRemainderWeight_permute]
    simp_rw [mul_left_comm _ (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ),
      ← Finset.mul_sum, mul_left_comm _ (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ)]
  · rw [mul_zero]

end TiltedIsing.Impl.RG
