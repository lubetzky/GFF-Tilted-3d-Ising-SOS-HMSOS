-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMember
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope

/-! # Weighted initial one-source states from centered disc mass -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- A factor of two in the anchored spatial weight pays the marginal
first moment in the physical remainder chart. -/
theorem sourceRGRawAnchoredRemainderWeight_le_discWeight
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (i : SourceRGRawSourceIndex) :
    sourceRGRawAnchoredRemainderWeight 0 κ ρ s i ≤
      (s * (1 + 8 / κ ^ 2)) *
        hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 ⟨2 * i.1 + 2, i.2⟩ := by
  classical
  let y : Fin (2 * i.1 + 2 + 1) → ℤ × ℤ := Fin.cons 0 i.2.2
  let D := (jetPositionDiameter y : ℝ)
  let t := κ * Real.sqrt (s * D)
  let m := if i.1 + jetWordOrder i.2.1 = 0
    then s * ∑ l, ‖rgIntegerDisplacement (i.2.2 l)‖ else 1
  have hD : 0 ≤ D := NNReal.coe_nonneg _
  have ht : 0 ≤ t := mul_nonneg hκ.le (Real.sqrt_nonneg _)
  have hDist (l : Fin (2 * i.1 + 2)) : ‖rgIntegerDisplacement (i.2.2 l)‖ ≤ D := by
    have h := Finset.le_sup (s := Finset.univ) (f := fun ab =>
      ‖rgIntegerDisplacement (y ab.1 - y ab.2)‖₊)
      (b := (l.succ, 0)) (Finset.mem_univ _)
    exact_mod_cast (show ‖rgIntegerDisplacement (i.2.2 l)‖₊ ≤ jetPositionDiameter y from by
      simpa only [y, Fin.cons_succ, Fin.cons_zero, sub_zero, jetPositionDiameter] using h)
  have hExpSquare : (t / 2) ^ 2 ≤ Real.exp t := by
    calc
      (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t / 2)]) _
      _ = Real.exp t := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hMoment : m ≤ (1 + 8 / κ ^ 2) * Real.exp t := by
    unfold m
    split_ifs with hz
    · have hk : i.1 = 0 := by omega
      have hSum : ∑ l, ‖rgIntegerDisplacement (i.2.2 l)‖ ≤ 2 * D := calc
        _ ≤ ∑ _l : Fin (2 * i.1 + 2), D := Finset.sum_le_sum (fun l _ => hDist l)
        _ = _ := by simp [hk]
      have ht2 : (t / 2) ^ 2 = κ ^ 2 * (s * D) / 4 := by
        dsimp only [t]
        rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hs.le hD)]
        ring
      have hLin : 2 * (s * D) ≤ (8 / κ ^ 2) * Real.exp t := by
        calc
          _ = (8 / κ ^ 2) * (t / 2) ^ 2 := by
            rw [ht2]
            field_simp
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hExpSquare (by positivity)
      calc
        _ ≤ 2 * (s * D) := by nlinarith only [mul_le_mul_of_nonneg_left hSum hs.le]
        _ ≤ (8 / κ ^ 2) * Real.exp t := hLin
        _ ≤ _ := by rw [add_mul, one_mul]; exact le_add_of_nonneg_left (Real.exp_pos t).le
    · exact (Real.one_le_exp ht).trans
        (le_mul_of_one_le_left (Real.exp_pos t).le (le_add_of_nonneg_right (by positivity)))
  let A := (ρ ^ (2 * i.1 + 2) / ((2 * i.1 + 2).factorial : ℝ)) *
    s ^ (i.1 + jetWordOrder i.2.1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hDisc : hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 ⟨2 * i.1 + 2, i.2⟩ =
      A / s * Real.exp (2 * t) := by
    have hSqrt : (Real.sqrt s) ^ (2 * i.1 + 2) = s ^ (i.1 + 1) := by
      rw [show 2 * i.1 + 2 = 2 * (i.1 + 1) by omega, pow_mul, Real.sq_sqrt hs.le]
    simp only [hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, mul_pow ρ, hSqrt,
      jetPositionWeight, A, pow_succ s, pow_add s, t, D, y]
    rw [show 2 * κ * Real.sqrt (s * (jetPositionDiameter (Fin.cons 0 i.2.2) : ℝ)) =
      2 * (κ * Real.sqrt (s * (jetPositionDiameter (Fin.cons 0 i.2.2) : ℝ))) by ring]
    field_simp
  simp only [sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
    sourceRGRawSourceWeight, jetPositionWeight, zero_mul, Real.exp_zero, mul_one]
  change A * m * Real.exp t ≤ _
  rw [hDisc]
  calc
    _ ≤ A * ((1 + 8 / κ ^ 2) * Real.exp t) * Real.exp t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMoment hA) (Real.exp_pos t).le
    _ = _ := by rw [mul_assoc A, mul_assoc (1 + 8 / κ ^ 2), ← Real.exp_add, ← two_mul]; field_simp

/-- A centered kernel with absolute disc mass gives its physical
weighted remainder coordinates with a quantitative norm bound. -/
theorem sourceRGRawRemainderState_of_discMass
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) :
    let mass (i : HmsosSampledSourceCoefficient) :=
      hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖
    Summable mass →
    ∃ v : SourceRGRawSourceSpace,
      (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        U (2 * i.1 + 2) i.2.1 i.2.2) ∧
      ‖v‖ ≤ (s * (1 + 8 / κ ^ 2)) * ∑' i, mass i := by
  intro mass hMass
  let idx (i : SourceRGRawSourceIndex) : HmsosSampledSourceCoefficient := ⟨2 * i.1 + 2, i.2⟩
  have hIdx : Function.Injective idx := by
    intro i j h
    have hDegree := congrArg Sigma.fst h
    obtain ⟨k, z⟩ := i
    obtain ⟨l, w⟩ := j
    dsimp only [idx] at hDegree
    obtain rfl : k = l := by omega
    exact congrArg (Sigma.mk k) (Sigma.mk.inj h).2.eq
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ s
  let v (i : SourceRGRawSourceIndex) : ℂ := (w i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2
  have hw (i : SourceRGRawSourceIndex) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight sourceRGRawSourceWeight
      jetPositionWeight
    split <;> positivity
  let C := s * (1 + 8 / κ ^ 2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hNorm (i : SourceRGRawSourceIndex) : ‖v i‖ ≤ C * mass (idx i) := by
    dsimp only [v, mass, idx]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (sourceRGRawAnchoredRemainderWeight_le_discWeight hκ hρ hs i) (norm_nonneg _)
  have hNormSum := ((hMass.comp_injective hIdx).mul_left C).of_nonneg_of_le (fun i => norm_nonneg (v i)) hNorm
  let V : SourceRGRawSourceSpace := ⟨v, memℓp_gen (by simpa using hNormSum)⟩
  refine ⟨V, fun _ => rfl, ?_⟩
  rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  change (∑' i, ‖v i‖) ≤ C * ∑' i, mass i
  rw [← tsum_mul_left]
  exact hNormSum.tsum_le_tsum_of_inj idx hIdx (fun i _ => mul_nonneg hC
    (mul_nonneg (by unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight; positivity)
      (norm_nonneg _))) hNorm (hMass.mul_left C)

/-- The bare and defect masses build the corresponding states in the
same physical chart. The defect uses the selected cold scale. -/
theorem hmsosSampledOneSourceInitialAt_of_centeredDiscMass
    (D : AdaptedInfraredCutoffData) {κ ρ B d : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (bare U : SourceRGRawKernel)
    (hBareDegree : ∀ n, n ≠ 2 → ∀ α z, bare n α z = 0) :
    let s := infraredScale D.shell 0
    let weight := hmsosSampledSourceDiscWeight (2 * κ) ρ s 0
    let mass (V : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :=
      weight i * ‖V i.1 i.2.1 i.2.2‖
    let factor := s * (1 + 8 / κ ^ 2)
    Summable (mass bare) →
    factor * (∑' i, mass bare i) ≤ B →
    Summable (mass (sourceRGRawSub U bare)) →
    factor * (∑' i, mass (sourceRGRawSub U bare) i) ≤ B * d →
    Nonempty (HmsosSampledOneSourceInitialAt D κ ρ B d U) := by
  intro s weight mass factor hBare hBareBound hDefect hDefectBound
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨v, hv, hVnorm⟩ := sourceRGRawRemainderState_of_discMass hκ hρ hs bare hBare
  obtain ⟨w, hw, hWnorm⟩ :=
    sourceRGRawRemainderState_of_discMass hκ hρ hs (sourceRGRawSub U bare) hDefect
  refine ⟨⟨bare, v, v + w, hv, hBareDegree, hVnorm.trans hBareBound, ?_, ?_⟩⟩
  · intro i
    change v i + w i = _
    rw [hv, hw, ← mul_add]
    simp only [sourceRGRawSub, add_sub_cancel]
    rfl
  · have h : v + w - v = w := add_sub_cancel_left ..
    rw [h]
    exact hWnorm.trans hDefectBound

end TiltedIsing.Impl.RG
