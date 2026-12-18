-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootFrame
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPhysicalSeed
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import Mathlib.Tactic

/-! # The cost half of the presentation bridge 

`StagedMixedTupleRead` (`FiniteWindowStagedBaseTuple`) asks, for the mixed connected tuple of
a direction term `t₀` and base-vertex terms `τ₁, …, τ_r`, for a list of terms with the value of the
tuple on the mask and a weighted cost at most `c_r · mass_j(t₀) · ∏_k ‖coeff_k‖ stagedOrdinaryMass_k`.
Here the *cost half* is proved: the retained-subset coefficient measures `ν_K = K.coefficient …` of
the tuple `(t₀, τ)` (root `t₀`, the order factor `(r+1)⁻¹ ∏ coeff`, no source slots) have finite
variation and satisfy the weighted bound `stagedMixedTuple_costHalf`, a direct application of
`stagedRootFrameTuple_mass_atRatio` (the *root-frame* coefficient, `stagedRootFrameGeometry`,
replaces the anchored `K.coefficient`, whose plain word is the word of an anchored kernel and does not
read the mixed tuple on coordinates of nonzero momentum; the bound is the same) with leg weight `a = H √(201/400)` and reserve `A = H`
(`stagedReserve_le`), the anchored variation dominating the total variation
(`stagedAnchoredVariation_ge`), and the arithmetic `stagedTuple_cost_algebra`. The *value half*
(that the mask coordinates of the mixed cumulant are the sum over `K` of the plain words of the
kernels `ν_K`) is NOT proved here. -/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The anchored variation dominates the total variation (PROVEN; the Steiner weight is `≥ 1`). -/
theorem stagedAnchoredVariation_ge (w : Window) {κ : ℝ} (hκ : 0 ≤ κ) (s : ℝ) (hs : 0 < s)
    {f : ℕ} (hf : 0 < f) (U : VM f 0) :
    U.variation Set.univ ≤ stagedAnchoredVariation w κ s hs U := by
  letI : Fact (0 < s * ((packet7InitialRadius w.D / 2) * w.L)) :=
    ⟨mul_pos hs (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  haveI : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, hf⟩⟩
  unfold stagedAnchoredVariation
  calc U.variation Set.univ = ∫⁻ _, (1 : ℝ≥0∞) ∂U.variation := by simp
    _ ≤ _ := lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le _ κ hκ _

theorem stagedOrdinaryMass_ge (w : Window) (H : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (j : ℕ) {f : ℕ}
    (hf : 0 < f) (dirs : Fin f → List (Fin 2)) (U : VM f 0) :
    ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ f * (stagedScale j) ^ ordinaryJetOrder dirs) *
      ENNReal.ofReal (((stagedScale j) ^ 2)⁻¹) * U.variation Set.univ ≤
      stagedOrdinaryMass w H κ j dirs U := by
  unfold stagedOrdinaryMass
  gcongr
  exact stagedAnchoredVariation_ge w hκ _ (stagedScale_pos j) hf U

/-- The arithmetic of the tuple cost (PROVEN): the right-hand side of the rooted tuple bound with
the order factor `(r+1)⁻¹ ∏ c_k` equals `c_r` times the product of the vertex costs, the `r` non-root
vertices carrying the extra `(R²)⁻¹`. -/
theorem stagedTuple_cost_algebra {r : ℕ} (hr : 0 < r) (f o : Fin (r + 1) → ℕ)
    (c : Fin (r + 1) → ℂ) (TV : Fin (r + 1) → ℝ≥0∞) {H R B Γ : ℝ} (hH : 0 ≤ H) (hR : 0 < R)
    (hB : 0 < B) (hΓ : 0 < Γ) :
    (∏ k, TV k) * (‖((r + 1 : ℂ)⁻¹ * ∏ k, c k) * (r.factorial : ℂ)⁻¹‖ₑ *
        ENNReal.ofReal ((Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, o k) / R ^ (2 * r)) *
        ENNReal.ofReal (((r - 1).factorial : ℝ) / 4 ^ (r + 1) * (B / Γ) ^ r * H ^ (∑ k, f k))) =
      ENNReal.ofReal (stagedTupleConst B Γ r) *
        ((‖c 0‖ₑ * (ENNReal.ofReal ((H * Real.sqrt R) ^ (f 0) * R ^ (o 0)) * TV 0)) *
          ∏ k : Fin r, (‖c k.succ‖ₑ * (ENNReal.ofReal ((H * Real.sqrt R) ^ (f k.succ) *
            R ^ (o k.succ)) * ENNReal.ofReal ((R ^ 2)⁻¹) * TV k.succ))) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hfac : (r.factorial : ℝ) = r * ((r - 1).factorial : ℝ) := by
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    simp [Nat.factorial_succ]
  -- split the products over `Fin (r+1)` at the root
  have hprodTV : ∏ k, TV k = TV 0 * ∏ k : Fin r, TV k.succ := Fin.prod_univ_succ _
  have hprodc : ∏ k, ‖c k‖ₑ = ‖c 0‖ₑ * ∏ k : Fin r, ‖c k.succ‖ₑ := Fin.prod_univ_succ _
  have hprodE : ∏ k, ENNReal.ofReal ((H * Real.sqrt R) ^ (f k) * R ^ (o k)) =
      ENNReal.ofReal ((H * Real.sqrt R) ^ (f 0) * R ^ (o 0)) *
        ∏ k : Fin r, ENNReal.ofReal ((H * Real.sqrt R) ^ (f k.succ) * R ^ (o k.succ)) :=
    Fin.prod_univ_succ _
  have hpow : ((H * Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, o k) : ℝ) =
      ∏ k, ((H * Real.sqrt R) ^ (f k) * R ^ (o k)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hE : ENNReal.ofReal ((H * Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, o k)) =
      ∏ k, ENNReal.ofReal ((H * Real.sqrt R) ^ (f k) * R ^ (o k)) := by
    rw [hpow, ENNReal.ofReal_prod_of_nonneg]
    intro k _
    positivity
  have hnorm : ‖((r + 1 : ℂ)⁻¹ * ∏ k, c k) * (r.factorial : ℂ)⁻¹‖ₑ =
      ENNReal.ofReal (1 / (((r : ℝ) + 1) * (r.factorial : ℝ))) * ∏ k, ‖c k‖ₑ := by
    have h1 : ‖((r + 1 : ℂ)⁻¹ * ∏ k, c k) * (r.factorial : ℂ)⁻¹‖ =
        (1 / (((r : ℝ) + 1) * (r.factorial : ℝ))) * ∏ k, ‖c k‖ := by
      rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_prod]
      have e1 : ‖(r + 1 : ℂ)‖ = (r : ℝ) + 1 := by
        rw [show (r + 1 : ℂ) = ((r + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      have e2 : ‖(r.factorial : ℂ)‖ = (r.factorial : ℝ) := Complex.norm_natCast _
      rw [e1, e2]
      field_simp
    rw [← ofReal_norm, h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg
      (fun k _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have hscale : (Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, o k) / R ^ (2 * r) * H ^ (∑ k, f k) =
      ((H * Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, o k)) * ((R ^ 2)⁻¹) ^ r := by
    rw [mul_pow, pow_mul, inv_pow]
    ring
  set x : ℝ := (Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, o k) / R ^ (2 * r) with hx
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ ((r - 1).factorial : ℝ) / 4 ^ (r + 1) * (B / Γ) ^ r * H ^ (∑ k, f k) := by
    positivity
  have hreal : 1 / (((r : ℝ) + 1) * (r.factorial : ℝ)) *
      (x * (((r - 1).factorial : ℝ) / 4 ^ (r + 1) * (B / Γ) ^ r * H ^ (∑ k, f k))) =
      stagedTupleConst B Γ r * (((H * Real.sqrt R) ^ (∑ k, f k) * R ^ (∑ k, o k)) *
        ((R ^ 2)⁻¹) ^ r) := by
    rw [← hscale]
    unfold stagedTupleConst
    rw [hfac]
    have hf0 : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hreal' : ENNReal.ofReal (1 / (((r : ℝ) + 1) * (r.factorial : ℝ))) *
      (ENNReal.ofReal x * ENNReal.ofReal (((r - 1).factorial : ℝ) / 4 ^ (r + 1) * (B / Γ) ^ r *
        H ^ (∑ k, f k))) =
      ENNReal.ofReal (stagedTupleConst B Γ r) *
        ((∏ k, ENNReal.ofReal ((H * Real.sqrt R) ^ (f k) * R ^ (o k))) *
          ENNReal.ofReal ((R ^ 2)⁻¹) ^ r) := by
    rw [← ENNReal.ofReal_mul hx0, ← ENNReal.ofReal_mul (by positivity), hreal, ← hE,
      ENNReal.ofReal_mul (by unfold stagedTupleConst; positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
  calc _ = (∏ k, TV k) * (∏ k, ‖c k‖ₑ) * (ENNReal.ofReal (1 / (((r : ℝ) + 1) * (r.factorial : ℝ))) *
        (ENNReal.ofReal x * ENNReal.ofReal (((r - 1).factorial : ℝ) / 4 ^ (r + 1) * (B / Γ) ^ r *
          H ^ (∑ k, f k)))) := by rw [hnorm]; ring
    _ = (∏ k, TV k) * (∏ k, ‖c k‖ₑ) * (ENNReal.ofReal (stagedTupleConst B Γ r) *
        ((∏ k, ENNReal.ofReal ((H * Real.sqrt R) ^ (f k) * R ^ (o k))) *
          ENNReal.ofReal ((R ^ 2)⁻¹) ^ r)) := by rw [hreal']
    _ = _ := by
        rw [hprodTV, hprodc, hprodE]
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- The reserve of the rooted tuple bound is paid by the halving (PROVEN): for `H ≥ 20 √A_word`,
`Γ ≤ A_word` and `a = H √(201/400)`, `a + 4 √Γ ≤ H`. -/
theorem stagedReserve_le {H Γ : ℝ} (hΓ : Γ ≤ 16 * (768 / Real.pi ^ 2))
    (hH : 20 * Real.sqrt stagedWordConst ≤ H) :
    H * Real.sqrt (201 / 400) + 4 * Real.sqrt Γ ≤ H := by
  have hW : stagedWordConst = 16 * (768 / Real.pi ^ 2) := by
    unfold stagedWordConst stagedCovConst; rfl
  have hs1 : Real.sqrt Γ ≤ Real.sqrt stagedWordConst := by
    rw [hW]; exact Real.sqrt_le_sqrt hΓ
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  have hs2 : Real.sqrt (201 / 400) ≤ 4 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg Γ, Real.sqrt_nonneg stagedWordConst]

/-- **The cost half of the presentation bridge** (PROVEN): the rooted tuple bound
`stagedRootFrameTuple_mass_atRatio`, for the root `t₀` and the base-vertex terms `τ`, with the order
factor `(r+1)⁻¹ ∏ coeff` and the leg weight `a = H √(201/400)`, reserve `A = H`: the retained-subset
coefficient measures `ν_K` have finite variation and the weighted sum of their total variations is
at most the cost bound of `StagedMixedTupleRead`. -/
theorem stagedMixedTuple_costHalf {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ Γ ≤ 16 * (768 / Real.pi ^ 2) ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) (hL : 0 < L)
      (N : ℕ) (H κ : ℝ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      letI : Fact (0 < packet7InitialRadius w.D / 2 * L) :=
        ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ ((2 : ℝ) ^ j)⁻¹ * L → 20 * Real.sqrt stagedWordConst ≤ H →
      0 ≤ κ → ∀ (r : ℕ), 0 < r → ∀ (t₀ : StagedTerm w) (τ : Fin r → StagedTerm w),
      let tt : Fin (r + 1) → StagedTerm w := Fin.cons t₀ τ
      let ν (K : NativePositionRetainedSubset (fun k => (tt k).f) (fun k => (tt k).β)) :=
        K.coefficient (stagedRootFrameGeometry (selectedTorusGeometryAtRatio w.D (zAt w g j) j L)) 0
          (fun k => (tt k).dirs) (src := fun _ => 0) (fun i : Fin 0 => i.elim0)
          (fun k => (tt k).kernel) (fun _ => 1) ((r + 1 : ℂ)⁻¹ * ∏ k, (tt k).coeff)
      (∀ K, IsFiniteMeasure (ν K).variation) ∧
      (∑' K, ENNReal.ofReal ((H * Real.sqrt (201 / 400) * Real.sqrt (stagedScale j)) ^ K.degree *
          (stagedScale j) ^ ordinaryJetOrder (K.directions fun k => (tt k).dirs)) *
            (ν K).variation Set.univ) ≤
        ENNReal.ofReal (stagedTupleConst B Γ r) * (t₀.mass H j *
          ∏ k, (‖(τ k).coeff‖ₑ * stagedOrdinaryMass w H κ j (τ k).dirs (τ k).kernel)) := by
  obtain ⟨B, Γ, hB, hΓ, hΓ', hTuple⟩ := stagedRootFrameTuple_mass_atRatio P
  refine ⟨B, Γ, hB, hΓ, hΓ', ?_⟩
  intro i g j L hL N H κ w hz hside hH hκ r hr t₀ τ tt ν
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  have hDirs : ∀ k l, (((tt k).dirs l).length) ≤ 2 := fun k l => (tt k).dirs_len l
  have hf : ∀ k, 0 < (tt k).f := fun k => lt_of_lt_of_le zero_lt_two (tt k).two_le
  have hFin : ∀ k, IsFiniteMeasure ((tt k).kernel).variation := fun k => (tt k).finite_variation
  obtain ⟨hfin, hsum⟩ := hTuple i (zAt w g j) j L hL hz hside (H * Real.sqrt (201 / 400)) H
    (by positivity) (r := r) (m := 0) (f := fun k => (tt k).f) (src := fun _ => 0)
    (fun k => (tt k).β) hr (stagedReserve_le hΓ' hH) 0 (fun k => (tt k).dirs)
    (fun i : Fin 0 => i.elim0) (fun k => (tt k).kernel) ((r + 1 : ℂ)⁻¹ * ∏ k, (tt k).coeff)
    hDirs hf hFin
  refine ⟨hfin, hsum.trans ?_⟩
  have halg := stagedTuple_cost_algebra hr (fun k => (tt k).f)
    (fun k => ordinaryJetOrder ((tt k).dirs)) (fun k => (tt k).coeff)
    (fun k => ((tt k).kernel).variation Set.univ) (H := H) (R := stagedScale j) (B := B) (Γ := Γ)
    hH0 (stagedScale_pos j) hB (by linarith)
  refine le_of_eq_of_le halg ?_
  refine mul_le_mul' le_rfl (mul_le_mul' ?_ ?_)
  · exact le_of_eq rfl
  · refine Finset.prod_le_prod' fun k _ => ?_
    simp only [tt, Fin.cons_succ]
    gcongr
    exact stagedOrdinaryMass_ge w H hκ j (lt_of_lt_of_le zero_lt_two (τ k).two_le) (τ k).dirs (τ k).kernel

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
