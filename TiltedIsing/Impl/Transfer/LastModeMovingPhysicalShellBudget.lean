-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingPeriodGeometry
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedDatumTransport
import Mathlib.Tactic

/-! # A common Gram cost and line bound on the physical shifted grids -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The common Gram normalization on the physical shifted grids. The
shape and stopping bounds fix the reciprocal-grid counting constant
before the character, dispersion and shell are chosen. -/
@[expose] noncomputable def lastMode_physicalShellGramCost (H I cstar c₁ cΓ : ℝ) : ℝ :=
  let b := (4 * H)⁻¹
  let F := (4 / b ^ 2) * (2 * (4 * H) / Real.pi + cstar⁻¹) ^ 2
  max cΓ (F * I ^ 2 * c₁ * (2 * I) ^ 4)

/-- Lower the exponent of a planar shell line weight while keeping the
same shell multiplier and Gram normalization. -/
theorem lastMode_sourceShellBounds_weakenWeight
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ κ₀ c₁ cΓ : ℝ}
    {g : Fin 2 → (ℝ × ℝ) → ℂ}
    (hκ : 0 ≤ κ) (hweight : κ ≤ κ₀)
    (h : SourceRGShellBounds D j κ₀ c₁ cΓ g) :
    SourceRGShellBounds D j κ c₁ cΓ g := by
  obtain ⟨S⟩ := h.1.2
  let s := infraredScale D.shell j
  have hw (z : ℤ × ℤ) : jetKernelOneStepLineWeight κ s z ≤
      jetKernelOneStepLineWeight κ₀ s z := by
    unfold jetKernelOneStepLineWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hweight (Real.sqrt_nonneg _))
  have hmajor (l m : JetLeg) (z : ℤ × ℤ) :
      ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z ≤
      ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ₀ s z :=
    mul_le_mul_of_nonneg_left (hw z) (norm_nonneg _)
  have hsum (l m : JetLeg) : Summable (fun z =>
      ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) :=
    (S.line_summable l m).of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (hmajor l m)
  refine ⟨⟨h.1.1, ⟨?_⟩⟩, h.2⟩
  exact { S with
    kappa_nonneg := hκ
    line_summable := hsum
    line_bound := fun l m =>
      ((hsum l m).tsum_le_tsum (hmajor l m) (S.line_summable l m)).trans (S.line_bound l m) }

/-- The spatially weighted planar lift uses the same Gram normalization
as the quotient. This estimate is available at every planar scale,
including the part of the vacuum density beyond the torus stop
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_liftedShellLine_of_sourceBounds
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ c₁ cΓ cGram : ℝ}
    {g : Fin 2 → (ℝ × ℝ) → ℂ} (hg : SourceRGShellBounds D j κ c₁ cΓ g)
    (hGram : 0 < cGram) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) :
    let s := infraredScale D.shell j
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
    ∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ∧
      (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ (c₁ / cGram) / s ^ 2 := by
  intro s G
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  intro l m
  let a := ((cGram * s) * s ^ (l.2.order + m.2.order))⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he (z : ℤ × ℤ) :
      ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z =
        a * (‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight κ s z) := by
    simp only [G, finiteVolumeBBFLiftedUnitPairing, sub_zero, norm_mul, hτ, one_mul,
      jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, norm_inv, Complex.norm_real,
      norm_pow, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hGram, a,
      mul_inv, pow_add]
    ring
  simp_rw [he]
  refine ⟨(S.line_summable l m).mul_left a, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (S.line_bound l m) ha).trans_eq ?_
  change ((cGram * s) * s ^ (l.2.order + m.2.order))⁻¹ *
    (c₁ * s ^ (l.2.order + m.2.order) / s) = (c₁ / cGram) / s ^ 2
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The physical period basis gives a single unit Gram normalization and
line constant for every shell satisfying the common bulk bounds. The
lifted line is estimated with the reserve still attached, and the
quotient line uses the same Gram normalization. The constants are fixed
before the dispersion, shape, twist and shell are chosen (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem lastMode_physicalShellBudget_of_reservedBounds
    (H I cstar c₁ cΓ : ℝ) (hH : 0 < H) (hI : 1 ≤ I) (hstop : 0 < cstar)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ cGram Λ : ℝ, 0 < cGram ∧ cΓ ≤ cGram ∧ 0 < Λ ∧
      cGram = lastMode_physicalShellGramCost H I cstar c₁ cΓ ∧ Λ = c₁ / cGram ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (k : ℕ) (κ c : ℝ), 0 ≤ c →
      ∀ (g : Fin 2 → (ℝ × ℝ) → ℂ),
      jetWickAdaptedRadius D k < Real.pi →
      SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
      let Γ := torusFirstStepModePeriodLattice T
      let s := infraredScale D.shell k
      cstar ≤ (T.scale : ℝ) * s →
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
      let G := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
      let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ))
      (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ∧
        (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) ∧
      (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) ∧
      ∃ A B : JetLeg × Q[Γ] → E,
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) ∧ (∀ l, ‖A l‖ ≤ 1) ∧ (∀ m, ‖B m‖ ≤ 1) := by
  let b := (4 * H)⁻¹
  let F := (4 / b ^ 2) * (2 * (4 * H) / Real.pi + cstar⁻¹) ^ 2
  let cost := F * I ^ 2 * c₁ * (2 * I) ^ 4
  let cGram := max cΓ cost
  have hb : 0 < b := by dsimp [b]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hGram : 0 < cGram := hcΓ.trans_le (le_max_left _ _)
  refine ⟨cGram, c₁ / cGram, hGram, le_max_left _ _, div_pos hc₁ hGram, rfl, rfl, ?_⟩
  intro T hshape D hD k κ c hc g hr hg τ hτ Γ s hNs J G E
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hN : 0 < (T.scale : ℝ) := by positivity
  let L := max 1 ‖jetAdaptedMomentumInverse D‖
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hLI : L ≤ I := max_le hI hD
  let cost₀ := F * L ^ 2 * c₁ * (2 * L) ^ 4
  have hcost₀ : 0 < cost₀ := by dsimp [cost₀]; positivity
  have hcost : cost₀ ≤ cGram := (show cost₀ ≤ cost from by
    dsimp only [cost₀, cost]
    gcongr).trans (le_max_right _ _)
  obtain ⟨_, hline₀, A, B, hgram₀, hA, hB⟩ :=
    sourceRGShellBounds_quotient_BBF Γ (lastMode_shellPeriodBasis T) (4 * H) b (T.scale : ℝ)
      cstar (by positivity) hb hN hstop (lastMode_shellPeriodBasis_upper T hH.le hshape)
      (lastMode_shellPeriodBasis_lower T hH hshape) τ hτ D k (κ + c) c₁ cΓ g hr hg hNs
  have hcostScale : F * L ^ 2 * c₁ * s * (2 * L) ^ 4 = cost₀ * s := by dsimp [cost₀]; ring
  let J₀ := finiteVolumeJetBBFUnitPairing Γ τ g s (cost₀ * s)
  have hgram₀' (l m : JetLeg × Q[Γ]) : J₀ l m = ⟪A l, B m⟫_ℂ := by
    simpa only [J₀, F, L, ← hcostScale] using hgram₀ l m
  have hline₀' (l m : JetLeg) :
      (∑' z, ‖J₀ (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ (κ + c) s z) ≤
        (c₁ * s / (cost₀ * s)) / s ^ 2 := by
    simpa only [J₀, F, L, ← hcostScale] using hline₀ l m
  let ratio := cost₀ / cGram
  have hratiopos : 0 < ratio := div_pos hcost₀ hGram
  have hratio : ratio ≤ 1 := (div_le_one hGram).mpr hcost
  have hrescale (l m : JetLeg × Q[Γ]) : J l m = (ratio : ℂ) * J₀ l m := by
    dsimp only [J, J₀, finiteVolumeJetBBFUnitPairing]
    split_ifs
    · push_cast
      dsimp [ratio]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hcost₀.ne',
        Complex.ofReal_ne_zero.mpr hGram.ne', Complex.ofReal_ne_zero.mpr hs.ne']
    · simp
  refine ⟨?_, ?_, A, fun m => (ratio : ℂ) • B m, ?_, hA, ?_⟩
  · exact lastMode_liftedShellLine_of_sourceBounds hg hGram τ hτ
  · intro l m
    have hw (z : Q[Γ]) : finiteVolumeJetBBFLineWeight Γ κ s z ≤
        finiteVolumeJetBBFLineWeight Γ (κ + c) s z := by
      unfold finiteVolumeJetBBFLineWeight
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc)
        (Real.sqrt_nonneg _))
    simp only [hrescale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hratiopos,
      mul_assoc, tsum_mul_left]
    have hline : (∑' z, ‖J₀ (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤
        (c₁ * s / (cost₀ * s)) / s ^ 2 := by
      apply le_trans _ (hline₀' l m)
      simp only [tsum_fintype]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hw z) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left hline hratiopos.le).trans_eq ?_
    dsimp [ratio]
    field_simp
  · intro l m
    rw [hrescale, hgram₀', inner_smul_right]
  · intro m
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hratiopos]
    exact (mul_le_of_le_one_right hratiopos.le (hB m)).trans hratio

end TiltedIsing.Impl.Transfer
