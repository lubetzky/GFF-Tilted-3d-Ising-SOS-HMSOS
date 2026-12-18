-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteHistory
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledDisplacementReserve
import Mathlib.Tactic

/-! # Spatial reserve of carried marked rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem witnessEndpoint_sampledAnchorWeight_rescale
    (Γ : AddSubgroup (ℤ × ℤ)) {l : ℕ} (anchor : Q[Γ]) (row : Fin l → JetLeg × Q[Γ])
    (κ ρ : ℝ) {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s) :
    s ^ 2 * witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor l row =
      (Real.sqrt (s / s₀) ^ l * (s / s₀) ^ (∑ i, (row i).1.2.order)) *
        (s₀ ^ 2 * witnessEndpointSampledRetainedAnchorWeight Γ
          (κ * Real.sqrt (s / s₀)) ρ s₀ anchor l row) := by
  have hr : 0 ≤ s / s₀ := div_nonneg hs.le hs₀.le
  have hscale : s / s₀ * s₀ = s := div_mul_cancel₀ _ hs₀.ne'
  have hroot (d : ℝ) :
      Real.sqrt (s * d) = Real.sqrt (s / s₀) * Real.sqrt (s₀ * d) := by
    rw [← Real.sqrt_mul hr, ← mul_assoc, hscale]
  have hfield : Real.sqrt s = Real.sqrt (s / s₀) * Real.sqrt s₀ := by
    rw [← Real.sqrt_mul hr, hscale]
  have hcancel {r : ℝ} (h : r ≠ 0) (a b : ℝ) :
      r ^ 2 * (r ^ 2)⁻¹ * a * b = a * b := by
    rw [mul_inv_cancel₀ (pow_ne_zero _ h), one_mul]
  unfold witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
  rw [← mul_assoc (s ^ 2), ← mul_assoc (s₀ ^ 2), ← mul_assoc (s ^ 2), ← mul_assoc (s₀ ^ 2),
    hcancel hs.ne', hcancel hs₀.ne', hroot, ← mul_assoc κ]
  simp only [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hs₀.le, Finset.prod_pow_eq_pow_sum]
  have hderiv (d : ℕ) : s ^ d = (s / s₀) ^ d * s₀ ^ d := by
    rw [← mul_pow, hscale]
  rw [hfield, hderiv, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg (s / s₀))]
  rw [show ‖ρ‖ * (Real.sqrt (s / s₀) * ‖Real.sqrt s₀‖) =
    Real.sqrt (s / s₀) * (‖ρ‖ * ‖Real.sqrt s₀‖) by ring, mul_pow]
  ring

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. A row carried without contractions to a scale at
most half its creation scale has a fresh displacement reserve. The
line shift uses this reserve while the later row keeps the full spatial
exponent. The degree and derivative rescalings are kept explicit. The
bound applies to arbitrary supports in the finite quotient. -/
theorem witnessEndpoint_sampledCarriedRowDisplacement_le
    (Γ : AddSubgroup (ℤ × ℤ)) {l : ℕ} (anchor : Q[Γ]) (row : Fin l → JetLeg × Q[Γ])
    (i : Fin l) {κ ρ s₀ s : ℝ} (hκ : 0 < κ) (hs₀ : 0 < s₀) (hs : 0 < s)
    (hle : s ≤ s₀ / 2) :
    ∃ v : ℤ × ℤ, (v : Q[Γ]) = (row i).2 - anchor ∧
      ‖rgIntegerDisplacement v‖ = finiteVolumeJetDistance Γ ((row i).2 - anchor) ∧
      let d := momentumNorm (rgIntegerDisplacement v)
      s ^ 2 * witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor l row *
          (s * d * Real.exp ((κ / 16) * Real.sqrt (s * d))) ≤
        (256 / κ ^ 2) * (s / s₀) *
          (Real.sqrt (s / s₀) ^ l * (s / s₀) ^ (∑ j, (row j).1.2.order)) *
          (s₀ ^ 2 * witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s₀ anchor l row) := by
  have hr : s / s₀ ≤ 1 / 2 := (div_le_iff₀ hs₀).mpr (by linarith)
  have hroot : Real.sqrt (s / s₀) ≤ 3 / 4 :=
    (Real.sqrt_le_left (by norm_num)).mpr (hr.trans (by norm_num))
  have hgap : κ / 16 * Real.sqrt 2 < κ - κ * Real.sqrt (s / s₀) := by
    have h₂ : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ κ / 16 by positivity),
      mul_le_mul_of_nonneg_left hroot hκ.le]
  obtain ⟨v, hv, hdist, hmoment⟩ := witnessEndpoint_sampledRowDisplacementReserve Γ anchor row i
    (ρ := ρ) (show 0 ≤ κ / 16 by positivity) hgap hs₀ hs.le (by linarith)
  refine ⟨v, hv, hdist, ?_⟩
  intro d
  let a := Real.sqrt (s / s₀) ^ l * (s / s₀) ^ (∑ j, (row j).1.2.order)
  let gap := κ - κ * Real.sqrt (s / s₀) - κ / 16 * Real.sqrt 2
  have hgap' : κ / 8 ≤ gap := by
    have h₂ : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    dsimp only [gap]
    linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ κ / 16 by positivity),
      mul_le_mul_of_nonneg_left hroot hκ.le]
  have hconst : 4 / gap ^ 2 ≤ 256 / κ ^ 2 := by
    have hp : 0 < gap := (show 0 < κ / 8 by positivity).trans_le hgap'
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hκ)).mpr
    have hsq := pow_le_pow_left₀ (show 0 ≤ κ / 8 by positivity) hgap' 2
    nlinarith only [hsq]
  have hW : 0 ≤ witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s₀ anchor l row := by
    unfold witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  rw [witnessEndpoint_sampledAnchorWeight_rescale Γ anchor row κ ρ hs₀ hs]
  change (a * (s₀ ^ 2 * _)) * _ ≤ _
  calc
    _ = (a * s₀ ^ 2) *
        (witnessEndpointSampledRetainedAnchorWeight Γ (κ * Real.sqrt (s / s₀)) ρ s₀
          anchor l row * (s * d * Real.exp ((κ / 16) * Real.sqrt (s * d)))) := by ring
    _ ≤ (a * s₀ ^ 2) * ((4 / gap ^ 2) * (s / s₀) *
        witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s₀ anchor l row) := by
      exact mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ ≤ (a * s₀ ^ 2) * ((256 / κ ^ 2) * (s / s₀) *
        witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s₀ anchor l row) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) hW)
        (by positivity)
    _ = _ := by dsimp only [a]; ring

/-- The field rescaling in the sampled shell budget is bounded uniformly
by the allowed relative change of normalization. -/
theorem witnessEndpoint_sampledFieldRescale_norm_sq_le_of_normalization
    {D : AdaptedInfraredCutoffData} (g : SourceRGNormalizedShells)
    (Zref : ℕ → ℝ) (hZref : ∀ j, 0 < Zref j)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D g
      (fun a => (Zref (a + 1) : ℂ) / (Zref a : ℂ))
      H lo P) (a : ℕ) :
    let Z := Zref
    ‖(Real.sqrt (Z a / Z (a + 1)) : ℂ)‖ ^ 2 ≤ 96 / 95 := by
  intro Z
  have hZ (b : ℕ) : 0 < Z b := hZref b
  have h := (hbudget.2.1 a).1.trans (P.epsilon_le.trans (min_le_left _ _))
  change ‖(Z (a + 1) : ℂ) / (Z a : ℂ) - 1‖ ≤ 1 / 96 at h
  rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  have hlow : (95 / 96 : ℝ) ≤ Z (a + 1) / Z a := by linarith [(abs_le.mp h).1]
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity [hZ a, hZ (a + 1)])]
  exact (div_le_iff₀ (hZ _)).mpr (by
    have h := (le_div_iff₀ (hZ a)).mp hlow
    linarith)

/-- The field-rescaling bound specialized to a matched output. -/
theorem witnessEndpoint_sampledFieldRescale_norm_sq_le
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun a => (O.referenceNormalization (a + 1) : ℂ) / (O.referenceNormalization a : ℂ))
      H lo P) (a : ℕ) :
    let Z := O.referenceNormalization
    ‖(Real.sqrt (Z a / Z (a + 1)) : ℂ)‖ ^ 2 ≤ 96 / 95
    := witnessEndpoint_sampledFieldRescale_norm_sq_le_of_normalization
      O.normalizedShells O.referenceNormalization O.referenceNormalization_pos H lo P hbudget a

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. On the sampled member the pairless carry of a
positive-degree row keeps its anchored coordinates. At `j > k`
its full later weight, with the extra displacement for an internal
line, is controlled by its mass at the creation scale `k`.
The factor `(24 / 95) ^ (j - k)` includes the field rescalings and the
line displacement. No bound on the number or location of fields is
needed. -/
theorem witnessEndpoint_sampledMemberCarriedRowDisplacement_le
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun a => (O.referenceNormalization (a + 1) : ℂ) / (O.referenceNormalization a : ℂ))
      H lo P)
    (Γ : AddSubgroup (ℤ × ℤ)) {l : ℕ} (hl : 2 ≤ l)
    (anchor : Q[Γ]) (row : Fin l → JetLeg × Q[Γ]) (i : Fin l)
    {κ ρ : ℝ} (hκ : 0 < κ) (j k : ℕ) (hkj : k < j) (z : ℂ) :
    let s := infraredScale D.shell
    let Z := O.referenceNormalization
    let t (a : ℕ) : ℂ := Real.sqrt (Z a / Z (a + 1))
    let carried := ((∏ a : Fin (j - k), t (k + a.val)) ^ l) * z
    ∃ v : ℤ × ℤ, (v : Q[Γ]) = (row i).2 - anchor ∧
      ‖rgIntegerDisplacement v‖ = finiteVolumeJetDistance Γ ((row i).2 - anchor) ∧
      let d := momentumNorm (rgIntegerDisplacement v)
      (s j) ^ 2 * witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j) anchor l row *
          ‖carried‖ * (s j * d * Real.exp ((κ / 16) * Real.sqrt (s j * d))) ≤
        (256 / κ ^ 2) * (24 / 95 : ℝ) ^ (j - k) *
          ((s k) ^ 2 * witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s k) anchor l row *
            ‖z‖) := by
  intro s Z t carried
  let n := j - k
  have hs (a : ℕ) : 0 < s a := div_pos D.shell.dStar.property (by positivity)
  have hsEq : s j = s k * (1 / 2 : ℝ) ^ n := by
    have hsplit : j = k + n := (Nat.add_sub_of_le hkj.le).symm
    unfold s infraredScale
    conv_lhs => rw [hsplit, pow_add]
    rw [div_pow, one_pow, div_mul_eq_div_div, div_eq_mul_inv (_ / _), one_div]
  have hratio : s j / s k = (1 / 2 : ℝ) ^ n := by
    rw [hsEq, mul_comm, mul_div_cancel_right₀ _ (hs k).ne']
  have hn : 1 ≤ n := by dsimp only [n]; omega
  have hratioHalf : s j / s k ≤ 1 / 2 := by
    rw [hratio]
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) hn
  obtain ⟨v, hv, hdist, hrow⟩ := witnessEndpoint_sampledCarriedRowDisplacement_le Γ anchor row i
    (ρ := ρ) hκ (hs k) (hs j) (by
      have h := (div_le_iff₀ (hs k)).mp hratioHalf
      linarith)
  refine ⟨v, hv, hdist, ?_⟩
  intro d
  have ht (a : ℕ) : ‖t a‖ ^ 2 ≤ 96 / 95 := by
    exact witnessEndpoint_sampledFieldRescale_norm_sq_le O H lo P hbudget a
  let b := ‖∏ a : Fin n, t (k + a.val)‖
  let r := s j / s k
  have hr : 0 ≤ r := div_nonneg (hs j).le (hs k).le
  have hb : b ^ 2 ≤ (96 / 95 : ℝ) ^ n := by
    dsimp only [b]
    rw [norm_prod, ← Finset.prod_pow]
    exact (Finset.prod_le_prod₀ (g := fun _ : Fin n => (96 / 95 : ℝ))
      (fun _ _ => sq_nonneg _) (fun a _ => ht (k + a.val))).trans_eq
      (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hfield : (Real.sqrt r * b) ^ 2 ≤ (48 / 95 : ℝ) ^ n := by
    rw [mul_pow, Real.sq_sqrt hr]
    refine (mul_le_mul_of_nonneg_left hb hr).trans_eq ?_
    rw [show r = (1 / 2 : ℝ) ^ n from hratio, ← mul_pow]
    norm_num
  have hfieldLe : Real.sqrt r * b ≤ 1 := by
    have h := hfield.trans (pow_le_one₀ (by norm_num) (by norm_num))
    nlinarith only [h]
  have hdegree : (Real.sqrt r * b) ^ l ≤ (48 / 95 : ℝ) ^ n :=
    (pow_le_pow_of_le_one (by dsimp only [b]; positivity) hfieldLe hl).trans hfield
  have hderiv : r ^ (∑ a, (row a).1.2.order) ≤ 1 :=
    pow_le_one₀ hr (hratioHalf.trans (by norm_num))
  let W := (s k) ^ 2 * witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s k) anchor l row
  have hW : 0 ≤ W := by
    unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hgain : r * ((Real.sqrt r * b) ^ l * r ^ (∑ a, (row a).1.2.order)) ≤
      (24 / 95 : ℝ) ^ n := by
    calc
      _ ≤ r * ((48 / 95 : ℝ) ^ n * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul hdegree hderiv (by positivity) (by positivity)) hr
      _ = _ := by
        rw [mul_one, show r = (1 / 2 : ℝ) ^ n from hratio, ← mul_pow]
        norm_num
  calc
    _ = ((s j) ^ 2 * witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j) anchor l row *
        (s j * d * Real.exp ((κ / 16) * Real.sqrt (s j * d)))) * (b ^ l * ‖z‖) := by
      rw [show ‖carried‖ = b ^ l * ‖z‖ by simp only [carried, b, n, norm_mul, norm_pow]]
      ring
    _ ≤ ((256 / κ ^ 2) * r * (Real.sqrt r ^ l * r ^ (∑ a, (row a).1.2.order)) * W) *
        (b ^ l * ‖z‖) := mul_le_mul_of_nonneg_right hrow (by dsimp only [b]; positivity)
    _ = (256 / κ ^ 2) * (r * ((Real.sqrt r * b) ^ l * r ^ (∑ a, (row a).1.2.order))) *
        (W * ‖z‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgain (by positivity)) (mul_nonneg hW (norm_nonneg _))

end TiltedIsing.Impl.Transfer
