-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyFirstStep
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFlavorCounting
import Mathlib.Tactic

/-! # Ordering the repeated-source first-step kernel

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The root may lie on a marked edge even when none of
the ordered fields is at the root. The degree reserve pays for all
permutations in this case, while retaining the nonroot factorial.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Lozenge Dimers
open scoped ENNReal NNReal

local instance generalFamilyOrderedFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem supportSign_norm (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence) :
    ‖initialEndpoint_supportSign sites S‖ = 1 := by
  have hinj : Function.Injective (initialEndpoint_windowTuple sites
      (firstTreeSupportWindowSize sites S)
      (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
    (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
  obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
  unfold initialEndpoint_supportSign
  rw [hσ]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

private theorem orderingCost (n : ℕ) (hn : 0 < n) :
    (2 : ℝ≥0∞)^n *
      ((Nat.factorial n : ℝ≥0∞) * ENNReal.ofReal (1 / (4^n * (Nat.factorial (n-1) : ℝ)))) ≤ 1 := by
  have hfactorial : (Nat.factorial n : ℝ) = n * (Nat.factorial (n-1) : ℝ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.factorial_succ, Nat.succ_sub_one, Nat.cast_mul]
  have hn₂ : (n : ℝ) ≤ 2^n := by exact_mod_cast n.lt_two_pow_self.le
  have hfour : (4 : ℝ)^n = 2^n * 2^n := by
    rw [← mul_pow]
    norm_num
  have hcost : (2 : ℝ)^n * ((Nat.factorial n : ℝ) *
      (1 / (4^n * (Nat.factorial (n-1) : ℝ)))) ≤ 1 := by
    rw [hfactorial, hfour]
    have heq : (2 : ℝ)^n * ((n : ℝ) * (Nat.factorial (n-1) : ℝ) *
        (1 / (2^n * 2^n * (Nat.factorial (n-1) : ℝ)))) = n / 2^n := by
      field_simp
    rw [heq]
    exact (div_le_one (by positivity)).mpr hn₂
  have h := ENNReal.ofReal_le_ofReal hcost
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one] using h

/-- All ordered field labels, positions and repeated marks are bounded by
the anchored support norm at four times the ordered field weight. -/
theorem orderedRepeatedSource_le_rootedSupportSum
    (K : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (sites : ℕ ≃ HexCoord) (p : Fin 2 → ℝ × ℝ) (a c : {x : ℝ // 0 < x})
    (ρ : ℝ≥0) (n : ℕ) (hn : 0 < n) (e : FirstSourceEdge) (z : FieldOccurrence) :
    let W := fun μ => initialEndpoint_fermiKernel
      (fun S => K S μ * initialEndpoint_supportSign sites S) p
    (∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
      let S := Finset.univ.image (initialEndpoint_originalTuple l x)
      ∑' μ : FirstBulkSourceMultiIndex,
        if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then
          ENNReal.ofReal (‖W μ n l x‖ * (c.val/4)^n * (ρ : ℝ)^firstBulkSourceDegree μ *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) /
            (Nat.factorial (n-1) : ℝ)) else 0) ≤
      ∑' S : Finset FieldOccurrence, ∑' μ : FirstBulkSourceMultiIndex,
        if z ∈ firstBulkSourceMarkedSupport S μ then ENNReal.ofReal
          (‖K S μ‖ * c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree μ *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))) else 0 := by
  dsimp only
  let B (S : Finset FieldOccurrence) (μ : FirstBulkSourceMultiIndex) : ℝ≥0∞ :=
    if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then ENNReal.ofReal
      (‖K S μ‖ * c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree μ *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))) else 0
  let q := ENNReal.ofReal (1 / (4^n * (Nat.factorial (n-1) : ℝ)))
  have hterm (l : Fin n → Fin 4) (x : Fin n → HexCoord) (μ : FirstBulkSourceMultiIndex) :
      let v := initialEndpoint_originalTuple l x
      let S := Finset.univ.image v
      (if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then ENNReal.ofReal
        (‖initialEndpoint_fermiKernel (fun U => K U μ * initialEndpoint_supportSign sites U) p n l x‖ *
          (c.val/4)^n * (ρ : ℝ)^firstBulkSourceDegree μ *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) /
          (Nat.factorial (n-1) : ℝ)) else 0) =
        if Function.Injective v then B S μ * q else 0 := by
    dsimp only
    rw [initialEndpoint_fermiKernel_norm]
    by_cases hv : Function.Injective (initialEndpoint_originalTuple l x)
    · have hcard : (Finset.univ.image (initialEndpoint_originalTuple l x)).card = n := by
        rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
      simp only [hv, ite_true, B, norm_mul, supportSign_norm, mul_one, hcard, q]
      split_ifs
      · rw [← ENNReal.ofReal_mul' (by positivity), div_pow]
        congr 1
        ring
      · rw [zero_mul]
    · simp [hv]
  let mass := fun S : Finset FieldOccurrence => ∑' μ : FirstBulkSourceMultiIndex,
    if z ∈ firstBulkSourceMarkedSupport S μ then ENNReal.ofReal
      (‖K S μ‖ * c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree μ *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))) else 0
  change _ ≤ ∑' S, mass S
  have hsupport : (∑' S : Finset FieldOccurrence, if S.card = n then ∑' μ, B S μ else 0) ≤
      ∑' S, mass S := by
    refine ENNReal.tsum_le_tsum fun S => ?_
    split_ifs
    · refine ENNReal.tsum_le_tsum fun μ => ?_
      by_cases hμ : 2 ≤ μ e <;> simp [B, hμ]
    · exact bot_le
  simp_rw [hterm]
  calc
    _ = ∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
        if Function.Injective (initialEndpoint_originalTuple l x) then
          (∑' μ, B (Finset.univ.image (initialEndpoint_originalTuple l x)) μ) * q else 0 := by
      refine tsum_congr fun l => tsum_congr fun x => ?_
      split_ifs <;> simp [*, ENNReal.tsum_mul_right]
    _ = (∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
        if Function.Injective (initialEndpoint_originalTuple l x) then
          ∑' μ, B (Finset.univ.image (initialEndpoint_originalTuple l x)) μ else 0) * q := by
      simp only [← ENNReal.tsum_mul_right]
      refine tsum_congr fun l => tsum_congr fun x => ?_
      by_cases hv : Function.Injective (initialEndpoint_originalTuple l x)
      · simpa only [hv, ite_true] using ENNReal.tsum_mul_right
      · simp only [hv, ite_false, zero_mul]
    _ ≤ ((2 : ℝ≥0∞)^n * ∑' v : Fin n → FieldOccurrence,
        if Function.Injective v then ∑' μ, B (Finset.univ.image v) μ else 0) * q :=
      mul_le_mul' (initialEndpoint_flavor_tsum_le n
        (fun v => if Function.Injective v then ∑' μ, B (Finset.univ.image v) μ else 0)) le_rfl
    _ ≤ ∑' S, mass S := by
      have hcount :
          (∑' v : Fin n → FieldOccurrence,
            if Function.Injective v then ∑' μ, B (Finset.univ.image v) μ else 0) =
          (Nat.factorial n : ℝ≥0∞) * ∑' S : Finset FieldOccurrence,
            if S.card = n then ∑' μ, B S μ else 0 := by
        convert initialEndpoint_injectiveTuple_tsum n (fun S => ∑' μ, B S μ) using 1
        apply tsum_congr
        intro v
        by_cases hv : Function.Injective v
        · simp only [hv, ite_true]
          apply tsum_congr
          intro μ
          congr 1
          ext y
          simp only [Finset.mem_image]
        · simp only [hv, ite_false]
      rw [hcount]
      calc
        _ = ((2 : ℝ≥0∞)^n * ((Nat.factorial n : ℝ≥0∞) * q)) *
            ∑' S : Finset FieldOccurrence, if S.card = n then ∑' μ, B S μ else 0 := by
          ac_rfl
        _ ≤ 1 * ∑' S, mass S :=
          mul_le_mul' (orderingCost n hn) hsupport
        _ = _ := one_mul _

/-- The ordered repeated-source test on the actual input-window Taylor
kernel, with the pilot's source radius and constant. -/
theorem GeneralFamilyFirstStepAt.orderedRepeatedSource
    {F : Family} {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {p : ℝ × ℝ} {hp : p ∈ (F.D.slice β).parameterRange}
    {Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p hp}
    {L : ℕ+} {T : Dimers.PlaneHoneycombMatching} {D : FirstIntegrationCutoff}
    {ζ : FirstParametersProfile} {c a : {x : ℝ // 0 < x}} {R δ C B : ℝ}
    {ε : ConditionalRGDegreeParameter} {s κ : {x : ℝ // 0 < x}} {twist : Fin 3 → ℂ}
    (h : GeneralFamilyFirstStepAt Q L T D ζ c a R δ C B ε s κ twist)
    (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ R) (m : ℕ) (e : FirstSourceEdge)
    (J : Finset FirstSourceEdge) (sites : ℕ ≃ HexCoord) (window : Finset HexVertex) :
    let K := firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
      L T D ζ.toFun D.d.val sites window
    let n := 2*(m+1)
    let W := fun μ => initialEndpoint_fermiKernel
      (fun S => K S μ * initialEndpoint_supportSign sites S) (initialEndpoint_fermiPoints D.weights)
    ∀ z : FieldOccurrence,
      (∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
        let S := Finset.univ.image (initialEndpoint_originalTuple l x)
        ∑' μ : FirstBulkSourceMultiIndex,
          if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then
            ENNReal.ofReal (‖W μ n l x‖ * (c.val/4)^n * (ρ : ℝ)^firstBulkSourceDegree μ *
              Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) /
              (Nat.factorial (n-1) : ℝ)) else 0) ≤ ENNReal.ofReal (C*(δ+(ρ : ℝ))) := by
  dsimp only
  intro z
  refine (orderedRepeatedSource_le_rootedSupportSum _ sites _ a c ρ _ (by omega) e z).trans ?_
  exact (le_iSup _ z).trans ((h.2.2.2.2.1 ρ hρ).2.2.2.2.2 J sites window)

end TiltedIsing.Impl.RG.Weak51

