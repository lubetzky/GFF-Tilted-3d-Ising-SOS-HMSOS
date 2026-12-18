-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalPressureGauge
public import TiltedIsing.Impl.RG.CoefficientRgSectorFiniteSizeStatements
import Mathlib.Tactic

/-! # Finite canonical affinity at a midpoint of the pressure -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators Classical

noncomputable local instance affinityMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- Unnormalized canonical weight in the source's logarithmic gauge.
Orientations 1 and 0 carry the two nonconstant weights (Lemma 5.43 [`lem:pressure-equal-density`]). -/
@[expose] noncomputable def coefficientRgGaugedMatchingWeight
    {T : RGTorusShape} (c : RGTorusPattern T → ℝ)
    (u : ℝ × ℝ) (M : RGTorusPerfectEdgeMatching T) : ℝ :=
  rgTorusPatternCompletion c M.1 *
    Real.exp (∑ e ∈ M.1, if e.2 = 1 then u.1 else if e.2 = 0 then u.2 else 0)

private theorem coefficientRgGaugedEdgeWeight_eq (w : LiquidHoneycombWeights) (i : Fin 3) :
      Real.exp (if i = 1 then (coefficientRgLogLiquidCoordinates w).1
        else if i = 0 then (coefficientRgLogLiquidCoordinates w).2 else 0) =
        coefficientRgLiquidEdgeWeight w i / w.a := by
  fin_cases i <;> norm_num [coefficientRgLogLiquidCoordinates, coefficientRgLiquidEdgeWeight,
    Real.exp_log (div_pos w.b_pos w.a_pos), Real.exp_log (div_pos w.c_pos w.a_pos),
    div_self w.a_pos.ne']

/-- In the liquid log coordinates, the above weights sum to the
exponential of the actual gauged canonical log partition. -/
theorem coefficientRgGaugedMatchingWeight_sum_eq_exp_logPartition
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (hne : Nonempty (RGTorusPerfectEdgeMatching T)) :
    (∑ M, coefficientRgGaugedMatchingWeight (F.torusCoefficient β ξ T hT)
      (coefficientRgLogLiquidCoordinates w) M) =
      Real.exp (coefficientRgCanonicalLogPartitionAGauge F hβ hξ T hT w) := by
  have hsum :
      (∑ M, coefficientRgGaugedMatchingWeight (F.torusCoefficient β ξ T hT)
        (coefficientRgLogLiquidCoordinates w) M) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 *
          ∏ e ∈ M.1, coefficientRgLiquidEdgeWeight w e.2 / w.a := by
    apply Finset.sum_congr rfl
    intro M _
    unfold coefficientRgGaugedMatchingWeight
    rw [Real.exp_sum]
    simp_rw [coefficientRgGaugedEdgeWeight_eq w]
  rw [coefficientRgCanonicalLogPartitionAGauge_eq_log_sum F hβ hξ T hT w hne, ← hsum,
    Real.exp_log]
  exact Finset.sum_pos
    (fun M _ => mul_pos (F.torusWeight_positive β hβ ξ hξ T hT M) (Real.exp_pos _))
    ⟨hne.some, Finset.mem_univ _⟩

/-- The common gauge factor cancels in the actual finite canonical PMF
(eq. (5.57) [`eq:canonical-affinity`]). -/
theorem coefficientRgGaugedMatchingWeight_ratio_eq_canonicalLaw
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (M : RGTorusPerfectEdgeMatching T) :
    let W := coefficientRgGaugedMatchingWeight (F.torusCoefficient β ξ T hT)
      (coefficientRgLogLiquidCoordinates w)
    W M / (∑ N, W N) = (coefficientRgCanonicalLaw F hβ hξ T hT w hne M).toReal := by
  intro W
  let a := w.a ^ Nat.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let V := coefficientRgCanonicalWeight F hβ hξ T hT w
  have ha : a ≠ 0 := pow_ne_zero _ w.a_pos.ne'
  have hV (N : RGTorusPerfectEdgeMatching T) : W N = (V N).toReal / a := by
    have hpos (i : Fin 3) : 0 < coefficientRgLiquidEdgeWeight w i := by
      unfold coefficientRgLiquidEdgeWeight
      split_ifs <;> first | exact w.c_pos | exact w.b_pos | exact w.a_pos
    change W N = (coefficientRgCanonicalWeight F hβ hξ T hT w N).toReal / a
    dsimp only [W]
    rw [coefficientRgGaugedMatchingWeight, Real.exp_sum, coefficientRgCanonicalWeight,
      ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (F.torusWeight_positive β hβ ξ hξ T hT N).le]
    simp_rw [coefficientRgGaugedEdgeWeight_eq w, fun e : RGTorusEdgeOrbit T =>
      ENNReal.toReal_ofReal (hpos e.2).le]
    rw [Finset.prod_div_distrib, Finset.prod_const, rgTorusPerfectMatching_card_eq_sites,
      mul_div_assoc]
  have hfin (N : RGTorusPerfectEdgeMatching T) : V N ≠ ⊤ := by
    unfold V coefficientRgCanonicalWeight
    exact ENNReal.mul_ne_top (by simp) (ENNReal.prod_ne_top (by simp))
  simp_rw [hV]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ ha, coefficientRgCanonicalLaw_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← ENNReal.toReal_sum (fun N _ => hfin N), div_eq_mul_inv]

/-- The finite matching affinity is bounded below by the same positive
constant on every torus beyond the cutoff where the pressure is affine at the specified
midpoint (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). The probabilities here are the normalized
positive weights in the logarithmic gauge of the pressure chart. -/
theorem coefficientRgCanonicalAffinity_lower_of_midpoint
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    (T : RGTorusShape) (hT : T ∈ F.tori) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hsize : NP ≤ (T.scale : ℕ))
    {u v m : ℝ × ℝ} (hu : u ∈ U) (hv : v ∈ U) (hm : m ∈ U)
    (hmiddle : m = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)
    (hp : data.pressure m = (data.pressure u + data.pressure v) / 2) :
    let c := F.torusCoefficient β ξ T hT
    let W := coefficientRgGaugedMatchingWeight c
    let Z (x : ℝ × ℝ) := ∑ M, W x M
    Real.exp (-2 * data.pressure_error_constant) ≤
      ∑ M : RGTorusPerfectEdgeMatching T, Real.sqrt (W u M / Z u * (W v M / Z v)) := by
  intro c W Z
  have hZ (x) (hx : x ∈ U) : Z x = Real.exp (data.partitionLog T hT x hx) := by
    rw [data.partitionLog_eq_actual]
    have h := coefficientRgGaugedMatchingWeight_sum_eq_exp_logPartition F hβ hξ T hT
      (data.weights x hx) hne
    rw [data.weights_coordinates] at h
    exact h
  let L (x : ℝ × ℝ) (M : RGTorusPerfectEdgeMatching T) : ℝ :=
    ∑ e ∈ M.1, if e.2 = 1 then x.1 else if e.2 = 0 then x.2 else 0
  have hl (M : RGTorusPerfectEdgeMatching T) : L u M + L v M = L m M + L m M := by
    unfold L
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [hmiddle]
    by_cases hi : e.2 = 1
    · simp [hi, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · by_cases hj : e.2 = 0
      · simp [hj, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
      · simp [hi, hj]
  let shift := data.partitionLog T hT m hm -
    (data.partitionLog T hT u hu + data.partitionLog T hT v hv) / 2
  have hweight (M : RGTorusPerfectEdgeMatching T) :
      Real.sqrt (W u M / Z u * (W v M / Z v)) =
        Real.exp (-(data.partitionLog T hT u hu + data.partitionLog T hT v hv) / 2) *
          W m M := by
    let b := rgTorusPatternCompletion c M.1
    have hb : 0 < b := F.torusWeight_positive β hβ ξ hξ T hT M
    let E := -(data.partitionLog T hT u hu + data.partitionLog T hT v hv) / 2
    change √(b * Real.exp (L u M) / Z u * (b * Real.exp (L v M) / Z v)) =
      Real.exp E * (b * Real.exp (L m M))
    rw [hZ u hu, hZ v hv]
    have hsq :
        b * Real.exp (L u M) / Real.exp (data.partitionLog T hT u hu) *
          (b * Real.exp (L v M) / Real.exp (data.partitionLog T hT v hv)) =
        (Real.exp E * (b * Real.exp (L m M))) ^ 2 := by
      simp only [div_eq_mul_inv, ← Real.exp_neg, pow_two]
      calc
        _ = b * b * Real.exp
            (L u M + L v M - data.partitionLog T hT u hu - data.partitionLog T hT v hv) := by
          simp only [sub_eq_add_neg, Real.exp_add]
          ring
        _ = _ := by
          rw [hl]
          have he :
              L m M + L m M - data.partitionLog T hT u hu - data.partitionLog T hT v hv =
                E + E + L m M + L m M := by dsimp [E]; ring
          rw [he]
          simp only [Real.exp_add]
          ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  simp_rw [hweight]
  rw [← Finset.mul_sum]
  change _ ≤ _ * Z m
  rw [hZ m hm, ← Real.exp_add]
  have he : -(data.partitionLog T hT u hu + data.partitionLog T hT v hv) / 2 +
      data.partitionLog T hT m hm = shift := by dsimp [shift]; ring
  rw [he, Real.exp_le_exp]
  have hpu := (abs_le.mp (data.pressure_asymptotic T hT u hu hsize)).2
  have hpv := (abs_le.mp (data.pressure_asymptotic T hT v hv hsize)).2
  have hpm := (abs_le.mp (data.pressure_asymptotic T hT m hm hsize)).1
  dsimp [shift]
  rw [hp, mul_div, mul_add] at hpm
  linarith

/-- The affinity lower bound for the actual canonical PMFs, with the
same pressure error constant on the cofinal tail (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalLaw_affinity_lower_of_midpoint
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    (T : RGTorusShape) (hT : T ∈ F.tori) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hsize : NP ≤ (T.scale : ℕ))
    {u v m : ℝ × ℝ} (hu : u ∈ U) (hv : v ∈ U) (hm : m ∈ U)
    (hmiddle : m = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)
    (hp : data.pressure m = (data.pressure u + data.pressure v) / 2) :
    Real.exp (-2 * data.pressure_error_constant) ≤
      ∑ M : RGTorusPerfectEdgeMatching T, Real.sqrt
        ((coefficientRgCanonicalLaw F hβ hξ T hT (data.weights u hu) hne M).toReal *
          (coefficientRgCanonicalLaw F hβ hξ T hT (data.weights v hv) hne M).toReal) := by
  have huMatch (M : RGTorusPerfectEdgeMatching T) :=
    coefficientRgGaugedMatchingWeight_ratio_eq_canonicalLaw F hβ hξ T hT
      (data.weights u hu) hne M
  have hvMatch (M : RGTorusPerfectEdgeMatching T) :=
    coefficientRgGaugedMatchingWeight_ratio_eq_canonicalLaw F hβ hξ T hT
      (data.weights v hv) hne M
  dsimp only at huMatch hvMatch
  simp_rw [data.weights_coordinates] at huMatch hvMatch
  simp_rw [← huMatch, ← hvMatch]
  exact coefficientRgCanonicalAffinity_lower_of_midpoint data T hT hne hsize hu hv hm hmiddle hp

/-- Affinity increases under finite projections, by Cauchy–Schwarz on
each fiber (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). This applies both to cylinder restrictions
and to projection onto the indicator of a separating event. -/
theorem coefficientRgAffinity_le_fiberSums
    {A B : Type*} [Fintype A] [Fintype B] (f : A → B)
    (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    (∑ a, Real.sqrt (p a * q a)) ≤
      ∑ b : B, Real.sqrt
        ((∑ a ∈ Finset.univ.filter (fun a => f a = b), p a) *
         (∑ a ∈ Finset.univ.filter (fun a => f a = b), q a)) := by
  classical
  calc
    _ = ∑ b : B, ∑ a ∈ Finset.univ.filter (fun a => f a = b), Real.sqrt (p a * q a) :=
      (Finset.sum_fiberwise Finset.univ f (fun a => Real.sqrt (p a * q a))).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      have hs := Real.sum_sqrt_mul_sqrt_le
        (Finset.univ.filter (fun a => f a = b)) hp hq
      rw [Real.sqrt_mul (Finset.sum_nonneg fun a _ => hp a)]
      simpa only [Real.sqrt_mul (hp _)] using hs

/-! ## Statement

Every finite sum uses the actual positive completion coefficients, held
fixed at the two endpoint weights and their midpoint. The log coordinates
are those of the gauged pressure chart. The pressure's common error
constant bounds the three finite-volume errors. When the pressure is
affine at the midpoint, the volume terms cancel. The resulting lower
bound is independent of the size and shape of the torus.
-/

end TiltedIsing.Impl.RG
