-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeVacuumSourceOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumUniformReserve
import Mathlib.Tactic

/-! # Bounds for all positive source orders of the native UV correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal NNReal

private theorem packetFive_tupleDiameter_ofFn {m : ℕ} (hm : 0 < m)
    (e : Fin m → CoefficientRgEdge) :
    coefficientRgEdgeTupleDiameter (List.ofFn e).get = coefficientRgEdgeTupleDiameter e := by
  have hlen : (List.ofFn e).length = m := List.length_ofFn
  have hget (i : Fin (List.ofFn e).length) : (List.ofFn e).get i = e (Fin.cast hlen i) := by
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  unfold coefficientRgEdgeTupleDiameter
  rw [dite_eq_right (by omega : (List.ofFn e).length ≠ 0), dite_eq_right hm.ne']
  apply le_antisymm
  · apply Finset.sup'_le _ _
    intro a _
    simpa only [hget] using Finset.le_sup'
      (fun ij : Fin m × Fin m => Real.sqrt
        ((((e ij.1).1.1 - (e ij.2).1.1 : ℤ) : ℝ)^2 +
          (((e ij.1).1.2 - (e ij.2).1.2 : ℤ) : ℝ)^2))
      (Finset.mem_univ (Fin.cast hlen a.1, Fin.cast hlen a.2))
  · apply Finset.sup'_le _ _
    intro a _
    let E := (List.ofFn e).get
    simpa only [E, hget, Fin.cast_cast, Fin.cast_eq_self] using
      Finset.le_sup' (fun ij : Fin (List.ofFn e).length × Fin (List.ofFn e).length => Real.sqrt
        ((((E ij.1).1.1 - (E ij.2).1.1 : ℤ) : ℝ)^2 +
          (((E ij.1).1.2 - (E ij.2).1.2 : ℤ) : ℝ)^2))
        (Finset.mem_univ (Fin.cast hlen.symm a.1, Fin.cast hlen.symm a.2))

private theorem packetFive_vacuumSourceChildBudget_eq
    (c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ) (B : ℝ≥0∞) (n m : ℕ) :
    sourceRGInitialMarkedChildBudget c σ B n m / (n.factorial : ℝ) =
      (4 * B.toReal * (2 / min 1 c.val) ^ n) / (σ : ℝ) ^ m := by
  have hc : 0 < min (1 : ℝ) c.val := lt_min one_pos c.property
  have hr : 0 < (σ : ℝ) := by exact_mod_cast hσ
  unfold sourceRGInitialMarkedChildBudget
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity :
      0 ≤ min 1 c.val ^ n * (σ : ℝ) ^ m), ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, div_pow]
  field_simp [pow_ne_zero n hc.ne', pow_ne_zero m hr.ne', show (n.factorial : ℝ) ≠ 0 by positivity]

/-- The compensated outer interaction and its marked norm control the
actual connected UV correction scalar at every positive source order.
The spatial rate is spent on the full source diameter and the inverse
radius is paid once per source label. -/
theorem physicalPacketFive_uvCorrectionCoefficient_le_of_outerBudgets
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hw : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ Ci Cg Cp q x η : ℝ}
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hCp : 0 ≤ Cp) (hx : 0 < x) (hqx : q < x) (hη : 0 < η)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Ci Cg)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cp * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order))) :
    let s := infraredScale O.shell 0
    let U : SourceWord → Raw := fun
      | [] => V.value
      | f :: fs => firstStepOrderedSourceEndpoint w O.shell.p (f, fs)
    let t := min 1 ((x - q) / (1 + 4 * B.toReal))
    κ * Real.sqrt s ≤ a.val → s ≤ 1 → V.FiniteAt κ ρ s →
    (V.normAt κ ρ s).toReal ≤ q → 4 * Real.sqrt Cg ≤ ρ →
    16 * Real.sqrt (Cg * s) / min 1 c.val ≤ 1 / 2 →
    η ≤ 1 - 2 * max (Cp / Cg) (Ci / Cg) * x →
    (∀ u v n α z, ‖U (u.map (fun e => (e.1 + selectedPatchFourierCoord v, e.2)))
      n α (fun j => z j + v)‖ = ‖U u n α z‖) →
    ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      ‖connectedScalar (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) U (List.ofFn e)‖ ≤
        (x / η) * (2 * (t * (σ : ℝ))⁻¹) ^ m *
          Real.exp (-(κ / Real.sqrt 2) * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) := by
  classical
  intro s U t hScale hs₁ hV hOrd hρg hDegree hMargin hCov m hm e
  have hmin : 0 ≤ min (1 : ℝ) c.val := (lt_min one_pos c.property).le
  let B₀ (n : ℕ) := 4 * B.toReal * (2 / min 1 c.val) ^ (n+2)
  have hB₀ (n : ℕ) : 0 ≤ B₀ n :=
    mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (pow_nonneg (div_nonneg (by norm_num) hmin) _)
  let d := 16 * Real.sqrt (Cg * s) / min 1 c.val
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hmin
  have hGeom := (summable_geometric_of_lt_one hd (show d < 1 from lt_of_le_of_lt hDegree (by norm_num)))
  have hWeight (n : ℕ) :
      (8 * Real.sqrt (Cg*s)) ^ (n+2) * B₀ n = (4 * B.toReal) * d ^ (n+2) := by
    unfold B₀ d
    rw [mul_left_comm, ← mul_pow]
    congr 2
    ring
  have hSum : Summable (fun n => (8 * Real.sqrt (Cg*s)) ^ (n+2) * B₀ n) := by
    simp_rw [hWeight]
    exact ((summable_nat_add_iff 2).mpr hGeom).mul_left _
  have hBound : (∑' n, (8 * Real.sqrt (Cg*s)) ^ (n+2) * B₀ n) ≤ 4 * B.toReal := by
    simp_rw [hWeight]
    rw [tsum_mul_left]
    apply mul_le_of_le_one_right (by positivity)
    have hHalf : ∀ n : ℕ, d ^ (n+2) ≤ (1/2 : ℝ) ^ n * (1/2 : ℝ) ^ 2 := by
      intro n
      rw [← pow_add]
      exact pow_le_pow_left₀ hd hDegree _
    refine (((summable_nat_add_iff 2).mpr hGeom).tsum_le_tsum hHalf
      (summable_geometric_two.mul_right _)).trans ?_
    rw [tsum_mul_right, hasSum_geometric_two.tsum_eq]
    norm_num
  have ht : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hqx) (by positivity))
  obtain ⟨A, hA, hAx, hOA, hMA⟩ := bulkVacuumDegreeMajorant_of_commonBudgets V hρ G.scale_pos
    hV hOrd B₀ hB₀ ht.le hSum hBound
  have hBudget : q + t * (4 * B.toReal) ≤ x := by
    have hpos : 0 < 1 + 4 * B.toReal := by positivity
    have hb := (le_div_iff₀ hpos).mp (min_le_right (1 : ℝ) ((x - q) / (1 + 4 * B.toReal)))
    change t * (1 + 4 * B.toReal) ≤ x - q at hb
    nlinarith only [hb, ht]
  let word := List.ofFn e
  have hne : word ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [word, List.length_ofFn, List.length_nil] at hlen
    omega
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let ratio := max (Cp / Cg) (Ci / Cg)
  have hSmall : 2 * ratio * x < 1 := by dsimp only [ratio]; linarith
  have hChild (r : ℕ) (owner : Fin word.length → Fin (r+1))
      (datum : SourceRGVacuumColorDatum (r+1)) (i : Fin (r+1)) (hi : i ∈ Finset.univ.image owner) :
      let child := bulkVacuumRawChild U κ s owner datum i (fun j => (word.get j).2)
      Summable child ∧ (∑' z, child z) ≤ ((datum.family.words i).length.factorial : ℝ) *
        (B₀ (datum.degree i) / (σ : ℝ) ^ (Finset.univ.filter (fun k => owner k = i)).card) := by
    let M (l : ℕ) := B₀ (datum.degree i) / (σ : ℝ) ^ l
    have hc : Fintype.card {j : Fin word.length // owner j = i} =
        (Finset.univ.filter (fun k => owner k = i)).card := Fintype.card_subtype _
    rw [← hc]
    apply bulkVacuumRawChild_relativeMass_le_of_orderedMass U κ G.scale_pos owner datum i _ M
    intro l types hl
    have hpos : 0 < l := by
      rw [hl]
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
    have hBase (f : ℕ) (hf : f = datum.degree i + 2) (pin : Fin f)
        (hp : pin.val = 0) :
        let row := correctionRelativeSourceMass U pin types κ s
        Summable row ∧ (∑' z, row z) ≤ M l := by
      subst f
      have he : pin = (0 : Fin (datum.degree i + 2)) := Fin.ext hp
      subst pin
      have h := physicalUVCorrection_carryDegree_le_of_markedNorm O V w a c σ hσ B hB hw
        hκ hρ hs₁ hScale hV hpos types (datum.degree i)
      dsimp only at h
      rw [packetFive_vacuumSourceChildBudget_eq c σ hσ B] at h
      exact h
    exact hBase _ (datum.length i) _ rfl
  have hRows := bulkVacuumBBFRows_mass_of_labelledReserve
    (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) V U rfl G hpoint hCp hρ hρg hV
    hCov B₀ A hB₀ hA ht (min_le_left ..) hx.le (hAx.trans hBudget) hOA hMA
      word hne hσ' hSmall hChild
  dsimp only at hRows
  have hcoeff := connectedScalar_norm_le_of_weightedRows _ U hne (Real.exp_pos _) hRows.1 hRows.2
  have hlen : word.length = m := List.length_ofFn
  have hdiam : coefficientRgEdgeTupleDiameter word.get = coefficientRgEdgeTupleDiameter e := by
    exact packetFive_tupleDiameter_ofFn hm e
  refine hcoeff.trans ?_
  have hpow : (2 * (t * (σ : ℝ))⁻¹) ^ word.length = (2 * (t * (σ : ℝ))⁻¹) ^ m :=
    congrArg ((2 * (t * (σ : ℝ))⁻¹) ^ ·) hlen
  rw [hpow, hdiam, div_eq_mul_inv, ← Real.exp_neg]
  have hdiv : x / (1 - 2 * ratio * x) ≤ x / η :=
    div_le_div_of_nonneg_left hx.le hη hMargin
  unfold ratio at hdiv
  calc
    _ = (x / (1 - 2 * max (Cp / Cg) (Ci / Cg) * x)) *
          (2 * (t * (σ : ℝ))⁻¹)^m *
          Real.exp (-(κ / Real.sqrt 2) * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) := by
        dsimp only [s]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (by positivity))
      (Real.exp_nonneg _)

end TiltedIsing.Impl.RG.Packet3
