-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OutgoingScale
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationContract
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Tactic

/-! # Banach coordinates for the positive-source joint mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- At one fixed first-source pin, retain every field degree, ordered
source tuple (with repetitions), field label and field position. -/
abbrev SourceJointIndex (m : ℕ) (y : Pt) :=
  Σ n : ℕ, {e : Fin (m + 1) → CoefficientRgEdge // anchor (e 0) = y} ×
    (Fin n → JetLeg) × (Fin n → Pt)

/-- The weighted coefficients at a first-source pin form an `ℓ¹` space. -/
noncomputable abbrev SourceJointSpace (m : ℕ) (y : Pt) :=
  lp (fun _ : SourceJointIndex m y => ℂ) 1

/-- The anchored term including the field factorial and the spatial
tree on field sites and all source anchors. -/
@[expose] noncomputable def sourceJointCoefficient {m : ℕ} {y : Pt}
    (κ b s : ℝ) (K : SourceWord → Raw) (i : SourceJointIndex m y) : ℂ :=
  (item5JointWeight κ b s i.2.2.1 (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) : ℂ) *
    K (List.ofFn i.2.1.val) i.1 i.2.2.1 i.2.2.2

/-- The Banach chart's absolute sum is the literal fixed-pin summand
of the joint sector masses, summed over degree. -/
theorem sourceJointCoefficient_tsum_ofReal_norm {m : ℕ} {y : Pt} (κ : ℝ)
    {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (K : SourceWord → Raw) :
    (∑' i : SourceJointIndex m y, ENNReal.ofReal ‖sourceJointCoefficient κ b s K i‖) =
      ∑' n : ℕ, ∑' e : {e : Fin (m + 1) → CoefficientRgEdge // anchor (e 0) = y},
        ∑' a : Fin n → JetLeg, ∑' x : Fin n → Pt,
          ENNReal.ofReal (‖K (List.ofFn e.val) n a x‖ * (b ^ n / n.factorial) *
            s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
            Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.val)))) := by
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro e
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro a
  apply tsum_congr
  intro x
  have h : 0 ≤ item5JointWeight κ b s a (Fin.append x (anchor ∘ e.val)) := by
    unfold item5JointWeight
    positivity
  simp only [sourceJointCoefficient]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h]
  unfold item5JointWeight
  congr 1
  ring

/-- Total joint mass controls the weighted coefficient chart uniformly
over the pinned source location. -/
theorem sourceJointCoefficient_tsum_le_jointMass {m : ℕ} {y : Pt}
    (κ : ℝ) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (K : SourceWord → Raw) :
    (∑' i : SourceJointIndex m y, ENNReal.ofReal ‖sourceJointCoefficient κ b s K i‖) ≤
      ∑' n, jointSectorMass K κ b s n m := by
  rw [sourceJointCoefficient_tsum_ofReal_norm κ hb hs]
  unfold jointSectorMass
  apply ENNReal.tsum_le_tsum
  intro n
  let f (v : Pt) : ENNReal :=
    ∑' e : {e : Fin (m + 1) → CoefficientRgEdge // anchor (e 0) = v},
      ∑' a : Fin n → JetLeg, ∑' x : Fin n → Pt,
        ENNReal.ofReal (‖K (List.ofFn e.val) n a x‖ * (b ^ n / n.factorial) *
          s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
          Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.val))))
  exact le_iSup f y

/-- Enter the Banach chart using the actual total joint mass. -/
noncomputable def sourceJointChart {m : ℕ} (y : Pt) (κ : ℝ) {b s : ℝ}
    (hb : 0 ≤ b) (hs : 0 < s) (K : SourceWord → Raw)
    (hK : (∑' n, jointSectorMass K κ b s n m) < ⊤) : SourceJointSpace m y :=
  ⟨sourceJointCoefficient κ b s K, by
    apply memℓp_gen
    have hf := ENNReal.summable_toReal
      ((sourceJointCoefficient_tsum_le_jointMass (y := y) κ hb hs K).trans_lt hK).ne
    simpa only [ENNReal.toReal_one, Real.rpow_one, ENNReal.toReal_ofReal (norm_nonneg _)] using hf⟩

/-- Norm control in the source chart is in exactly the Item 5 weights. -/
theorem sourceJointChart_norm_le {m : ℕ} (y : Pt) (κ : ℝ) {b s : ℝ}
    (hb : 0 ≤ b) (hs : 0 < s) (K : SourceWord → Raw)
    (hK : (∑' n, jointSectorMass K κ b s n m) < ⊤) :
    ENNReal.ofReal ‖sourceJointChart y κ hb hs K hK‖ ≤
      ∑' n, jointSectorMass K κ b s n m := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  change ENNReal.ofReal (∑' i : SourceJointIndex m y, ‖sourceJointCoefficient κ b s K i‖) ≤ _
  have h := sourceJointCoefficient_tsum_le_jointMass (y := y) κ hb hs K (m := m)
  have hf := ENNReal.summable_toReal (h.trans_lt hK).ne
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)] at hf
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hf]
  exact h

/-- Subtraction of the weighted Banach coordinates is the same
coefficientwise subtraction used in the source observation bounds. -/
theorem sourceJointChart_sub {m : ℕ} (y : Pt) (κ : ℝ) {b s : ℝ}
    (hb : 0 ≤ b) (hs : 0 < s) (K L : SourceWord → Raw)
    (hK : (∑' n, jointSectorMass K κ b s n m) < ⊤)
    (hL : (∑' n, jointSectorMass L κ b s n m) < ⊤)
    (hKL : (∑' n, jointSectorMass (fun e n a x => K e n a x - L e n a x)
      κ b s n m) < ⊤) :
    sourceJointChart y κ hb hs K hK - sourceJointChart y κ hb hs L hL =
      sourceJointChart y κ hb hs (fun e n a x => K e n a x - L e n a x) hKL := by
  apply lp.ext
  funext i
  change sourceJointCoefficient κ b s K i - sourceJointCoefficient κ b s L i =
    sourceJointCoefficient κ b s (fun e n a x => K e n a x - L e n a x) i
  simp only [sourceJointCoefficient, mul_sub]

/-- The sourced remainder comparison controls its Banach difference
at every pin with the same constant. This applies in particular to
the literal endpoint cutoffs of Item 6. -/
theorem Item5PrescribedExpansion.sourceJointChart_difference_of_observationBounds
    {D : KernelChart} {X Y : Item5PrescribedExpansion D}
    {κ b C η : ℝ} {m j : ℕ} {aIn : ℝ} {a : ℕ → ℝ}
    (hb : 0 ≤ b) (h : X.ObservationBounds Y κ b C η m j aIn a) :
    ∀ y : Pt, ∃ z : SourceJointSpace (m - 1) y,
      let s := infraredScale D.shell (j + 1)
      (∀ i, z i = sourceJointCoefficient κ b s
        (item5Difference (Y.sourcedRemainder j) (X.sourcedRemainder j)) i) ∧
      ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal
        (C * (2 : ℝ) ^ ((m : ℝ) * η * (j : ℝ)) * activities j (1 / 4) aIn a) := by
  intro y
  let s := infraredScale D.shell (j + 1)
  let K := item5Difference (Y.sourcedRemainder j) (X.sourcedRemainder j)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hBound := h.2.1
  have hf : (∑' n, jointSectorMass K κ b s n (m - 1)) < ⊤ :=
    hBound.trans_lt ENNReal.ofReal_lt_top
  exact ⟨sourceJointChart y κ hb hs K hf, (fun _ => rfl),
    (sourceJointChart_norm_le y κ hb hs K hf).trans hBound⟩

end TiltedIsing.Impl.RG.Packet3
