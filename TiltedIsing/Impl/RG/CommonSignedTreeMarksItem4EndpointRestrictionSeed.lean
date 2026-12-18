-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRatioMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaylorLocalBirthMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineLocalActivity

import Mathlib.Tactic

/-! # The local and ratio parts of a positive prescribed endpoint birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The two endpoint restrictions at a positive birth. The initial tag
can occur only in the ratio part, since the new local child is inserted
at the birth shell. -/
@[expose] def Item4Pencil.EndpointBirthMassAt
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q J)
    (δ κ b C : ℝ) (k : ℕ) : Prop :=
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let ε := (1 + ‖x‖) * P.activity
  let m := (δ + P.activity * x.endpointNorm) * memory (3 / 4) k 0
  let η := ‖(d.history k).1‖ + ε * ‖(d.history k).2‖
  let K := P.seed x v k .endpoint
  (∑' i, D.item4OutputActivity k κ b (K.term i)) ≤ ENNReal.ofReal (C * η) ∧
  (∑' i : {i // K.initialR i = true}, D.item4OutputActivity k κ b (K.term i.val)) ≤
    ENNReal.ofReal (C * m * ‖(d.history k).2‖)

/-- Assemble a positive endpoint birth from its local replacement
and the ordinary observation at the wide weight. The one-time
degree payment takes place before the suffix propagation. -/
theorem KernelChart.item4_endpointBirthMass_of_local_and_wideObservation (D : KernelChart)
    (κ b B Lloc Lord Ltag : ℝ) (hb : 0 < b) (hbB : b < B)
    (hLloc : 0 ≤ Lloc) (hLord : 0 ≤ Lord) (hLtag : 0 ≤ Ltag) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
      (j : ℕ) (x v : Item4EndpointCoordinates D.p Q J) (δ : ℝ),
      0 ≤ δ → 0 ≤ P.activity →
      let p := x.pencil P.activity P.relativeActivity P.ratio
      let d := v.pencil P.activity P.relativeActivity P.ratio
      let u := P.history + p.history
      let g := D.item4Pair P.history u P.covarianceDirection p.1.covariance
      let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
      let ζ := 1 + (u (j + 1)).2
      let z := ‖(d.history (j + 1)).2‖
      let ε := (1 + ‖x‖) * P.activity
      let m := (δ + P.activity * x.endpointNorm) * memory (3 / 4) (j + 1) 0
      let η := ‖(d.history (j + 1)).1‖ + ε * z
      let O := D.item4AddressedOut V u g (j + 1)
      let K := P.seed x v (j + 1) .endpoint
      1 / 2 ≤ ‖ζ‖ →
      (∑' i : SingleMarkStepIx (Item4RootIx j) Bool,
        D.item4OutputActivity (j + 1) κ b (K.term (.inl i))) ≤ ENNReal.ofReal (Lloc * η) →
      (∑' i, D.item4OutputActivity (j + 1) κ B (O.term i)) ≤ ENNReal.ofReal (Lord * ε) →
      (∑' i : {i : O.Ix // O.initialR i = true}, D.item4OutputActivity (j + 1) κ B (O.term i.val)) ≤
        ENNReal.ofReal (Ltag * m) →
      P.EndpointBirthMassAt x v δ κ b C (j + 1) := by
  obtain ⟨C₀, hC₀, hRatio⟩ := D.item4_positiveRatioBirthMass_of_wideObservation κ b B hb hbB
  let C := 1 + Lloc + C₀ * (Lord + Ltag)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J Q P j x v δ hδ hP p d u g V ζ z ε m η O K hζ hLocal hOrd hTag
  have hε : 0 ≤ ε := mul_nonneg (add_nonneg zero_le_one (norm_nonneg _)) hP
  have hm : 0 ≤ m := mul_nonneg (add_nonneg hδ (mul_nonneg hP (norm_nonneg _)))
    (Real.rpow_nonneg (by norm_num) _)
  have hz : 0 ≤ z := norm_nonneg _
  have hη : 0 ≤ η := add_nonneg (norm_nonneg _) (mul_nonneg hε hz)
  obtain ⟨hFull, hRest⟩ :=
    hRatio P j x v (Lord * ε) (Ltag * m) (mul_nonneg hLord hε) (mul_nonneg hLtag hm) hζ hOrd hTag
  unfold Item4Pencil.EndpointBirthMassAt
  change ((∑' i, D.item4OutputActivity (j + 1) κ b (K.term i)) ≤ ENNReal.ofReal (C * η)) ∧
    ((∑' i : {i // K.initialR i = true}, D.item4OutputActivity (j + 1) κ b (K.term i.val)) ≤
      ENNReal.ofReal (C * m * z))
  constructor
  · let F (i : SingleMarkStepIx (Item4RootIx j) Bool ⊕ Item4RootIx (j + 1)) :=
      D.item4OutputActivity (j + 1) κ b (K.term i)
    have hSplit : (∑' i, F i) = (∑' i, F (.inl i)) + (∑' i, F (.inr i)) :=
      ENNReal.summable.tsum_sum ENNReal.summable
    change (∑' i, F i) ≤ _
    rw [hSplit]
    refine (add_le_add hLocal hFull).trans ?_
    have hFull₀ : 0 ≤ C₀ * z * (Lord * ε) := by positivity
    rw [← ENNReal.ofReal_add (mul_nonneg hLloc hη) hFull₀]
    apply ENNReal.ofReal_le_ofReal
    have h₀ : z * ε ≤ η := by rw [mul_comm]; exact le_add_of_nonneg_left (norm_nonneg _)
    have h₁ : Lloc + C₀ * Lord ≤ C := by
      dsimp only [C]
      nlinarith only [mul_nonneg hC₀.le hLtag]
    calc
      _ ≤ Lloc * η + C₀ * Lord * η := by
        have h' := mul_le_mul_of_nonneg_left h₀ (mul_nonneg hC₀.le hLord)
        nlinarith only [h']
      _ = (Lloc + C₀ * Lord) * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hη
  · refine hRest.trans (ENNReal.ofReal_le_ofReal ?_)
    have h₀ : C₀ * Ltag ≤ C := by
      dsimp only [C]
      nlinarith only [hLloc, mul_nonneg hC₀.le hLord]
    calc
      _ = C₀ * Ltag * m * z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hm) hz

end TiltedIsing.Impl.RG.Packet3
