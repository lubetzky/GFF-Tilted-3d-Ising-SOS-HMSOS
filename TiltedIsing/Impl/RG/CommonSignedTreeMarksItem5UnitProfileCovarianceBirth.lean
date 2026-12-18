-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileMemory

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import Mathlib.Tactic

/-! # Positive covariance births for a fixed-edge unit -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- On the original positive cutoff the line and residual-entry births
retain the live unit profile. Their change costs come from the ordinary
pairing and ratio tables, with both complete shell factors on their
original cursors. -/
theorem unitSourceWickCovariance_positive_env_of_admissible
    {D : KernelChart} {b c₁ cΓ M B₀ : ℝ} (hb : 1 ≤ b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∀ (m : ℕ) (B : Bool → ℕ → ℝ) (K : ℝ), 1 ≤ K →
    (∀ a o, o ≤ m → 0 ≤ B a o) →
    (∀ a o, o ≤ m → (Item5InputComponent.all.card : ℝ) *
      (B a o + if a then 0 else Item5BranchPlacementLabel.inheritedSingletonConstant b 1) ≤ K) →
    ∃ C : ℝ, 0 < C ∧
    ∀ (X Y : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ) (hj : j + 1 ≤ J)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ}
      {a : ℕ → ℝ}
      (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
      (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
      (hUδ : U * δ ≤ 1) (hLam : c₁ / cΓ * (U * δ) ≤ 1)
      (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
      (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
      (hXY : X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J)
      (hTags : Y.OrdinaryEndpointBudget κWide bWide J tags q),
      let t := j + 1
      let s := infraredScale D.shell t
      let g := item5UnitProfile k t
      let P₀ := X.toPrimitive.withUnitSource k e v w₀
      let Q₀ := Y.toPrimitive.withUnitSource k e v w₀
      let old := P₀.replaceBefore Q₀ t
      let new := P₀.replaceBefore Q₀ (t + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let P := new.addressRemainder t
      let T := D.item5PositiveAddressTransport
      (∀ tag, Item5OrdinaryRow.mass (fun p => (P p.slot).cutoffMass F (w tag)) κ b s s ≤
        ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ tag o, o ≤ m → Env (item5RelativeOccurrenceRow P (T.remainder new t o) F (w tag) κ b s s)
        (ENNReal.ofReal ((if tag then q else 1) * g ^ (o + 1) * B tag o))) →
      let A := old.sourceWickAddresses new t false
      let covariance (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
        old.sourceWickMarkKind new t false (v.1.atAnchor 0) v.2 ≠ .child
      ∀ tag, Env (fun u v => if covariance v then item5RelativeOccurrenceRow A
        (T.wick old new t false m) F (w tag) κ b s (infraredScale D.shell (t + 1)) u v else 0)
        (ENNReal.ofReal (C * (if tag then q else 1) * g ^ (m + 1) * a t)) := by
  intro U m B K hK hB hKB
  obtain ⟨C₀, hC₀, hcount⟩ :=
    Item5BranchPlacementLabel.sourceWickCovariance_positive_env_of_primitiveBounds hb hΓ hdegree
  let S := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r)
  have hS : S < ⊤ := item5_covarianceBirth_allocationConstant_lt_top (m + 1)
  let L := C₀ * (max 1 (c₁ / cΓ)) ^ (m + 1) * S.toReal
  let C := U * (193 / 96 : ℝ) * K ^ (m + 1) * L + 1
  have hU : 1 ≤ U := le_max_left ..
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hL : 0 ≤ L := by unfold L; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro X Y k e v w₀ j J hj F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hX hY hXY hTags t s g P₀ Q₀ old new keep w P T hOrd hPred A covariance tag
  let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
  have hrate₀ : 0 ≤ rate := mul_nonneg (add_nonneg hκ hτ) (Real.sqrt_nonneg _)
  obtain ⟨hsX, hsY, hrel, hζX, hζY, ha, hratio, hprice⟩ :=
    X.covarianceBirth_ratioPrice_le_of_admissible Y hX hY hXY hsmall hj
  obtain ⟨hloc, hr, _, _, _⟩ := hY.2.2.2.2.2.2 t hj
  have hδ₁ : δ ≤ 1 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hδ : δ ≤ U * δ).trans hUδ
  have hlocal (tag : Bool) (ht : tag = true → some t ∈ tags) :
      max ‖(Y.history t).1‖ ‖(Y.history t).2‖ ≤ if tag then q else δ := by
    cases tag with
    | false => exact max_le hloc (hr.trans hzδ)
    | true =>
      have h := hTags.2 t hj (ht rfl)
      exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hword : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hg : 0 ≤ g := by unfold g item5UnitProfile memory; split <;> positivity
  let X' : Item5PrescribedExpansion D := ⟨P₀.toItem5Expansion, X.oldPair, X.outgoing⟩
  let Y' : Item5PrescribedExpansion D := ⟨Q₀.toItem5Expansion, Y.oldPair, Y.outgoing⟩
  have hsrc (f : CoefficientRgEdge) (a b : Fin 2) : ‖Y'.source t f a b‖ ≤ 1 * g := by
    rw [one_mul]
    exact Y.toPrimitive.withUnitSource_source_norm_le_profile k t e f v w₀ a b
  have hZ := hcount X' Y' j m word hword pivot F tags hκ hτ
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsX)
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsY) (hrel.lowerRate hrate)
    hζX hζY ha h₁ hM ((le_max_left ..).trans hratio) ((le_max_right ..).trans hratio)
    hprice (ratio_norm_bounds (hr.trans hsmall)).1 zero_le_one hg hδ hq hB₀
    hsrc ((max_le hloc (hr.trans hzδ)).trans hδ₁) hlocal B hB hK hKB tag hUδ hLam hOrd hPred
  refine hZ.of_le (fun _ _ => le_rfl) ?_
  have htag : 0 ≤ (if tag then U * q else 1) := by split <;> positivity
  rw [hword]
  change ENNReal.ofReal (if tag then U * q else 1) * ENNReal.ofReal ((193 / 96) * a t) *
    (ENNReal.ofReal (K * g) ^ (m + 1) *
      (ENNReal.ofReal (C₀ * (max 1 (c₁ / cΓ)) ^ (m + 1)) * S)) ≤ _
  rw [← ENNReal.ofReal_toReal hS.ne, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * _),
    ← ENNReal.ofReal_pow (mul_nonneg hK₀ hg), ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hK₀ hg) _),
    ← ENNReal.ofReal_mul htag, ← ENNReal.ofReal_mul (mul_nonneg htag (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (if tag then U * q else 1) * ((193 / 96) * a t) * ((K * g) ^ (m + 1) * L) ≤ _
  have htagle : (if tag then U * q else 1) ≤ U * (if tag then q else 1) := by
    cases tag with
    | false => simpa using hU
    | true => exact le_rfl
  have hqtag : 0 ≤ (if tag then q else 1) := by split <;> positivity
  calc
    _ ≤ (U * (if tag then q else 1)) * ((193 / 96) * a t) * ((K * g) ^ (m + 1) * L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htagle (by positivity)) (by positivity)
    _ = (C - 1) * (if tag then q else 1) * g ^ (m + 1) * a t := by
      rw [mul_pow]
      unfold C
      ring
    _ ≤ C * (if tag then q else 1) * g ^ (m + 1) * a t := by gcongr; linarith

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
