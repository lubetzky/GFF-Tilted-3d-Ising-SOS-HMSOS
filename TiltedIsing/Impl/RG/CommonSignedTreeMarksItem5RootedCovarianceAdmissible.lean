-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceQuantitativeCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import Mathlib.Tactic

/-! # Positive-shell covariance births on admissible prefixes -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrescribedExpansion

private theorem RelativePairing.lowerRate {D : KernelChart} {X Y : Item5PrescribedExpansion D}
    {t : ℕ} {κ κWide c₁ cΓ M d : ℝ} (hrate : κ ≤ κWide)
    (h : X.RelativePairing Y t κWide c₁ cΓ M d) :
    X.RelativePairing Y t κ c₁ cΓ M d := by
  intro α β haxes diff
  obtain ⟨hline, hentry⟩ := h α β haxes
  refine ⟨fun l r => ?_, hentry⟩
  obtain ⟨hsum, hbound⟩ := hline l r
  have hle x : ‖diff (l, x) (r, 0)‖ * jetKernelOneStepLineWeight κ (infraredScale D.shell t) x ≤
      ‖diff (l, x) (r, 0)‖ * jetKernelOneStepLineWeight κWide (infraredScale D.shell t) x := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate (Real.sqrt_nonneg _))
  have hsmall := Summable.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg (diff (l, x) (r, 0))) (Real.exp_nonneg _)) hle hsum
  exact ⟨hsmall, (hsmall.tsum_le_tsum hle hsum).trans hbound⟩

/-- At an admissible positive shell, the covariance birth on the original
cutoff costs the primitive variation times the allocated source growth.
The untagged and tagged estimates use the same order-dependent constant.
The ordinary smallness tests are independent of that order. -/
theorem sourceWickCovariance_positive_env_of_admissible
    {D : KernelChart} {b c₁ cΓ M Cs B₀ : ℝ} (hb : 1 ≤ b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∀ (m : ℕ) (B : Bool → ℕ → ℝ) (K : ℝ), 1 ≤ K →
    (∀ a o, o ≤ m → 0 ≤ B a o) →
    (∀ a o, o ≤ m → (Item5InputComponent.all.card : ℝ) *
      (B a o + if a then 0 else Item5BranchPlacementLabel.inheritedSingletonConstant b Cs) ≤ K) →
    ∃ C : ℝ, 0 < C ∧
    ∀ (X Y : Item5PrescribedExpansion D) (j J : ℕ) (hj : j + 1 ≤ J)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz δ q η aIn : ℝ}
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
      let g := (2 : ℝ) ^ (η * (t : ℝ))
      let old := X.toPrimitive.replaceBefore Y.toPrimitive t
      let new := X.toPrimitive.replaceBefore Y.toPrimitive (t + 1)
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
  intro X Y j J hj F tags κ κWide τ bWide ρ Cend Cz δ q η aIn a hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hX hY hXY hTags t s g old new keep w P T hOrd hPred A covariance tag
  let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
  have hrate₀ : 0 ≤ rate := mul_nonneg (add_nonneg hκ hτ) (Real.sqrt_nonneg _)
  obtain ⟨hsX, hsY, hrel, hζX, hζY, ha, hratio, hprice⟩ :=
    X.covarianceBirth_ratioPrice_le_of_admissible Y hX hY hXY hsmall hj
  obtain ⟨hloc, hr, _, hsrc, _⟩ := hY.2.2.2.2.2.2 t hj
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
  have hZ := hcount X Y j m word hword pivot F tags hκ hτ
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsX)
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsY) (hrel.lowerRate hrate)
    hζX hζY ha h₁ hM ((le_max_left ..).trans hratio) ((le_max_right ..).trans hratio)
    hprice (ratio_norm_bounds (hr.trans hsmall)).1 hCs (by positivity) hδ hq hB₀
    hsrc ((max_le hloc (hr.trans hzδ)).trans hδ₁) hlocal B hB hK hKB tag hUδ hLam hOrd hPred
  refine hZ.of_le (fun _ _ => le_rfl) ?_
  have hg : 0 ≤ g := by unfold g; positivity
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

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
