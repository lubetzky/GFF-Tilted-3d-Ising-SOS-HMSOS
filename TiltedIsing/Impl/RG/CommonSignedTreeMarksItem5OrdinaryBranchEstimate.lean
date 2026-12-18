-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnrestrictedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SinePairingUnits

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalRoot
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Ordinary inherited branch estimates from the old-unit shell -/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The current ordinary local activity bound in the matched
label units, before any choice of cutoff or predecessor. -/
noncomputable def KernelChart.item5OrdinaryBranchLocalConstant (D : KernelChart) (b M : ℝ) : ℝ :=
  match D.loc with
  | .taylor => 6 * b ^ 2 + 5 * b ^ 4
  | .sine => max 1 M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))

theorem KernelChart.item5OrdinaryBranchLocalConstant_nonneg (D : KernelChart) (b M : ℝ) :
    0 ≤ D.item5OrdinaryBranchLocalConstant b M := by
  cases hD : D.loc with
  | taylor => simp only [item5OrdinaryBranchLocalConstant, hD]; positivity
  | sine =>
    simp only [item5OrdinaryBranchLocalConstant, hD]
    exact mul_nonneg (zero_le_one.trans (le_max_left 1 M)) (by positivity)

namespace Item5PrimitivePrefix

/-- Sum both inherited branch restrictions from the ordinary
predecessor bounds and the primitive old-unit covariance. The sine
case rescales the same radius and Gram realization. -/
theorem ordinaryWickMarkMass_branch_le_of_oldUnitControl
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (hh : X.history (j + 1) = Y.history (j + 1))
    (hg : X.paired (j + 1) = Y.paired (j + 1))
    (hX₀ : (X.history 0).2 = 0) (hY₀ : (Y.history 0).2 = 0)
    (g : JetKernelOneStepPairingData D.p) (tags : Set (Option ℕ))
    {κ κWide τ c₁ cΓ M b δ q xR qR E Etag : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hκWide : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (hc₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₀ : δ ≤ 1) (hq : 0 ≤ q)
    (hxR : 0 ≤ xR) (hqR : 0 ≤ qR) (hE : 0 ≤ E) (hEtag : 0 ≤ Etag) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + (X.history (j + 1)).2
    let C := D.item5OrdinaryBranchLocalConstant b M
    let x := xR + C * δ
    let q' := qR + C * q
    let lam := c₁ / cΓ
    let all := fun _ : List (Option ℕ) => True
    let tag := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    let N (P : Item5RemainderSlot → Item5AddressFamily) (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun u => (P u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    D.item5ShellControl (j + 1) g κWide c₁ cΓ M →
    X.paired (j + 1) = rescalePairing g ζ →
    ζ ≠ 0 → ‖ζ‖ ≤ 2 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    ‖(X.history (j + 1)).1‖ ≤ δ → ‖(X.history (j + 1)).2‖ ≤ δ →
    (some (j + 1) ∈ tags → ‖(X.history (j + 1)).1‖ + ‖(X.history (j + 1)).2‖ ≤ q) →
    lam * (4 * x) ≤ 1 →
    (∀ P : Item5PrimitivePrefix D, P = X ∨ P = Y →
      N (P.addressRemainder (j + 1)) all ≤ ENNReal.ofReal xR ∧
      N (P.addressRemainder (j + 1)) tag ≤ ENNReal.ofReal qR) →
    N (X.addressRemainderChange Y (j + 1)) all ≤ ENNReal.ofReal E →
    N (X.addressRemainderChange Y (j + 1)) tag ≤ ENNReal.ofReal Etag →
    X.ordinaryWickMarkMass Y F (j + 1) false κ b τ all ≤ ENNReal.ofReal (8 * lam * x * E) ∧
    X.ordinaryWickMarkMass Y F (j + 1) false κ b τ tag ≤
      ENNReal.ofReal (2 * lam * x * Etag + 2 * lam * E * q') := by
  intro s ζ C x q' lam all tag N hS hp hζ hζ₂ hreserve hc hz htag hsmall hOr hMark hTagMark
  have hRate : 0 ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) := by positivity
  have hroot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
    Real.le_sqrt_of_sq_le (by simpa using (Real.le_sqrt_of_sq_le (by norm_num) : (1 : ℝ) ≤ Real.sqrt 2))
  have hκτWide : κ + τ ≤ κWide :=
    (le_mul_of_one_le_right (add_nonneg hκ hτ) hroot).trans hκWide
  have hC : 0 ≤ C := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hx : 0 ≤ x := add_nonneg hxR (mul_nonneg hC hδ)
  have hq' : 0 ≤ q' := add_nonneg hqR (mul_nonneg hC hq)
  have hlam : 0 ≤ lam := div_nonneg hc₁.le hΓ.le
  have hsmall' : lam * x ≤ 1 := by
    calc
      lam * x ≤ lam * (4 * x) := mul_le_mul_of_nonneg_left (by linarith only [hx]) hlam
      _ ≤ 1 := hsmall
  have hAll (r : ℕ) :
      X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ all ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
          ((2 : ℝ) ^ (r + 2))⁻¹) *
          (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal (4 * x) ^ (r + 1))) := by
    cases hD : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl g κWide s c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hD] using hS
      have S' : JetKernelTreeShellControl (X.paired (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2))
          s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) :=
        hp.symm ▸ rescalePairing_shellControl (S.lowerRate hRate hκWide) ζ ‖ζ‖ (norm_pos_iff.mpr hζ) le_rfl
      have h := X.ordinaryWickMarkMassAtArity_taylor_all_le_of_joined Y F j r hD hh hg hX₀ hY₀
        hκ hτ hb hΓ hδ hxR hE S' hζ hζ₂ hreserve hc (fun P hP => (hOr P hP).1) hMark
      simpa only [x, C, KernelChart.item5OrdinaryBranchLocalConstant, hD] using h
    | sine =>
      obtain ⟨S⟩ : Nonempty (SineBranchShellControl g κWide s c₁ cΓ M) := by
        simpa only [KernelChart.item5ShellControl, hD] using hS
      have S' : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M :=
        hp.symm ▸ ((S.lowerRate (add_nonneg hκ hτ) hκτWide).rescale ζ hζ).val
      have h := X.ordinaryWickMarkMassAtArity_sine_all_le_of_joined Y F j r hD hh hg hX₀ hY₀
        hκ hτ hb hΓ hδ hδ₀ hxR hE S' hζ hreserve hc hz (fun P hP => (hOr P hP).1) hMark
      simpa only [x, C, KernelChart.item5OrdinaryBranchLocalConstant, hD] using h
  have hTag (r : ℕ) :
      X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ tag ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
          ((2 : ℝ) ^ (r + 2))⁻¹) *
          (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal Etag * ENNReal.ofReal x ^ (r + 1)) +
            ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
              (ENNReal.ofReal E * ENNReal.ofReal q' * ENNReal.ofReal x ^ r)) := by
    cases hD : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl g κWide s c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hD] using hS
      have S' : JetKernelTreeShellControl (X.paired (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2))
          s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) :=
        hp.symm ▸ rescalePairing_shellControl (S.lowerRate hRate hκWide) ζ ‖ζ‖ (norm_pos_iff.mpr hζ) le_rfl
      have h := X.ordinaryWickMarkMassAtArity_taylor_le_of_joined Y F j r hD hh hg tags
        hκ hτ hb hΓ hδ hq hxR hqR S' hζ hζ₂ hreserve hc
        (fun ht => (le_add_of_nonneg_right (norm_nonneg _)).trans (htag ht)) hOr hMark hTagMark
      simpa only [x, q', C, KernelChart.item5OrdinaryBranchLocalConstant, hD] using h
    | sine =>
      obtain ⟨S⟩ : Nonempty (SineBranchShellControl g κWide s c₁ cΓ M) := by
        simpa only [KernelChart.item5ShellControl, hD] using hS
      have S' : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M :=
        hp.symm ▸ ((S.lowerRate (add_nonneg hκ hτ) hκτWide).rescale ζ hζ).val
      have h := X.ordinaryWickMarkMassAtArity_sine_le_of_joined Y F j r hD hh hg tags
        hκ hτ hb hΓ hδ hδ₀ hq hxR hqR S' hζ hreserve hc hz htag hOr hMark hTagMark
      simpa only [x, q', C, KernelChart.item5OrdinaryBranchLocalConstant, hD] using h
  constructor
  · have h := X.ordinaryWickMarkMass_branch_le_of_arityMass Y F (j + 1) κ b τ all
      lam (4 * x) E 0 E hlam (by positivity) hE le_rfl hE hsmall (fun r => by
        simpa only [ENNReal.ofReal_zero, mul_zero, zero_mul, add_zero] using hAll r)
    exact h.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  · exact X.ordinaryWickMarkMass_branch_le_of_arityMass Y F (j + 1) κ b τ tag
      lam x E q' Etag hlam hx hE hq' hEtag hsmall' hTag

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
