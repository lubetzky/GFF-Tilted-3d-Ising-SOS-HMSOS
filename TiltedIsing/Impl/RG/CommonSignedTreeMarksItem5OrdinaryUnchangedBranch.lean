-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedBranchTaylor

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalRoot
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Unchanged ordinary branching on both charts -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Bound the entire branching series for both ordinary restrictions
on the original cutoff. The sine pairing and its radius are rescaled
together. The tagged bound is zero when both tagged input caps are zero. -/
theorem ordinaryUnchangedWickMass_branch_le_of_oldUnitControl
    {D : KernelChart} (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (hX₀ : (X.history 0).2 = 0) (g : JetKernelOneStepPairingData D.p) (tags : Set (Option ℕ))
    {κ κWide τ c₁ cΓ M b δ q xR qR : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hκWide : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ 1)
    (hq : 0 ≤ q) (hxR : 0 ≤ xR) (hqR : 0 ≤ qR) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + (X.history (j + 1)).2
    let C := D.item5OrdinaryBranchLocalConstant b M
    let x := xR + C * δ
    let q' := qR + C * q
    let lam := c₁ / cΓ
    let all := fun _ : List (Option ℕ) => True
    let tag := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    let N (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun u => (X.addressRemainder (j + 1) u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    D.item5ShellControl (j + 1) g κWide c₁ cΓ M →
    X.paired (j + 1) = rescalePairing g ζ →
    ζ ≠ 0 → ‖ζ‖ ≤ 2 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    ‖(X.history (j + 1)).1‖ ≤ δ → ‖(X.history (j + 1)).2‖ ≤ δ →
    (some (j + 1) ∈ tags → ‖(X.history (j + 1)).1‖ ≤ q ∧ ‖(X.history (j + 1)).2‖ ≤ q) →
    lam * x ≤ 1 →
    N all ≤ ENNReal.ofReal xR → N tag ≤ ENNReal.ofReal qR →
    (∑' r, X.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ all) ≤
      ENNReal.ofReal (2 * lam * x * x) ∧
    (∑' r, X.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ tag) ≤
      ENNReal.ofReal (2 * lam * x * q') := by
  intro s ζ C x q' lam all tag N hS hp hζ hζ₂ hreserve hc hz htag hsmall hAll hTag
  have hRate : 0 ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) := by positivity
  have hroot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
    Real.le_sqrt_of_sq_le (by simp)
  have hκτWide : κ + τ ≤ κWide :=
    (le_mul_of_one_le_right (add_nonneg hκ hτ) hroot).trans hκWide
  have hbranch (T : Set (Option ℕ)) (qT rT : ℝ) (hqT : 0 ≤ qT) (hrT : 0 ≤ rT)
      (hlocal : some (j + 1) ∈ T → ‖(X.history (j + 1)).1‖ ≤ qT ∧ ‖(X.history (j + 1)).2‖ ≤ qT)
      (hT : N (fun ts => ∃ u ∈ ts, u ∈ T) ≤ ENNReal.ofReal rT) :
      (∑' r, X.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ
        (fun ts => ∃ u ∈ ts, u ∈ T)) ≤ ENNReal.ofReal (2 * lam * x * (rT + C * qT)) := by
    cases hD : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl g κWide s c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hD] using hS
      have S' : JetKernelTreeShellControl (X.paired (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2))
          s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) :=
        hp.symm ▸ rescalePairing_shellControl (S.lowerRate hRate hκWide) ζ ‖ζ‖ (norm_pos_iff.mpr hζ) le_rfl
      have h := X.ordinaryUnchangedWickMass_branch_taylor_le_of_joined F j hD T hκ hτ hb hΓ
        hδ hqT hxR hrT S' hζ hζ₂ hreserve hc (fun ht => (hlocal ht).1) hAll hT
        (by simpa only [x, C, KernelChart.item5OrdinaryBranchLocalConstant, hD] using hsmall)
      simpa only [x, C, KernelChart.item5OrdinaryBranchLocalConstant, hD] using h
    | sine =>
      obtain ⟨S⟩ : Nonempty (SineBranchShellControl g κWide s c₁ cΓ M) := by
        simpa only [KernelChart.item5ShellControl, hD] using hS
      have S' : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M :=
        hp.symm ▸ ((S.lowerRate (add_nonneg hκ hτ) hκτWide).rescale ζ hζ).val
      have h := X.ordinaryUnchangedWickMass_branch_sine_le_of_joined F j hD T hκ hτ hb hΓ
        hδ hδ₀ hqT hxR hrT S' hζ hreserve hc hz hlocal hAll hT
        (by simpa only [x, C, KernelChart.item5OrdinaryBranchLocalConstant, hD] using hsmall)
      exact h
  constructor
  · have hUniv : N (fun ts => ∃ u ∈ ts, u ∈ (Set.univ : Set (Option ℕ))) = N all := by
      unfold N
      apply congrArg (fun A => Item5OrdinaryRow.mass A κ b s s)
      funext u
      exact (Item5AddressFamily.cutoffMass_eq_universalTag_of_endpoint
        (X.addressRemainder_ordinary_hasEndpoint hX₀ (j + 1) u.slot rfl F) D τ).symm
    simp_rw [all, X.ordinaryUnchangedWickMassAtArity_eq_universalTag F (j + 1) _
      (Nat.succ_ne_zero j) hX₀ κ b τ]
    exact hbranch Set.univ δ xR hδ hxR (fun _ => ⟨hc, hz⟩) (hUniv.symm ▸ hAll)
  · exact hbranch tags q qR hq hqR htag hTag

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
