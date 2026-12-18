-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCovarianceAllocations
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCovarianceProducts

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
import Mathlib.Tactic

/-! # Sum the scalar covariance birth over all arities -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The complete line and cofactor parts of the scalar exit satisfy
the observation-scale decay from the incoming sourced subword caps
and ordinary activities. Both covariance mark types use the same
chronological gain, independently of the cutoff. -/
theorem packet9_vacuumCovarianceExit_le_of_subwordCaps
    (D : KernelChart) (m : ℕ) {κ τ b κWide c₁ cΓ M θ δo K Cmark : ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ + τ) (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hθ₂ : 2 * θ ≤ 1 / 4)
    (hθm : 2 * θ * (m : ℝ) ≤ 3 / 128) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hδo : 0 ≤ δo) (hδo' : δo ≤ 1) (hsmall : c₁ / cΓ * δo ≤ 1) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (J l j : ℕ), j+1 = J+l →
    ∀ (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ) {δ : ℝ}, 0 ≤ δ →
    D.item5ShellControl (j+1) (P.oldPair (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (Q.oldPair (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (P.toPrimitive.paired (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (Q.toPrimitive.paired (j+1)) κWide c₁ cΓ M →
    P.RelativePairing Q (j+1) κWide c₁ cΓ M δ →
    1 + (P.history (j+1)).2 ≠ 0 → 1 + (Q.history (j+1)).2 ≠ 0 →
    let d := j+1
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d+1)
    let s := infraredScale D.shell d
    let H : Hist d := fun a => Y.history a.val
    let U := packet9SourcedCutoffInput (D := D) H (Y.source d) F τ (fun _ => True) (Y.addressRemainder d)
    let ζ := 1 + (Q.history d).2
    let activity := ‖ζ‖ * δ + ‖(Q.history d).2 - (P.history d).2‖
    let a := Real.sqrt ((max 1 (max ‖1 + (P.history d).2‖ ‖ζ‖) * cΓ) / ‖ζ‖) / b
    4 * a ≤ 1 / 4 →
    (∀ r (owner : Fin (m+1) → Fin (r+1)) i, i ∉ Set.range owner →
      inheritedEmptyChildBudget Y Y j F κ τ b (M*s) (fun _ => True) (owner 0) i ≤ ENNReal.ofReal δo) →
    (∀ r (owner : Fin (m+1) → Fin (r+1)) i, i ∈ Set.range owner →
      let q := (item5AllocationSlots owner i).length - 1
      packet9TestedPositiveCoverMass U
        (fun k => A (item5AllocationSlotsEquiv owner i k).val) κ b s ≤
          ENNReal.ofReal (packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4)^l * K)) →
    activity ≤ max 1 Cmark * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J) →
    packet9RouteBLastVacuumMassByMark P Q d F A κ τ true ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l) := by
  obtain ⟨Ccol, hCcol, hAlloc⟩ := packet9_vacuumCovarianceBirth_le_allocations
  obtain ⟨C, hC, hArity⟩ := packet9_birthVacuumCovarianceAritySeries_le_observationDecay
    (Cmark := Ccol * max 1 Cmark) (K := K) D.shell m (div_nonneg h₁.le hΓ.le) (div_nonneg hΓ.le h₁.le)
    hθ hθ' hδo hδo' hsmall (zero_le_one.trans hK) hθm
  refine ⟨C, hC, ?_⟩
  intro P Q J l j hj F A δ hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ d Y s H U ζ activity a
    hReserve hOrd hS hActivity
  let S r (owner : Fin (m+1) → Fin (r+1)) i :=
    packet9TestedPositiveCoverMass U (fun t => A (item5AllocationSlotsEquiv owner i t).val) κ b s
  let E r (owner : Fin (m+1) → Fin (r+1)) i :=
    ∑ c ∈ Item5CenteredState.selection D d [], ∑' n, ∑ l,
      emptyChildLabelMass Y Y j F κ τ b (M*s) (fun _ => True) (owner 0) i c n l
  have hOrdFin r (owner : Fin (m+1) → Fin (r+1)) i (hi : i ∉ Set.range owner) :=
    packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget Y Y j F κ τ b M (owner 0) i
      ((hOrd r owner i hi).trans_lt ENNReal.ofReal_lt_top)
  have hE r (owner : Fin (m+1) → Fin (r+1)) i (hi : i ∉ Set.range owner) :
      E r owner i ≤ ENNReal.ofReal δo := by
    have hsum := emptyChildLabelMass_sum_components Y Y j F κ τ b (M*s) hb (fun _ => True)
      (owner 0) i (hOrdFin r owner i hi).1 (hOrdFin r owner i hi).2
    exact hsum.trans_le (hOrd r owner i hi)
  have hbound := hAlloc P Q j F A hb hκ hRate hWide hθ hθ' h₁ hΓ hM hδ
    hP hQ hScaledP hScaledQ hPQ hζP hζQ hReserve
    (fun r owner i hi => (hOrdFin r owner i hi).1) (fun r owner i hi => (hOrdFin r owner i hi).2)
    (fun r owner i hi => (hS r owner i hi).trans_lt ENNReal.ofReal_lt_top)
    (fun r owner i hi => (hE r owner i hi).trans_lt ENNReal.ofReal_lt_top)
  let B r (owner : Fin (m+1) → Fin (r+1)) :=
    ENNReal.ofReal (Ccol * activity) * ∏ i, if i ∈ Set.range owner then S r owner i else E r owner i
  have hActivity' : Ccol * activity ≤ max 1 (Ccol * max 1 Cmark) * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J) := by
    refine (mul_le_mul_of_nonneg_left hActivity hCcol.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine hbound.trans ?_
  have hd : d = J+l := hj
  let p r (owner : Fin (m+1) → Fin (r+1)) :=
    (Finset.univ.filter (fun i : {i : Fin (r+1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
  change (∑' r, ∑ owner, ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ *
    (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
    ((cΓ / c₁) ^ ((1-θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ))))) *
    (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1/2 : ℝ)^r) * B r owner)) ≤ _
  rw [show s = infraredScale D.shell (J+l) from congrArg (infraredScale D.shell) hd]
  apply hArity J l B
  intro r owner
  apply packet9_birthVacuumCovarianceProduct_le_of_subwordCaps D.shell J l owner hθ₂ hK hδo (S r owner) (E r owner)
  · intro i hi
    exact hS r owner i (by simpa [Set.mem_range] using hi)
  · intro i hi
    exact hE r owner i (by simpa [Set.mem_range] using hi)
  · exact hActivity'

end TiltedIsing.Impl.RG.Weak51
end
