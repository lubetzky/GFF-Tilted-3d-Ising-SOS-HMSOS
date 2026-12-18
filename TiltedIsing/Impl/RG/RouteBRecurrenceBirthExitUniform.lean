-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExit
public import TiltedIsing.Impl.RG.RouteBRecurrenceCommonReserves
public import TiltedIsing.Impl.RG.SampledSourceMass

import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourcePairedShellControl
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import Mathlib.Tactic

/-! # The uniform last-switch fee on the tested recurrence -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The final-switch fee holds with a constant chosen before the
sampled profiles and dilation, using the common predecessor weights
and the two prescribed runs at those weights. -/
theorem packet9_lastVacuumExit_uniform_of_admissible
    {D : KernelChart} (m : ℕ)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hCz : Cz * δ ^ 2 ≤ 1 / 96) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (hθm : 2 * θ * (m : ℝ) ≤ 3 / 128)
    (side : ℕ → ℝ) (hside : ∀ q, 0 ≤ side q)
    (hδo : (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ ≤ 1)
    (hsmall : (c₁ / cΓ) * ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1)
    (e R : ℝ) (S : ℕ × ℕ → ℝ) (μ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ), 0 < J →
    ∀ (profiles : Fin (m+1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles e R S profiles →
    ∀ k : ℕ+, (k : ℝ) * infraredScale D.shell J < 2 →
    let A := packet9LatticeProfiles profiles k
    let z := ((m+1).factorial : ℂ) * (((μ ^ (m+1))⁻¹ : ℝ) : ℂ)
    (∀ d, P.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 d) →
    (∀ d, Q.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 d) →
    (∀ d, P.DifferenceBudget Q κWide (2*b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1/32)^i) d) →
    ∀ l F,
    (∀ q (slots : Fin (q+1) ↪o Fin (m+1)) p,
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ (J+l) (some p) ≤
        ENNReal.ofReal (packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1/4)^l * side q)) →
    ‖z‖ₑ * packet9RouteBWeightedRootedVacuumMass P Q A κ τ (J+l) F (some (Fin.last (J+l))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l / 2) := by
  obtain ⟨B, hB, hMass⟩ := packet9LatticeProfiles_sampledMass_and_pointwise (m := m+1) e R S
  let n := (Fintype.card (Fin 2 → JetLeg) : ℝ)
  let L₀ := 2 * (n * b^2 * Cs) * (2*B)
  let L₁ := (n * b^2 * a₀) * (2*B)
  let V (q : ℕ) := max (side q + L₀) (18*a₀*side q + L₁)
  let K := 1 + ∑ q : Fin (m+1), V q
  have hL₀ : 0 ≤ L₀ := by unfold L₀ n; positivity
  have hL₁ : 0 ≤ L₁ := by unfold L₁ n; positivity
  have hV q : 0 ≤ V q := (add_nonneg (hside q) hL₀).trans (le_max_left ..)
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hV _)
  have hCaps q (hq : q ≤ m) : side q + L₀ ≤ K ∧ 18*a₀*side q + L₁ ≤ K := by
    let i : Fin (m+1) := ⟨q, Nat.lt_succ_of_le hq⟩
    have h : V q ≤ K :=
      (Finset.single_le_sum (f := fun i : Fin (m+1) => V i) (fun _ _ => hV _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact ⟨(le_max_left ..).trans h, (le_max_right ..).trans h⟩
  let U := 2*(6*b^2+5*b^4) + 2*M*b^2*(1+∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
    + 18*(B₀*δ)
  let Cmark := max ((193/96 : ℝ)*a₀) ((Item5InputComponent.all.card : ℝ) * (U*a₀))
  have hCmark : (193/96 : ℝ)*a₀ ≤ max 1 Cmark := (le_max_left ..).trans (le_max_right ..)
  have hRatio : (2*c₁)/(2*cΓ) = c₁/cΓ := by field_simp
  obtain ⟨C, hC, hExit⟩ := packet9_lastVacuumExit_le_of_subwordCaps (θ := θ) m hCommon
    (c₁' := 2*c₁) (cΓ' := 2*cΓ) (by positivity) (by positivity) hδ hδε ha₀ hB₀ hκ hb hτ hM
    hCz hRate hWide hθ hθ₂ hθm side K L₀ L₁ Cs Cmark μ hK hL₀ hL₁ hCs hside hCaps hδo
    (by rw [hRatio]; exact hsmall) hCmark
  refine ⟨C, hC, ?_⟩
  intro P Q J hJpos profiles hp k hk A z hP hQ hPQ l F hIn
  let d := J+l
  let j := d-1
  have hd : j+1 = d := by unfold j d; omega
  let X := P.toPrimitive.replaceBefore Q.toPrimitive d
  let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d+1)
  let ζ := 1 + (P.history d).2
  let ξ := 1 + (Q.history d).2
  let a := a₀ * decay (1/32)^d
  let N : ℝ := B * (k : ℝ)
  have ha : 0 ≤ a := mul_nonneg ha₀ (pow_nonneg (decay_pos _).le _)
  obtain ⟨_, hsmallP, _, hsourceP, hOldP⟩ := (hP d).2.2.2.2.2.2 d le_rfl
  obtain ⟨_, hsmallQ, _, hsourceQ, hOldQ⟩ := (hQ d).2.2.2.2.2.2 d le_rfl
  obtain ⟨hζlo, hζhi⟩ := Item5PrescribedExpansion.ratio_norm_bounds (hsmallP.trans hCz)
  obtain ⟨hξlo, hξhi⟩ := Item5PrescribedExpansion.ratio_norm_bounds (hsmallQ.trans hCz)
  let shell (g : JetKernelOneStepPairingData D.p) :=
    D.item5ShellControl d g κWide (2*c₁) (2*cΓ) M
  have hPairedP : shell (P.toPrimitive.paired d) :=
    P.pairedShellControl_of_oldPair_and_ratio_bound d hOldP (by norm_num) (hζhi.trans (by norm_num))
  have hPairedQ : shell (Q.toPrimitive.paired d) :=
    Q.pairedShellControl_of_oldPair_and_ratio_bound d hOldQ (by norm_num) (hξhi.trans (by norm_num))
  have hShellX : shell (X.paired d) := by
    change shell (if d < d then Q.toPrimitive.paired d else P.toPrimitive.paired d)
    rw [ite_eq_right (Nat.lt_irrefl d)]
    exact hPairedP
  have hOld (g : JetKernelOneStepPairingData D.p)
      (h : D.item5ShellControl d g κWide c₁ cΓ M) : shell g := by
    have h' := D.item5ShellControl_rescale_of_norm_le d h (1 : ℂ) (K := 2)
      (by norm_num) (by norm_num)
    simpa only [item5_rescalePairing_one] using h'
  have hScale : 0 < infraredScale D.shell d := div_pos D.shell.dStar.property (by positivity)
  have hLeg (axis : Option (Fin 2)) (l : JetLeg) :
      0 ≤ item5CenteredLegCost (M * infraredScale D.shell d) (infraredScale D.shell d) axis l := by
    cases axis with
    | none =>
      change 0 ≤ (1 : ℝ) * infraredScale D.shell d ^ l.2.order
      exact mul_nonneg zero_le_one (pow_nonneg hScale.le _)
    | some i =>
      change 0 ≤ (M * infraredScale D.shell d) * infraredScale D.shell d ^ l.2.order
      exact mul_nonneg (mul_nonneg hM hScale.le) (pow_nonneg hScale.le _)
  have hPair : P.RelativePairing Q d κWide (2*c₁) (2*cΓ) M a := by
    intro α β hAxes
    obtain ⟨hLine, hEntry⟩ := ((hPQ d).2.2.2 d le_rfl).2.2.2 α β hAxes
    constructor
    · intro l r
      refine ⟨(hLine l r).1, (hLine l r).2.trans ?_⟩
      gcongr <;> first | exact hLeg _ _ | linarith only [h₁]
    · intro l r
      refine (hEntry l r).trans ?_
      gcongr <;> first | exact hLeg _ _ | linarith only [hΓ]
  have hsource (V' : Item5PrimitivePrefix D) (hV' : V' = X ∨ V' = Y)
      (ed : CoefficientRgEdge) (i w : Fin 2) : ‖V'.source d ed i w‖ ≤ Cs := by
    rcases hV' with rfl | rfl
    · change ‖(if d < d then Q.source d else P.source d) ed i w‖ ≤ Cs
      simpa only [Nat.lt_irrefl, ite_false, zero_mul, Real.rpow_zero, mul_one] using hsourceP ed i w
    · change ‖(if d < d+1 then Q.source d else P.source d) ed i w‖ ≤ Cs
      simpa only [Nat.lt_succ_self, ite_true, zero_mul, Real.rpow_zero, mul_one] using hsourceQ ed i w
  have hMass' i : Summable (fun ed => ‖A i ed‖) ∧ (∑' ed, ‖A i ed‖) ≤ N :=
    ⟨packet9_latticeProfile_summable (profiles i) k, (hMass profiles hp k i).1⟩
  have hLoc := packet9_observationLocalPrice_le D.shell J l hB (le_rfl : N ≤ B*(k:ℝ)) hk
  have hLoc₀ : 2 * (n * b^2 * infraredScale D.shell d * Cs * N) ≤ L₀ * decay (1/4)^l := by
    calc
      _ = (2 * (n*b^2*Cs)) * (infraredScale D.shell d * N) := by ring
      _ ≤ (2 * (n*b^2*Cs)) * ((2*B) * decay (1/4)^l) :=
        mul_le_mul_of_nonneg_left hLoc (by unfold n; positivity)
      _ = _ := by unfold L₀; ring
  have hLoc₁ : n * b^2 * infraredScale D.shell d * a₀ * N ≤ L₁ * decay (1/4)^l := by
    calc
      _ = (n*b^2*a₀) * (infraredScale D.shell d * N) := by ring
      _ ≤ (n*b^2*a₀) * ((2*B) * decay (1/4)^l) :=
        mul_le_mul_of_nonneg_left hLoc (by unfold n; positivity)
      _ = _ := by unfold L₁; ring
  have hCard : ((Item5CenteredState.selection D d []).card : ℝ) ≤
      (Item5InputComponent.all.card : ℝ) := by
    exact_mod_cast (by
      unfold Item5CenteredState.selection
      split
      · exact le_rfl
      · exact Finset.card_le_card (by simp [Item5InputComponent.all]) :
        (Item5CenteredState.selection D d []).card ≤ Item5InputComponent.all.card)
  have hCost : ((Item5CenteredState.selection D d []).card : ℝ) * (U*a₀) ≤ max 1 Cmark :=
    (mul_le_mul_of_nonneg_right hCard (by unfold U; positivity)).trans
      ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨_, _, _, hChild, hCov⟩ := packet9_uniformDegreeReserves
    (zero_lt_one.trans_le hb) hΓ.le hdegree hζlo hζhi hξlo hξhi
  have h := hExit P Q J l j hd F A (N := N)
  dsimp only at h
  rw [hd] at h
  exact h (hP d) (hQ d) (hPQ d) hShellX (hOld _ hOldP) (hOld _ hOldQ) hPairedP hPairedQ hPair
    hChild hCov hsource hMass' hLoc₀ hLoc₁ hCost hIn

end TiltedIsing.Impl.RG.Weak51
end
