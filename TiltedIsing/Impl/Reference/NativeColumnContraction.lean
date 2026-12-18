-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnEvolution
public import TiltedIsing.Impl.Reference.NativeColumnNoncontact
import Mathlib.Tactic

/-! # Combining the marked row budgets at the small-disc ratios -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The carry and Wick rows are independent of both the bare contacts
and the subtraction of the local source unit. -/
theorem nativePositionColumnRowsT_eq_shellRowsT_of_noncontact
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (x : Alg (irDim (packet7InitialRadius D) L))
    (α : ∀ m, NativePositionLocalLabel m → ℂ)
    (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1)
    (hl : ∀ d, l ≠ .contact d) :
    nativePositionColumnRowsT labels D g w j L U x 1 l =
      nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L U α 1 l := by
  rw [nativePositionColumnRowsT_eq_of_ne_active labels D g w j L U x l
    (hl (nativePositionLocalPairColors (decide (w = 1))))]
  cases l with
  | carry => rfl
  | wick => rfl
  | contact d => exact (hl d rfl).elim

/-- The actual centred marked rows contract at the source-path rate at
positive depth. The first shell uses a single finite factor for the UV
carry. Both the incoming and outgoing ratios enter at this step. -/
theorem selectedPositionTorusColumnRowsT_mass_le_of_smallDiscInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ {L : ℝ}, ∀ hL : 0 < L,
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
      ∀ κ ρ e : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ → 0 ≤ e →
      let T := c/2*L
      let A := (24/25 : ℝ)*ρ
      let cost := nativePositionTorusTrimCost κ
      1 < R*T → θ*e ≤ 1/2 → 512*Γ/A^2 * cost ≤ 3/100 → 64*cost*θ*e ≤ 3/100 →
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
      Real.pi/T ≤ (1/1000)*(R/2) →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (x : Alg (irDim c L)),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (j = 0 ∨ ∀ l, ¬ NativePositionIrrelevantLabel labels 1 l → ∃ z, U 1 l = VectorMeasure.dirac 0 z) →
      (∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U n l).variation) < ⊤) →
      nativeJetFamilyMass (labels.degree 0) T κ A R R (labels.directions 0) (U 0) ≤ ENNReal.ofReal e →
      let M := nativeJetFamilyMass (labels.degree 1) T κ ρ R R (labels.directions 1) (U 1)
      M < ⊤ →
      let Y := nativeReceivingRemainder D g w L j x
      nativeChargeMap c L Y = Y →
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y →
      let Q := nativeReceivingLowModeProjection c L (j+1)
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
          (new.directions 1 l) (nativePositionShellRowsT_withContacts labels D g j L U 1 l)))
          (read (Q (nativeReceivingTransfer D g L j x)))) →
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1)
        (nativePositionColumnRowsT labels D g w j L U x 1) ≤
        (if j = 0 then ENNReal.ofReal ((1 + 12*(1/1000))*(32*cost + 6/100))
          else ENNReal.ofReal (decay (3/4))) * M := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hNoncontact⟩ :=
    selectedPositionTorusColumn_noncontact_mass_le_of_inputs P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j D c R hz hz' L hL _ _ _ κ ρ e hκ hcap hρ hGram he T A cost hRT hSmall hU hC
    hModes hπ I labels U x hDirs hAtom hWin hE M hM Y hCharge hTurn Q a new hReads
  let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
    (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
    (nativeDivisor D g j) (nativeDivisor D g (j+1)) U
  let E := nativeJetFamilyMass (labels.degree 0) T κ A R R (labels.directions 0) (U 0)
  let u := 512*Γ/A^2 * cost
  let b := 64*cost*θ
  let rate : ℝ≥0∞ := if j = 0 then 32 * ENNReal.ofReal cost else 51/100
  let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
    nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l) (nativePositionColumnRowsT labels D g w j L U x 1 l)
  let n := ∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
    ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}, mass l.val
  have hEs : ENNReal.ofReal θ * E ≤ 1/2 := by
    refine (mul_le_mul' le_rfl hE).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    exact (ENNReal.ofReal_le_ofReal hSmall).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])
  have hN : n ≤ (rate + ENNReal.ofReal u + ENNReal.ofReal b * E) * M := by
    convert hNoncontact i g j hz hL κ ρ hκ hcap hρ hGram hRT labels nativePositionLocalWordLabels
      U α hDirs hAtom hWin hEs using 1
    dsimp only [n]
    congr 1
    funext l
    dsimp only [mass]
    rw [nativePositionColumnRowsT_eq_shellRowsT_of_noncontact labels D g w j L U x α l.val l.property]
  have hRate : rate < ⊤ := by dsimp only [rate]; split <;> finiteness
  have hNFin : n < ⊤ := hN.trans_lt (ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hRate, ENNReal.ofReal_lt_top⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hE.trans_lt ENNReal.ofReal_lt_top)⟩) hM)
  have hOut := nativePositionColumnRowsT_mass_le_of_noncontactBudget labels D g w j L hL κ ρ
    (1/1000) hκ.le hρ (by norm_num) U x hModes hπ hz' hCharge hTurn hReads hNFin (le_refl n)
  have hcost : 0 ≤ cost := by dsimp [cost, nativePositionTorusTrimCost]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  change (∑' l, mass l) ≤ _
  by_cases hj : j = 0
  · have hc : ENNReal.ofReal b * E ≤ ENNReal.ofReal (3/100) := by
      refine (mul_le_mul' le_rfl hE).trans ?_
      rw [← ENNReal.ofReal_mul hb]
      exact ENNReal.ofReal_le_ofReal hC
    have hw : rate + ENNReal.ofReal u + ENNReal.ofReal b * E ≤ ENNReal.ofReal (32*cost + 6/100) := by
      simp only [rate, ite_eq_left hj]
      refine (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hU)) hc).trans_eq ?_
      rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      congr 1
      ring
    rw [ite_eq_left hj]
    refine hOut.trans ((mul_le_mul' le_rfl (hN.trans (mul_le_mul' hw le_rfl))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
  · rw [ite_eq_right hj]
    simp only [rate, ite_eq_right hj] at hN
    exact nativeColumnMass_le_decay_of_rowBudgets (by norm_num) le_rfl hu hU hb he hE hC hN hOut

end TiltedIsing.Impl.Reference.Packet7R1
