-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedTupleCost
public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedTupleLists
public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedOrderScalar
import Mathlib.Algebra.BigOperators.Fin

/-! # Ordinary orders in the outgoing mass of the higher prepared steps -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters

private theorem stagedCumulantTestWithCovariance_finCongr_atPrescribedRatio
    (w : Window) (ζ : ℂ) (j : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    {m n : ℕ} (h : m = n) (Z : Fin m → PreparedCoords w) :
    stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u n (Z ∘ (finCongr h).symm) =
      stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u m Z := by
  subst n
  rfl

/-- The diagonal higher-step price for the actual ordinary order and fixed
lists that present the direction and ordinary inputs. -/
theorem stagedHigherOrder_outgoing_le_atPrescribedRatios_of_presentations
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A F : ℝ, 1 ≤ A ∧ 1 ≤ F ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ ζNext : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        ‖ζ‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L → ‖ζNext‖ ≤ 1 / 201 →
        ∀ H κ : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ →
        ∀ k p : ℕ, 0 < k → 2 ≤ k+p → ∀ lY lX : List (StagedTerm w),
          let z := Fin.append (fun _ : Fin k => stagedListValue lY)
            (fun _ : Fin p => stagedOrdinaryListValue lX)
          let v (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
            ((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (k+p) z
          stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedFieldDivision w (1 + ζNext)⁻¹ v)) ≤
            ENNReal.ofReal ((k.factorial : ℝ) * (A*F)^(k-1) * ((p+k).choose k : ℝ) * A^p) *
              ((stagedListMass H j lY)^k *
                ((lX.map fun t => ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel).sum)^p) := by
  classical
  obtain ⟨B, Γ, hB, hΓ, _, hPrice⟩ := stagedSelectedTuple_outgoing_le_atPrescribedRatios P
  let A : ℝ := max 1 (16*B/Γ)
  let F : ℝ := max 1 ((384 / Real.pi^2)/B)
  refine ⟨A, F, le_max_left _ _, le_max_left _ _, ?_⟩
  intro i ζ ζNext j L hL N w hz hs hZ H κ hH hκ k p hk hkp lY lX z v
  let r := k+p-1
  have hr : k+p = r+1 := by dsimp only [r]; omega
  have hr₀ : 0 < r := by dsimp only [r]; omega
  let e : Fin (k+p) ≃ Fin (r+1) := finCongr hr
  let root := e (Fin.castAdd p (⟨0, by omega⟩ : Fin k))
  have hNe (a : Fin p) (d : Fin k) : e (Fin.natAdd k a) ≠ e (Fin.castAdd p d) := by
    intro h
    have hval := congrArg Fin.val (e.injective h)
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  let o : Fin p ↪ {u : Fin (r+1) // u ≠ root} :=
    ⟨fun a => ⟨e (Fin.natAdd k a), hNe a _⟩,
      fun a d h => (Fin.natAddEmb k).injective (e.injective (congrArg Subtype.val h))⟩
  let o' := o.trans (Function.Embedding.subtype _)
  let ord (l : Fin (r+1)) := @decide (l ∈ Set.range o') (Classical.propDecidable _)
  have hY (a : Fin k) : ord (e (Fin.castAdd p a)) = false := by
    simp only [ord, decide_eq_false_iff_not]
    rintro ⟨d, hd⟩
    exact hNe d a hd
  have hX (a : Fin p) : ord (e (Fin.natAdd k a)) = true := by
    simp only [ord, decide_eq_true_eq]
    exact ⟨a, rfl⟩
  let cX (t : StagedTerm w) := ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel
  let cost (l : Fin (r+1)) (t : StagedTerm w) :=
    if ord l then cX t else t.mass H j
  let l (a : Fin (r+1)) := if ord a then lX else lY
  let multiplier := ((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹
  let C := ENNReal.ofReal ((‖multiplier‖ / (r+1).factorial) *
      (((r-1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ)^r) * (((384 / Real.pi^2)/B)^(r-p)))
  have Htuple := stagedSelectedTupleLists_outgoing_le_atPrescribedRatios_of_tupleCosts w ζ ζNext j H ord multiplier C cost
    (fun tt => hPrice i ζ ζNext j L hL N hz hs hZ H κ hH hκ hr₀ tt root o multiplier) l
  have hInput :
      (fun a => if ord a then stagedOrdinaryListValue (l a) else stagedListValue (l a)) =
        z ∘ e.symm := by
    funext a
    obtain ⟨d, rfl⟩ := e.surjective a
    refine Fin.addCases (fun b => ?_) (fun b => ?_) d
    · simp only [l, hY, Bool.false_eq_true, ite_false, Function.comp_apply,
        Equiv.symm_apply_apply, z, Fin.append_left]
    · simp only [l, hX, ite_true, Function.comp_apply, Equiv.symm_apply_apply, z, Fin.append_right]
  have hOut : (fun u => multiplier * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (r+1)
        (fun a => if ord a then stagedOrdinaryListValue (l a) else stagedListValue (l a))) = v := by
    funext u
    rw [hInput]
    exact congrArg (multiplier * ·) (stagedCumulantTestWithCovariance_finCongr_atPrescribedRatio w ζ j u hr z)
  have hProd : (∏ a, ((l a).map (cost a)).sum) =
      (stagedListMass H j lY)^k * ((lX.map cX).sum)^p := by
    rw [← e.prod_comp (fun a => ((l a).map (cost a)).sum), Fin.prod_univ_add]
    simp only [l, cost, hY, hX, Bool.false_eq_true, ite_false, ite_true, stagedListMass,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  dsimp only at Htuple
  rw [hOut, hProd] at Htuple
  refine Htuple.trans ?_
  gcongr
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hF : 0 ≤ F := zero_le_one.trans (le_max_left _ _)
  have hΓ₀ : 0 < Γ := zero_lt_one.trans_le hΓ
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (stagedSelectedOrder_scalar_le_of_pos k p hk hA hF)
  dsimp only [C, multiplier]
  gcongr
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- The outgoing ordinary-order estimate specialized to the selected pair of ratios. -/
theorem stagedHigherOrder_outgoing_le_of_presentations
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A F : ℝ, 1 ≤ A ∧ 1 ≤ F ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L → ‖stagedStepZ w g j‖ ≤ 1 / 201 →
        ∀ H κ : ℝ, 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ →
        ∀ k p : ℕ, 2 ≤ k → ∀ lY lX : List (StagedTerm w),
          let z := Fin.append (fun _ : Fin k => stagedListValue lY)
            (fun _ : Fin p => stagedOrdinaryListValue lX)
          let v (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
            ((k+p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ * stagedCumulantTest w g j u (k+p) z
          stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedStepDivision w g j v)) ≤
            ENNReal.ofReal ((k.factorial : ℝ) * (A*F)^(k-1) * ((p+k).choose k : ℝ) * A^p) *
              ((stagedListMass H j lY)^k *
                ((lX.map fun t => ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel).sum)^p) := by
  obtain ⟨A,F,hA,hF,hPrice⟩ := stagedHigherOrder_outgoing_le_atPrescribedRatios_of_presentations P
  refine ⟨A,F,hA,hF,?_⟩
  intro i g j L hL N w hz hs hZ H κ hH hκ k p hk lY lX
  exact hPrice i (zAt w g j) (stagedStepZ w g j) j L hL N hz hs hZ H κ hH hκ k p (by omega) (by omega) lY lX

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
