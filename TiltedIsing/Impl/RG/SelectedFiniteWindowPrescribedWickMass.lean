-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedWickSymbol
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedRawConnected
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedUnaryContact
import all TiltedIsing.Impl.Reference.PlaneUntrimmedMass
import Mathlib.Tactic

/-! # Finite untrimmed Wick mass at the incoming window ratio -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a prescribed incoming ratio, the unary and connected cut prices are summable
over Wick orders, incoming tuples and retained subsets on the incoming scale. -/
theorem selectedPositionOrdinaryWickCoefficientAtRatio_mass_lt_top
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1 / 4 → ‖z‖ ≤ 1 / 4 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
        (dirs : ∀ l, Fin (f l) → List (Fin 2))
        (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l, 0 < f l) → (∀ l, Even (f l)) → (∀ l k, (dirs l k).length ≤ 2) →
      ∀ a A : ℝ, 0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A →
        a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let E := nativeJetPlaneFamilyMass f κ A R R dirs U
      E < ⊤ → ENNReal.ofReal θ * E ≤ 1 / 2 →
      nativeJetPlaneFamilyMass
        (fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree) κ a R R
        (fun x => x.2.val.directions (fun v => dirs (x.1.2 v)))
        (nativePositionOrdinaryWickCoefficientAtRatio D z j dirs U) < ⊤ := by
  classical
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneConnectedTuple_untrimmedMassAtRatio_of_inputMass P
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ :=
    selectedPositionPlaneProperUnary_untrimmedInputDifferenceAtRatio_le P
  refine ⟨θ, max Γc Γu, min κc κu, hθ, hΓc.trans (le_max_left ..), lt_min hκc hκu, ?_⟩
  intro i g j z D R hg hz κ hκ hcap I f col dirs U hpos heven hdirs a A ha hA hac hau hΓ E hE hsmall
  have hR : 0 < R := by dsimp [R]; positivity
  let w (l : I) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U l).variation
  let e (l : I) := ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
    R^(ordinaryJetOrder (dirs l)) / R^2) * w l
  change (∑' l, e l) < ⊤ at hE
  have hEeq : E = ∑' l, e l := rfl
  have hw (l : I) : w l < ⊤ := by
    have hTerm := (ENNReal.le_tsum (f := e) l).trans_lt hE
    dsimp only [e] at hTerm
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hTerm
    exact (lt_irrefl _ hTerm)
  let price (x : NativePositionOrdinaryWickIndex f col) :=
    ENNReal.ofReal ((a * Real.sqrt R)^x.2.val.degree *
        R^(ordinaryJetOrder (x.2.val.directions (fun v => dirs (x.1.2 v))))) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂(nativePositionOrdinaryWickCoefficientAtRatio D z j dirs U x).variation
  let M (r : ℕ) (p : Fin (r + 1) → I) :=
    ∑' K, price ⟨⟨r, p⟩, K⟩
  have hC (r : ℕ) (hr : 0 < r) (p : Fin (r + 1) → I) :
      M r p ≤ (14 * ENNReal.ofReal (R^2)) * ENNReal.ofReal θ^r * ∏ v, e (p v) := by
    as_aux_lemma =>
      have hres : a + 4 * Real.sqrt Γc ≤ A :=
        le_trans (by gcongr; exact le_max_left _ _) hac
      let keep : Fin 0 ≃ Σ _ : Fin (r+1), Fin 0 := Equiv.equivOfIsEmpty _ _
      have h := hConnected i g j z hg hz κ hκ (hcap.trans (min_le_left ..))
        (fun v => col (p v)) hr 0 (fun v => dirs (p v)) (fun v => hdirs (p v))
        (fun v => ⟨.inl ⟨0, hpos (p v)⟩⟩) keep (fun v => U (p v))
        (fun _ => 1) ((r + 1 : ℕ) : ℂ)⁻¹ a A ha.le hres (fun v => hw (p v))
      have hKeep : (keep : Fin 0 → _) = noSource r := Subsingleton.elim _ _
      dsimp only at h
      rw [hKeep] at h
      let cost (K : NativePositionRetainedSubset (fun v => f (p v)) (fun v => col (p v))) :=
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
            R^(ordinaryJetOrder (K.directions (fun v => dirs (p v))))) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
            ∂(K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0
              (fun v => dirs (p v)) (noSource r) (fun v => U (p v))
              (fun _ => 1) ((r + 1 : ℕ) : ℂ)⁻¹).variation
      have hSubsets : M r p ≤ ∑' K, cost K :=
        ENNReal.tsum_comp_le_tsum_of_injective
          (Subtype.val_injective (p := fun K => 0 < NativePositionRetainedSubset.pairs K)) cost
      refine hSubsets.trans (h.trans ?_)
      simp only [e, w, pow_zero, Nat.add_zero, div_one, one_pow, one_smul]
      apply mul_le_mul' _ le_rfl
      apply mul_le_mul' _ le_rfl
      have hInv : ‖((r + 1 : ℕ) : ℂ)⁻¹‖ₑ ≤ 1 := by
        rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
        exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀
          (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)))
      exact (mul_le_mul' le_rfl hInv).trans_eq (mul_one _)
  have hU (p : Fin 1 → I) :
      M 0 p ≤ (5 * ENNReal.ofReal (R^2 * (16 * Γu / A^2))) * e (p 0) := by
    as_aux_lemma =>
      have hp : p = fun _ => p 0 := funext fun v => congrArg p (Subsingleton.elim v 0)
      generalize heq : p 0 = l at hp ⊢
      rw [hp]
      have hsrc : (fun k : Fin 0 => ⟨(0 : Fin 1), k⟩) = noSource 0 := Subsingleton.elim _ _
      let : Nonempty (Fin (f l) ⊕ Fin 0) := ⟨.inl ⟨0, hpos l⟩⟩
      let : IsFiniteMeasure (U l).variation := ⟨by
        rw [← lintegral_one]
        exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y))
          |>.trans_lt (hw l)⟩
      let : IsFiniteMeasure (0 : VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ).variation := by
        rw [VectorMeasure.variation_zero]
        infer_instance
      have bound := hUnary i g j z hg hz κ hκ (hcap.trans (min_le_right ..))
        (heven l) (hpos l) (col l) (dirs l) (hdirs l) (U l) 0 a A ha.le hA hau
        ((le_max_right Γc Γu).trans hΓ) (hw l) (by simp)
      dsimp only at bound
      rw [hsrc] at bound
      have hZero (K : NativePositionProperUnarySubset (col l)) :
          K.val.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 (fun _ => dirs l)
            (noSource 0) (fun _ => 0) (fun _ => 1) 1 = 0 := by
        have heq := nativePositionOrdinaryCoefficient_eq_historyRowSum_atRatio D z j K.val
          (fun _ => dirs l) (fun _ => 0)
        simp only [Nat.zero_add, Nat.cast_one, inv_one, Nat.factorial_one, one_smul] at heq
        rw [heq]
        exact planeHistoryRowSumAtRatio_eq_zero_of_exists_zero _ _ _ _ _ _ _ _ _ _ _ _ _ 0 rfl
      simp only [sub_zero] at bound
      have hMass : M 0 (fun _ => l) ≤
          5 * (w l * ENNReal.ofReal ((Real.sqrt R)^f l * R^(ordinaryJetOrder (dirs l))) *
            ENNReal.ofReal ((16*Γu/A^2)*A^f l)) := by
        simp only [M, price, nativePositionOrdinaryWickCoefficientAtRatio,
          Nat.zero_add, Nat.cast_one, inv_one]
        refine le_trans (ENNReal.tsum_le_tsum ?_) bound
        intro K
        rw [hZero K, sub_zero]
      refine hMass.trans (le_of_eq ?_)
      have hΓu' : 0 ≤ Γu := by linarith
      have hFactor : ENNReal.ofReal ((Real.sqrt R)^f l * R^(ordinaryJetOrder (dirs l))) *
          ENNReal.ofReal ((16*Γu/A^2)*A^f l) =
          ENNReal.ofReal (R^2 * (16*Γu/A^2)) *
          ENNReal.ofReal (A^f l * (Real.sqrt R)^f l * R^(ordinaryJetOrder (dirs l)) / R^2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      simp only [e]
      rw [mul_assoc (w l), hFactor]
      ac_rfl
  have hPrice : (∑' x, price x) < ⊤ := by
    rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
    change (∑' r, ∑' p, M r p) < ⊤
    exact wickTuple_mass_lt_top E e _ _ _ hEeq.symm hE ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) (by simpa [div_eq_mul_inv] using hsmall) M hU hC
  have hFinal : ENNReal.ofReal ((R^2)⁻¹) * (∑' x, price x) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPrice
  rw [← ENNReal.tsum_mul_left] at hFinal
  unfold nativeJetPlaneFamilyMass
  refine (ENNReal.tsum_le_tsum fun x => le_of_eq ?_).trans_lt hFinal
  dsimp only [price]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp only [Nat.add_zero, mul_pow, div_eq_mul_inv]
  congr 2
  ring

end TiltedIsing.Impl.Reference.Packet7R1
