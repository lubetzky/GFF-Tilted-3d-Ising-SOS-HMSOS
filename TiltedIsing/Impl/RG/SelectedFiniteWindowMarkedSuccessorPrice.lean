-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorRows
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedFullPrice
import all TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedContactRawPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice
import Mathlib.Tactic

/-! # A common price for the one-mark Taylor branches and restored atoms -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor

open TiltedIsing.Impl.Reference Packet7R1

/-- The restored contact amplitude uses one inverse divisor and the
same raw price as its Taylor branches. -/
theorem contact_enorm_le_of_rawPrice (T κ R a : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 < κ) (hR : 0 < R) (ha : 0 < a) (G : NativePositionShellGeometry)
    (ζ : ℂ) (hInv : ‖ζ⁻¹‖ₑ ≤ 2) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (p : Cut) (l : NativePositionLocalLabel 1) (e : ℝ≥0∞)
    (hRaw : nativeJetMass T κ a R R ((cut p).directions (inputDirs p)) (raw G U col p) ≤ e) :
    ‖finiteWindowMarkedContactAt G (nativePositionTrimGeometryT T R hR) ζ U col l p‖ₑ ≤
      (2 * ENNReal.ofReal ((a^2)⁻¹)) * e :=
  (markedContact_enorm_le_raw_of_divisor (trim p) T κ a R hR hκ ha (cut p).colors ζ
    (raw G U col p) l).trans (mul_le_mul' (mul_le_mul' hInv le_rfl) hRaw)

/-- Budget the aggregate atoms from the same retained cut prices as the
Taylor branches, before the torus period and the field divisor. -/
theorem exists_rowPrice_of_rawPrice (κ ρ R a : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R) (ha : 0 < a)
    (e : Cut → ℝ≥0∞) (he : (∑' p, e p) < ⊤) :
    ∃ E : Row → ℝ≥0∞, (∑' p, E p) < ⊤ ∧
      ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        (G : NativePositionShellGeometry) (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3),
        ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ a → ‖ζ⁻¹‖ₑ ≤ 2 →
        (∀ p, nativeJetMass T κ a R R ((cut p).directions (inputDirs p)) (raw G U col p) ≤ e p) →
        ∀ p, nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ (label col p).2.1)
          (row G (nativePositionTrimGeometryT T R hR) ζ U col p) ≤ E p := by
  let C := 4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let D := 2 * ENNReal.ofReal ((a^2)⁻¹)
  let A (l : NativePositionLocalLabel 1) :=
    ENNReal.ofReal (ρ^(degree (.inr l)) * (Real.sqrt (R/2))^(degree (.inr l)) *
      (R/2)^(ordinaryJetOrder (dirs (.inr l)) + 1) / (R/2)^2)
  let E : Row → ℝ≥0∞ := Sum.elim (fun p => C * e p.1) (fun l => A l * (D * ∑' p, e p))
  refine ⟨E, ?_, ?_⟩
  · rw [show (∑' p, E p) = (∑' p : NativePositionTrimFamilyLabel trim, C * e p.1) +
        ∑' l, A l * (D * ∑' p, e p) from ENNReal.summable.tsum_sum ENNReal.summable]
    apply ENNReal.add_lt_top.mpr
    constructor
    · exact (finiteWindowTrimBranchPrice_tsum_le trim κ e).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) he)
    · rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun l _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) he)
  intro T _ _ _ G ζ U col hDiv hInv hRaw p
  simp only [nativeJetMass, directionOrder]
  change nativeJetMass T κ ρ (R/2) (R/2) (dirs p)
    (row G (nativePositionTrimGeometryT T R hR) ζ U col p) ≤ E p
  rcases p with p | l
  · letI : IsFiniteMeasure (raw G U col p.1).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR (cut p.1).degree_pos
        ((cut p.1).directions (inputDirs p.1)) (raw G U col p.1)
        ((hRaw p.1).trans_lt ((ENNReal.le_tsum p.1).trans_lt he))
    exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (cut p.1).degree_pos (cut p.1).degree_even
      (trim p.1) p.2 T κ ρ R a hR hκ hρ.le ζ hDiv (raw G U col p.1) (e p.1) (hRaw p.1)
  · have hTerm (p : Cut) :
        ‖finiteWindowMarkedContactAt G (nativePositionTrimGeometryT T R hR) ζ U col l p‖ₑ ≤
          D * e p := by
      exact contact_enorm_le_of_rawPrice T κ R a hκ hR ha G ζ hInv U col p l (e p) (hRaw p)
    change nativeJetMass T κ ρ (R/2) (R/2) (dirs (.inr l))
      (VectorMeasure.dirac 0 (∑' p, finiteWindowMarkedContactAt G (nativePositionTrimGeometryT T R hR)
        ζ U col l p)) ≤ A l * (D * ∑' p, e p)
    rw [nativeJetMass_dirac_contact ⟨.inr 0⟩]
    apply mul_le_mul' le_rfl
    exact enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum hTerm).trans_eq ENNReal.tsum_mul_left)

/-- The same incoming word envelope gives one summable price on the
actual retained one-mark cuts at every guarded torus period. -/
theorem exists_rawPrice_of_wordEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      (κ a A δ : ℝ) (M : PlaneInputIndex → ℝ≥0∞) (col : Fin 1 → Fin 3),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let x := ∑' q, envelopeActivity A δ j M q
      0 ≤ κ → κ ≤ κ₀ → 0 < a → 0 < A → 0 < δ →
      a+A/4 ≤ A → Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
      (∀ q, M q < ⊤) → x < ⊤ → ENNReal.ofReal (2*(B/Γ))*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      ∃ e : Cut → ℝ≥0∞, (∑' p, e p) < ⊤ ∧
        ∀ (L : ℝ) (hL : 0 < L) (z : ℂ) (U : SelectedPlaneWords),
          let T := packet7InitialRadius D/2*L
          letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
          ‖z‖ ≤ 1/2 → 1 ≤ R*L →
          (∀ q : PlaneInputIndex, Even q.1 → 0 < q.1 → q.2.1 ≤ 1 →
            torusReceivingWordMass T κ j U q ≤ M q) →
          ∀ p, nativeJetMass T κ a R R ((cut p).directions (inputDirs p))
            (raw (selectedTorusGeometryAtRatio D z j L) U col p) ≤ e p := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i j κ a A δ M col D R x hκ hκcap ha hA hδ hu hGram hConn hM hx hSmall
  let I := Σ r : ℕ, (Fin 1 → Fin (r+1)) × FiniteWindowGroupedCutIndex r
  let price (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M col p.2.1 p.2.2.1 p.2.2.2
  let inj (p : Cut) : I := ⟨p.1,(fun _ => p.2.1),p.2.2⟩
  have hInj : Function.Injective inj := by
    rintro ⟨r,i,p⟩ ⟨t,k,q⟩ h
    have hr : r = t := congrArg Sigma.fst h
    subst t
    have hs := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hAlloc : (fun _ : Fin 1 => i) = (fun _ : Fin 1 => k) := congrArg Prod.fst hs
    have hi : i = k := congrFun hAlloc 0
    have hp : p = q := congrArg Prod.snd hs
    subst k
    subst q
    rfl
  have he : (∑' p, price p) < ⊤ := finiteWindowGroupedRetainedPrice_full_series_lt_top
    (show 1 ≤ 2 by decide) j a A B Γ δ ha.le hA hB.le hΓ hδ hu hGram hConn M col hx hSmall
  refine ⟨price ∘ inj,(ENNReal.tsum_comp_le_tsum_of_injective hInj price).trans_lt he,?_⟩
  intro L hL z U T hz hSide hWords p
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp [R]; positivity) Fact.out⟩
  let alloc : Fin 1 → Fin (p.1+1) := fun _ => p.2.1
  exact (H i z κ a j L hL hκ hκcap hz hSide ha.le U M col alloc p.2.2.1 p.2.2.2
    (fun _ => hM _) (fun k => hWords _ (p.2.2.1 k).1.property.1 (p.2.2.1 k).1.property.2
      (by
        change Fintype.card {l : Fin 1 // alloc l = k} ≤ 1
        exact (Fintype.card_le_of_injective
          (Subtype.val : {l : Fin 1 // alloc l = k} → Fin 1) Subtype.val_injective).trans_eq
          (Fintype.card_fin 1)))).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor
