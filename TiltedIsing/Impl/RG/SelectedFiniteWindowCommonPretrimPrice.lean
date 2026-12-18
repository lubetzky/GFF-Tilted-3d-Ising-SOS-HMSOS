-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedPretrimEnvelope
public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass
public import TiltedIsing.Impl.RG.SelectedOccurrenceEnvelopeSum
import all TiltedIsing.Impl.Reference.SelectedOrdinaryNonlinearBudget
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import Mathlib.Tactic

/-! # A common untrimmed tuple envelope from grouped receiving prices -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem nativeJetMass_sourcePrice_le
    (T κ A δ : ℝ) (j : ℕ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹*T)] (U : SelectedPlaneWords)
    (M : PlaneInputIndex → ℝ≥0∞) {f m : ℕ}
    (β : Fin f → SelectedPlaneLeg) (χ : Fin m → Fin 3)
    (he : Even f) (hf : 0 < f) (hm : m ≤ 2)
    (hM : torusReceivingWordMass T κ j U ⟨f,m,β,χ⟩ ≤ M ⟨f,m,β,χ⟩) :
    let R := ((2 : ℝ)^j)⁻¹
    (ENNReal.ofReal δ)^m * nativeJetMass T κ A R R (selectedPlaneDirections ∘ β) (U f m β χ) ≤
      2 * envelopeActivity A δ j M ⟨f,m,β,χ⟩ := by
  intro R
  let k := ordinaryJetOrder (selectedPlaneDirections ∘ β)
  let c := (A * Real.sqrt R)^f * R^(k+m) / R^2
  let x := torusReceivingWordMass T κ j U ⟨f,m,β,χ⟩
  have hc : 0 ≤ c := by unfold c; positivity
  have hFact : ENNReal.ofReal (m.factorial : ℝ) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    interval_cases m <;> norm_num [Nat.factorial]
  have hEq :
      ENNReal.ofReal (m.factorial : ℝ) * ENNReal.ofReal (c * δ^m / m.factorial) =
        ENNReal.ofReal (c * δ^m) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  have hActivity : envelopeActivity A δ j M ⟨f,m,β,χ⟩ =
      ENNReal.ofReal (c * δ^m / m.factorial) * M ⟨f,m,β,χ⟩ := by
    have hgood : Even f ∧ 0 < f ∧ m ≤ 2 := ⟨he,hf,hm⟩
    simp only [envelopeActivity, ite_eq_left hgood, c, k, R,
      ordinaryJetOrder, Function.comp_apply]
  have hMass : nativeJetMass T κ A R R (selectedPlaneDirections ∘ β) (U f m β χ) =
      ENNReal.ofReal c * x := by
    change ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+m)/R^2) * x = ENNReal.ofReal c * x
    simp only [c, mul_pow]
  rw [hActivity, hMass, ← mul_assoc, ← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul (by positivity),
    mul_comm (δ^m), ← hEq, mul_assoc]
  exact mul_le_mul' hFact (mul_le_mul' le_rfl hM)

/-- A single set of incoming word prices gives a summable envelope for
the untrimmed connected tuples on every window it dominates. The price
is chosen before the period and cutoff, and covers both source allocations. -/
theorem selectedFiniteWindowCommonPretrimEnvelope_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ a A δ : ℝ) (j : ℕ),
      0 ≤ κ → κ ≤ κ₀ → 0 ≤ a → a + 4*Real.sqrt Γ ≤ A → 0 < δ →
      ∀ M : PlaneInputIndex → ℝ≥0∞, (∀ p, M p < ⊤) →
      let e (p : PlaneInputIndex) := 2 * envelopeActivity A δ j M p
      ENNReal.ofReal θ * (∑' p, e p) ≤ (2 : ℝ≥0∞)⁻¹ →
      let price (n : ℕ) (p : Fin (n+2) → PlaneInputIndex) :=
        32 * (ENNReal.ofReal θ^(n+1) * ∏ k, e (p k))
      (∑' n, ∑' p, price n p) < ⊤ ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (n : ℕ) (p : Fin (n+2) → PlaneInputIndex),
        let D := packet7C3SelectedChart P i
        let w : Window := ⟨D,L,hL,N⟩
        let R := ((2 : ℝ)^j)⁻¹
        let T := packet7InitialRadius D / 2 * L
        letI ht : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        letI hrt : Fact (0 < R*T) := ⟨mul_pos (by positivity) ht.out⟩
        ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
        let f k := (p k).1
        let src k := (p k).2.1
        let legs k := (p k).2.2.1
        let dirs k := selectedPlaneDirections ∘ legs k
        let β (k : Fin (n+2)) (l : Fin (f k)) := (legs k l).1
        ∀ {m : ℕ} (keep : Fin m ≃ Σ k, Fin (src k)) (U : SelectedPlaneWords)
          (factor : ℂ), ‖factor‖ₑ ≤ 1 →
          (∀ k, Even (f k)) → (∀ k, 0 < f k) → (∀ k, src k ≤ 2) →
          (∀ k, torusReceivingWordMass T κ j U (p k) ≤ M (p k)) →
          let K := NativePositionRetainedSubset f β
          let ν (S : K) := S.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
            0 dirs keep (fun k => U (f k) (src k) (legs k) (p k).2.2.2) (fun _ => 1) factor
          (ENNReal.ofReal δ)^m * nativeJetFamilyMass (fun S : K => S.degree)
            T κ a R R (fun S => S.directions dirs) ν ≤ price n p := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,hTuple⟩ := selectedFiniteWindowConnectedTuple_pretrimMass_of_inputMass P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g κ a A δ j hκ hc ha hRes hδ M hM e hSmall price
  let E := ∑' p, e p
  let base (n : ℕ) (p : Fin (n+2) → PlaneInputIndex) :=
    ENNReal.ofReal θ^(n+1) * ∏ k, e (p k)
  have ht : ENNReal.ofReal θ * E ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hSmall
  have hE : E < ⊤ := ENNReal.lt_top_of_mul_ne_top_right ht (ENNReal.ofReal_ne_zero_iff.mpr hθ)
  have hBase := nonlinearEnvelope_sum e (ENNReal.ofReal θ) hSmall base (fun _ _ => le_rfl)
  refine ⟨?_, ?_⟩
  · change (∑' n, ∑' p, 32 * base n p) < ⊤
    simp_rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) (hBase.trans_lt
      (ENNReal.mul_lt_top (by finiteness) (ENNReal.pow_lt_top hE)))
  · intro L hL N n p D w R T hz hside f src legs dirs β m keep U factor hFactor he hf hm hWords K ν
    let tpos : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let rtpos : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) tpos.out⟩
    let V k := U (f k) (src k) (legs k) (p k).2.2.2
    let mass k := nativeJetMass T κ A R R (dirs k) (V k)
    let d := ENNReal.ofReal δ
    have hA : 0 ≤ A := (add_nonneg ha (by positivity)).trans hRes
    have hDirs (k) (l : Fin (f k)) : (dirs k l).length ≤ 2 :=
      selectedPlaneDirections_length_le_two (legs k l)
    have hFin (k) : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V k).variation) < ⊤ :=
      (hWords k).trans_lt (hM (p k))
    have hRaw := hTuple i g κ a A j L hL N hκ hc ha hRes hz hside β
      (Nat.succ_pos n) 0 dirs keep V factor hDirs hf hFin
    have hSrc : m = ∑ k, src k := by
      simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keep
    have hInput (k) : d^(src k) * mass k ≤ e (p k) :=
      nativeJetMass_sourcePrice_le T κ A δ j hA hδ.le U M (legs k) (p k).2.2.2
        (he k) (hf k) (hm k) (hWords k)
    refine (mul_le_mul' le_rfl hRaw).trans ?_
    change d^m * (32 * ‖factor‖ₑ * ENNReal.ofReal θ^(n+1) * ∏ k, mass k) ≤ price n p
    calc
      _ = (32 * ‖factor‖ₑ * ENNReal.ofReal θ^(n+1)) * ∏ k, d^(src k) * mass k := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hSrc]
        ac_rfl
      _ ≤ (32 * 1 * ENNReal.ofReal θ^(n+1)) * ∏ k, e (p k) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl)
          (Finset.prod_le_prod fun k _ => hInput k)
      _ = price n p := by simp only [price, mul_one, mul_assoc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
