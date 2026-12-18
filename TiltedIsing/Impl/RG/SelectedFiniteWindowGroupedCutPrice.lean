-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCommonPretrimPrice
import TiltedIsing.Impl.Reference.PositionUndividedRowBudget

/-! # Connected cut mass at the common tuple price -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The incoming tuple price sees each vertex's full ordered field word,
source count, and colour list. -/
@[expose] noncomputable def finiteWindowAllocatedInputIndex {m k : ℕ}
    (col : Fin m → Fin 3) (alloc : Fin m → Fin k) (i : Fin k)
    (v : SelectedScalarInputWord) : PlaneInputIndex :=
  ⟨v.1.val, finiteWindowAllocationDegree alloc i, v.2,
    fun l => col ((finiteWindowAllocationSlots alloc).symm ⟨i,l⟩)⟩

/-- At a fixed allocation the price index retains the entire incoming word. -/
theorem finiteWindowAllocatedInputIndex_injective {m k : ℕ}
    (col : Fin m → Fin 3) (alloc : Fin m → Fin k) (i : Fin k) :
    Function.Injective (finiteWindowAllocatedInputIndex col alloc i) := by
  rintro ⟨⟨f,hf⟩,β⟩ ⟨⟨f',hf'⟩,β'⟩ h
  have e : f = f' := congrArg Sigma.fst h
  subst f'
  have hs := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hw := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  have eβ : β = β' := congrArg Prod.fst hw
  subst β'
  rfl

/-- The common pretrim price bounds the total mass of the exact grouped
cut rows of any fixed connected allocation. The estimate holds for all
cutoffs and periods on which the incoming words have the common price. -/
theorem finiteWindowGroupedConnectedCutMass_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ a A δ : ℝ) (j : ℕ),
      0 ≤ κ → κ ≤ κ₀ → 0 ≤ a → a + 4*Real.sqrt Γ ≤ A → 0 < δ →
      ∀ M : PlaneInputIndex → ℝ≥0∞, (∀ p, M p < ⊤) →
      let e (p : PlaneInputIndex) := 2 * envelopeActivity A δ j M p
      ENNReal.ofReal θ * (∑' p, e p) ≤ (2 : ℝ≥0∞)⁻¹ →
      let price (n : ℕ) (p : Fin (n+2) → PlaneInputIndex) :=
        32 * (ENNReal.ofReal θ^(n+1) * ∏ h, e (p h))
      (∑' n, ∑' p, price n p) < ⊤ ∧
      ∀ (L : ℝ) (hL : 0 < L) (N n : ℕ),
        let D := packet7C3SelectedChart P i
        let w : Window := ⟨D,L,hL,N⟩
        let R := ((2 : ℝ)^j)⁻¹
        let T := packet7InitialRadius D / 2 * L
        letI ht : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        letI hrt : Fact (0 < R*T) := ⟨mul_pos (by positivity) ht.out⟩
        ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
        ∀ {m : ℕ}, m ≤ 2 → ∀ (U : SelectedPlaneWords) (col : Fin m → Fin 3)
          (alloc : Fin m → Fin (n+2)),
          (∀ h v, let p := finiteWindowAllocatedInputIndex col alloc h v
            torusReceivingWordMass T κ j U p ≤ M p) →
          (ENNReal.ofReal δ)^m * finiteWindowGroupedCutMass (r := n+1)
            w g j κ a R R U col alloc ≤ ∑' p, price n p := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,h⟩ := selectedFiniteWindowCommonPretrimEnvelope_of_wordPrice P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g κ a A δ j hκ hκ0 ha hRes hδ M hM e hsmall price
  obtain ⟨hprice, hTuple⟩ := h i g κ a A δ j hκ hκ0 ha hRes hδ M hM hsmall
  refine ⟨hprice, ?_⟩
  intro L hL N n D w R T hz hs m hm U col alloc hWords
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) Fact.out⟩
  let E (p : Fin (n+2) → SelectedScalarInputWord) (h : Fin (n+2)) :=
    finiteWindowAllocatedInputIndex col alloc h (p h)
  have hE : Function.Injective E := fun p q hpq => funext fun h =>
    finiteWindowAllocatedInputIndex_injective col alloc h (congrFun hpq h)
  have hSrc (h : Fin (n+2)) : finiteWindowAllocationDegree alloc h ≤ 2 :=
    (show finiteWindowAllocationDegree alloc h ≤ m from by
      simpa only [finiteWindowAllocationDegree, Fintype.card_fin] using
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
          Fintype.card {l : Fin m // alloc l = h} ≤ Fintype.card (Fin m))).trans hm
  let K (p : Fin (n+2) → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p) :=
    finiteWindowGroupedCut p S
  let mass (p : Fin (n+2) → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p) :=
    nativeJetMass T κ a R R ((K p S).directions (fun h => selectedPlaneDirections ∘ (p h).2))
      (finiteWindowGroupedCutMeasure w g j U col alloc p S)
  have perTuple (p : Fin (n+2) → SelectedScalarInputWord) :
      (ENNReal.ofReal δ)^m * (∑' S, mass p S) ≤ price n (E p) := by
    let keep := finiteWindowAllocationSlots alloc
    let β (h : Fin (n+2)) := Prod.fst ∘ (p h).2
    let dirs (h : Fin (n+2)) := selectedPlaneDirections ∘ (p h).2
    let B := NativePositionRetainedSubset (fun h => (p h).1.val) β
    let V (h : Fin (n+2)) := U (p h).1.val (finiteWindowAllocationDegree alloc h)
      (p h).2 (fun l => col (keep.symm ⟨h,l⟩))
    let factor : ℂ := ((↑(n+1 : ℕ) : ℂ) + 1)⁻¹
    let raw (S : B) := nativeJetMass T κ a R R (S.directions dirs)
      (S.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
        0 dirs keep V (fun _ => 1) factor)
    have hFactor : ‖factor‖ₑ ≤ 1 := by
      rw [← ofReal_norm, show factor = ((↑(n+2 : ℕ) : ℂ))⁻¹ by simp [factor, Nat.cast_add] <;> ring,
        norm_inv, Complex.norm_natCast]
      apply ENNReal.ofReal_le_one.mpr
      apply inv_le_one_of_one_le₀
      exact_mod_cast (show 1 ≤ n+2 by omega)
    have hRaw : (ENNReal.ofReal δ)^m * (∑' S, raw S) ≤ price n (E p) :=
      hTuple L hL N n (E p) hz hs keep U factor hFactor
        (fun h => (p h).1.property.1) (fun h => (p h).1.property.2) hSrc (fun h => hWords h (p h))
    refine (mul_le_mul' le_rfl ?_).trans hRaw
    exact ENNReal.summable.tsum_le_tsum_of_inj (K p)
      (nativePositionRetainedSubsetOfSlots_injective (fun h => (p h).1.property.1) β)
      (fun _ _ => zero_le) (fun _ => le_rfl) ENNReal.summable
  change (ENNReal.ofReal δ)^m * (∑' p : Σ p, FiniteWindowPositiveCut p, mass p.1 p.2) ≤ _
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum perTuple).trans
    (ENNReal.summable.tsum_le_tsum_of_inj E hE (fun _ _ => zero_le)
      (fun _ => le_rfl) ENNReal.summable)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
