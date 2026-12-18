-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusSubsetEngineering
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import Mathlib.Tactic

/-! # Summing retained torus subsets of a connected tuple -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem positionSubsetSum_le_of_treeBound
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool} (hr : 0 < r)
    (B Γ a A : ℝ) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (ha : 0 ≤ a) (hReserve : a + 4*Real.sqrt Γ ≤ A)
    (w : NativePositionRetainedSubset f β → ℝ≥0∞) (common : ℝ≥0∞)
    (h : ∀ K, w K ≤ common *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
        ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))) :
    ∑' K, w K ≤ common *
      ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k)) := by
  classical
  let Slots := ∀ i, Finset (Fin (f i))
  let slots : NativePositionRetainedSubset f β → Slots := NativePositionRetainedSubset.slots
  have hInjective : Function.Injective slots := by
    rintro ⟨K, _, _, _⟩ ⟨K', _, _, _⟩ hEq
    change K = K' at hEq
    subst K'
    rfl
  let : Fintype (NativePositionRetainedSubset f β) := Fintype.ofInjective slots hInjective
  let Cost (S : Slots) :=
    ENNReal.ofReal (a^(∑ i, (S i).card)) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (S i).card)) : ℝ≥0∞) *
        (ENNReal.ofReal B)^r * ENNReal.ofReal (Γ^((∑ i, (f i - (S i).card))/2 - r)))
  have hPair (K : NativePositionRetainedSubset f β) :
      (∑ l, (f l - (K.slots l).card))/2 = K.pairs := by
    let p := Classical.choice (centeredProjected_placement_exists K.slots)
    rw [← p.property.2, referenceUV_torusPlaced_sum_capacity β p.val K.balanced]
    change (2 * K.pairs) / 2 = K.pairs
    omega
  rw [tsum_fintype]
  calc
    _ ≤ ∑ K : NativePositionRetainedSubset f β, common * Cost (slots K) := by
      apply Finset.sum_le_sum
      intro K _
      refine (h K).trans_eq ?_
      congr 1
      dsimp only [Cost, slots]
      rw [← K.degree_eq, hPair K, ENNReal.ofReal_mul (q := Γ^(K.pairs-r)) (by positivity),
        ENNReal.ofReal_mul (q := B^r) (by positivity), ENNReal.ofReal_pow hB]
      ac_rfl
    _ = common * ∑ K : NativePositionRetainedSubset f β, Cost (slots K) := by rw [Finset.mul_sum]
    _ ≤ common * ∑ S : Slots, Cost S := by
      apply mul_le_mul' le_rfl
      exact Finset.sum_le_sum_of_injOn slots
        (fun _ _ _ _ h => hInjective h) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      simpa only [Cost, Nat.add_sub_cancel, show r+1-2 = r-1 by omega] using
        referenceUV_torusShell_retainedSelectionReserve_sharp (by omega : 2 ≤ r+1)
          f Γ B a A hΓ hB ha hReserve

/-- The whole retained-subset sum on a connected torus tuple uses the
sharp branching count. The signed difference uses that same count
after the changed input is selected. -/
theorem selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool) (_hr : 0 < r)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ), 0 ≤ a → a + 4*Real.sqrt Γ ≤ A →
        let T := (packet7InitialRadius D / 2) * L
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
        let M (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂μ.variation
        let Wout (K : NativePositionRetainedSubset f β)
            (μ : VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂μ.variation
        let C := (‖factor‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
          ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))
        let row := fun (K : NativePositionRetainedSubset f β) (U : Inputs) =>
          K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          (∀ K, IsFiniteMeasure (row K U).variation) ∧
          (∑' K, Wout K (row K U)) ≤ (∏ k, M k (U k)) * C) ∧
        (∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
          (∑' K, Wout K (row K U - row K V)) ≤
            (∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * C) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hBound⟩ :=
    selectedPositionTorusRetainedSubset_engineeringMass_of_inputMass P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ₀, ?_⟩
  intro i g j D R hz L hL _ _ κ hκ hcap r m f src β hr root dirs hDirs hEven keepSource
    inputScale orderFactor a A ha hReserve T factor Inputs M Wout C row
  have hEach (K : NativePositionRetainedSubset f β) :=
    hBound i g j hz hL κ hκ hcap K root dirs hDirs hEven keepSource inputScale orderFactor a ha
  let E := ‖factor‖ₑ *
    ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  have hSum (w : NativePositionRetainedSubset f β → ℝ≥0∞) (input : ℝ≥0∞)
      (h : ∀ K, w K ≤ input *
        (E * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
          ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r))))) :
      ∑' K, w K ≤ input * C := by
    have hb K := (h K).trans_eq (mul_assoc input E _).symm
    exact (positionSubsetSum_le_of_treeBound hr B Γ a A hB.le hΓ ha hReserve w (input*E) hb).trans_eq
      (mul_assoc input E _)
  constructor
  · intro U _
    exact ⟨fun K => ((hEach K).1 U).1, hSum _ _ (fun K => ((hEach K).1 U).2)⟩
  · intro U V _ _
    exact hSum _ _ (fun K => (hEach K).2 U V)

end TiltedIsing.Impl.Reference.Packet7R1
