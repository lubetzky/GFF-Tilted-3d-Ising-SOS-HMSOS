-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSubsetWeights
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Incoming engineering budget for the actual plane subset rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem NativePositionRetainedSubset.coefficient_eq_zero_of_pairs_lt
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (h : K.pairs < r)
    (geometry : NativePositionShellGeometry) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    K.coefficient geometry root dirs keepSource U inputScale orderFactor = 0 := by
  classical
  let A := K.occurrences
  let : IsEmpty (JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :=
    ⟨fun H => by
      have hLength : H.1.val.toList.length = r :=
        wickSpanningTrees_toList_length H.1.val H.1.property
      have hPairs : H.1.val.toList.length ≤ K.pairs := contractionHistory_le H.2.val
      omega⟩
  unfold NativePositionRetainedSubset.coefficient
  simp only [Finset.univ_eq_empty, Finset.sum_empty]

/-- The common plane subset rows satisfy the retained-selection reserve
in the incoming engineering units. The bound includes the actual
logarithm factorial and each input field divisor. -/
theorem selectedPositionPlaneRetainedSubset_engineeringMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a : ℝ), 0 ≤ a →
        let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ i, Win i < ⊤) →
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let ν := K.coefficient (nativePositionShellGeometryP D g j)
            root dirs keepSource U inputScale orderFactor
        IsFiniteMeasure ν.variation ∧
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂ν.variation) ≤
          (∏ k, Win k) * (‖factor‖ₑ *
            ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  let G : ℝ := 384 / Real.pi^2
  let Γ := max 1 (16*G)
  refine ⟨16*B, Γ, κ₀, by positivity, le_max_left _ _, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r m f src β K root dirs hDirs hSlots keepSource U inputScale orderFactor
    a ha Win hWin factor ν
  obtain ⟨hFinite, hMass⟩ := hBound i g j hz κ hκ hcap K root dirs hDirs hSlots keepSource U
    inputScale orderFactor hWin
  refine ⟨hFinite, ?_⟩
  by_cases hq : r ≤ K.pairs
  · have hR : 0 < R := by dsimp [R]; positivity
    have hG : 0 ≤ G := by dsimp [G]; positivity
    let Tree := (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞)
    let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    let F := (a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))
    let C := (B/R)^r * (G*R)^(K.pairs-r) * (2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)
    let E := (Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)
    let M := a^K.degree * (16*B)^r * Γ^(K.pairs-r)
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hF : 0 ≤ F := by dsimp only [F]; positivity
    have hCost : F * C ≤ E * M := by
      refine (K.planeCost_le dirs hDirs hq a B G R ha hB.le hG hR).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        hE
      exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    change (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂ν.variation) ≤
      (∏ k, Win k) * (Tree * (‖factor‖ₑ * ENNReal.ofReal C)) at hMass
    calc
      _ ≤ ENNReal.ofReal F * ((∏ k, Win k) * (Tree * (‖factor‖ₑ * ENNReal.ofReal C))) :=
        mul_le_mul' le_rfl hMass
      _ = (∏ k, Win k) * (‖factor‖ₑ * Tree * ENNReal.ofReal (F*C)) := by
        rw [ENNReal.ofReal_mul (q := C) hF]
        ac_rfl
      _ ≤ (∏ k, Win k) * (‖factor‖ₑ * Tree * ENNReal.ofReal (E*M)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hCost))
      _ = _ := by
        rw [ENNReal.ofReal_mul (q := M) hE]
        change _ = (∏ k, Win k) * (‖factor‖ₑ * ENNReal.ofReal E) * (Tree * ENNReal.ofReal M)
        ac_rfl
  · have hZero : ν = 0 := K.coefficient_eq_zero_of_pairs_lt (Nat.lt_of_not_ge hq) _ _ _ _ _ _ _
    rw [hZero, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero]
    exact zero_le

/-- The connected plane tuple budget sums the common subset labels
before summing incoming tuples. It uses the same sharp branching
reserve as the torus shell. -/
theorem selectedPositionPlaneConnectedTuple_engineeringMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool) (hr : 0 < r)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ),
        0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ i, Win i < ⊤) →
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let ν (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale orderFactor
        (∀ K, IsFiniteMeasure (ν K).variation) ∧
        (∑' K : NativePositionRetainedSubset f β,
          ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            ∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂(ν K).variation) ≤
          (∏ k, Win k) * (‖factor‖ₑ *
            ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
          ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k)) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hBound⟩ :=
    selectedPositionPlaneRetainedSubset_engineeringMass_of_inputMass P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r m f src β hr root dirs hDirs hSlots keepSource U inputScale orderFactor
    a A ha hReserve Win hWin factor ν
  let Slots := ∀ i, Finset (Fin (f i))
  let slots : NativePositionRetainedSubset f β → Slots := NativePositionRetainedSubset.slots
  have hInjective : Function.Injective slots := by
    rintro ⟨K, _, _, _⟩ ⟨K', _, _, _⟩ h
    change K = K' at h
    subst K'
    rfl
  let : Fintype (NativePositionRetainedSubset f β) := Fintype.ofInjective slots hInjective
  let Cost (S : Slots) :=
      ENNReal.ofReal (a^(∑ i, (S i).card)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (S i).card)) : ℝ≥0∞) *
          (ENNReal.ofReal B)^r * ENNReal.ofReal (Γ^((∑ i, (f i - (S i).card))/2 - r)))
  let Common :=
    (∏ k, Win k) * (‖factor‖ₑ *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)))
  have hPair (K : NativePositionRetainedSubset f β) :
      (∑ l, (f l - (K.slots l).card))/2 = K.pairs := by
    let p := Classical.choice (centeredProjected_placement_exists K.slots)
    rw [← p.property.2, referenceUV_torusPlaced_sum_capacity β p.val K.balanced]
    change (2 * K.pairs) / 2 = K.pairs
    omega
  have hEach (K : NativePositionRetainedSubset f β) :=
    hBound i g j hz κ hκ hcap K root dirs hDirs hSlots keepSource U inputScale orderFactor a ha hWin
  refine ⟨fun K => (hEach K).1, ?_⟩
  rw [tsum_fintype]
  calc
    _ ≤ ∑ K : NativePositionRetainedSubset f β, Common * Cost (slots K) := by
      apply Finset.sum_le_sum
      intro K _
      refine (hEach K).2.trans_eq ?_
      let Tree := (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞)
      change Common * (Tree * ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r))) =
        Common * Cost (slots K)
      apply congrArg (Common * ·)
      change Tree * ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)) =
        ENNReal.ofReal (a^(∑ l, (K.slots l).card)) *
          (Tree * (ENNReal.ofReal B)^r *
            ENNReal.ofReal (Γ^((∑ l, (f l - (K.slots l).card))/2 - r)))
      rw [← K.degree_eq, hPair K, ENNReal.ofReal_mul (q := Γ^(K.pairs-r)) (by positivity),
        ENNReal.ofReal_mul (q := B^r) (by positivity), ENNReal.ofReal_pow hB.le]
      ac_rfl
    _ = Common * ∑ K : NativePositionRetainedSubset f β, Cost (slots K) := by rw [Finset.mul_sum]
    _ ≤ Common * ∑ S : Slots, Cost S := by
      apply mul_le_mul' le_rfl
      exact Finset.sum_le_sum_of_injOn slots
        (fun _ _ _ _ h => hInjective h) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      simpa only [Cost, Nat.add_sub_cancel, show r+1-2 = r-1 by omega] using
        referenceUV_torusShell_retainedSelectionReserve_sharp (by omega : 2 ≤ r+1)
          f Γ B a A hΓ hB.le ha hReserve

end TiltedIsing.Impl.Reference.Packet7R1
