-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredTerminalTuple
import TiltedIsing.Impl.RG.DensityTransferJointTerminalZero
import TiltedIsing.Impl.RG.WardAbsoluteUnaryHistory
import all TiltedIsing.Impl.RG.DensityTransferTerminalMasked

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The joint insertion at ordinary order zero is anchored by its second
source. Its sole Wick history bounds the signed measure in variation. -/
theorem p8TerminalAnchoredTuple_zeroOrder_variation_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let d := packet7InitialRadius D / 2
    let T := d*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {f src : Fin 1 → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool)
      (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k, IsFiniteMeasure (U k).variation],
    (p8TerminalAnchoredTuple D g j L β dirs keep U).variation Set.univ ≤
      nativeJetMass T κ ρ R R (dirs 0) (U 0) := by
  classical
  obtain ⟨κ₀, hκ₀, hPrice⟩ := placedJointHistory_zeroOrder_weightedVariation_le P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j L hL D d T R G _ _ κ ρ hκ hκCap hρ hz f src β dirs hd hf keep U _
  have hHistory {q t : ℕ} (ht : t = 0)
      (A : GaussianOccurrenceFamily (Fin 1) (q+q+t))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k))
      (hb : A.blackVertex = fun k => (pick (.inl k)).1)
      (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
      (χ ψ : Fin q → Bool) :
      (terminalAnchoredHistorySum D g j L ht A pick χ ψ dirs keep U).variation Set.univ ≤
        nativeJetMass T κ ρ R R (dirs 0) (U 0) := by
    subst t
    let I := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let ν (H : I) := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
      A pick H 0 χ ψ dirs keep (.inr 1) U 1
    change (∑ H : I, ν H).variation Set.univ ≤ _
    have hEach (H : I) : (ν H).variation Set.univ ≤ nativeJetMass T κ ρ R R (dirs 0) (U 0) := by
      calc
        _ = ∫⁻ x, 1 ∂(ν H).variation := lintegral_one.symm
        _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(ν H).variation :=
          lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le _ _ hκ _
        _ ≤ _ := hPrice i g j hL κ ρ hκ hκCap hρ hz A pick hb hw 0 χ ψ dirs hd hf keep 1 U H
    have hCount : Fintype.card I = 1 :=
      WardMerger.nativePositionOneVertex_history_card q A.blackVertex A.whiteVertex
    calc
      _ ≤ ∑ H : I, (ν H).variation Set.univ := by
        simpa only [Measure.finsetSum_apply] using
          (VectorMeasure.variation_finsetSum_le Finset.univ ν) Set.univ
      _ ≤ ∑ _ : I, nativeJetMass T κ ρ R R (dirs 0) (U 0) :=
        Finset.sum_le_sum fun H _ => hEach H
      _ = _ := by simp [hCount]
  let slots : ∀ k, Fin (f k) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β slots
  unfold p8TerminalAnchoredTuple
  dsimp only
  by_cases hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · dsimp only [role, slots] at hbal
    simp only [dite_eq_left hbal]
    have ht : firstTreeRoleCount role .external = 0 := by
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (nativeCenteredExternalLabels β slots (fun a => Fin.elim0 a))
    let pick := centeredProjectedWickSlot β slots hbal
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hbal)
    exact hHistory ht A pick rfl rfl _ _
  · dsimp only [role, slots] at hbal
    simp [hbal]

/-- The inverse-area zero-order joint graph reads the same anchored
measure at every opposite-transfer sample. -/
theorem p8JointGraph_zero_anchoredMeasure_variation_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp [R]; positivity) (Fact.out : 0 < T)⟩
    let Q := nativeReceivingLowModeProjection c L j
    let w : Window := ⟨D,L,hL,0⟩
    ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 16 * Real.sqrt G ≤ ρ →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {I : Fin 1 → Type} (f : ∀ k, I k → ℕ) (src : Fin 1 → ℕ)
      (β : ∀ k a, Fin (f k a) → Bool × Bool) (dirs : ∀ k a, Fin (f k a) → List (Fin 2))
      (hd : ∀ k a l, (dirs k a l).length ≤ 2) (hf : ∀ k a, Even (f k a))
      (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k a, VectorMeasure ((Fin (f k a) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k a, IsFiniteMeasure (U k a).variation]
      (X : (ℤ × ℤ) → Fin 1 → Alg (irDim c L))
      (hX : ∀ n k, parityMap _ (X n k) = X n k)
      (M : ℝ≥0∞), M < ⊤ →
    (∀ k, (∑' a, nativeJetMass T κ ρ R R (dirs k a) (U k a)) ≤ M) →
    (∀ (n : ℤ × ℤ) k u, HasSum (fun a => (basis _).coord u
      (Q (finiteWindowTransferWord w (β k a) (dirs k a)
        (fun l => if keep.symm ⟨k,l⟩ = 0 then -n else n) (U k a))))
        ((basis _).coord u (Q (X n k)))) →
    ∃ μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ,
      μ.variation Set.univ ≤
        (4 : ℝ≥0∞)⁻¹ * M ∧
      ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode T n
        let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
        p8IndexedFourierChildReadout μ v =
          ((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) 0 (X n) scalarPart := by
  obtain ⟨κ₀, hκ₀, hPrice⟩ := p8TerminalAnchoredTuple_zeroOrder_variation_le P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j L hL D c T R G Q w κ ρ hκ hκCap hρ hz I f src β dirs hd hf keep U _
    X hX M hM hMass hRead
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp [R]; positivity) (Fact.out : 0 < T)⟩
  let row (a : ∀ k, I k) := p8TerminalAnchoredTuple D g j L
    (fun k => β k (a k)) (fun k => dirs k (a k)) keep (fun k => U k (a k))
  let mass (k : Fin 1) (a : I k) := nativeJetMass T κ ρ R R (dirs k a) (U k a)
  have hBudget : (∑' a, ENNReal.ofReal (((0 : ℕ).factorial : ℝ)⁻¹) * (row a).variation Set.univ) ≤ M := by
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, ENNReal.ofReal_one, one_mul]
    calc
      _ ≤ ∑' a : ∀ k, I k, ∏ k, mass k (a k) := by
        apply ENNReal.tsum_le_tsum
        intro a
        rw [Fin.prod_univ_one]
        exact hPrice i g j L hL κ ρ hκ hκCap hρ hz (fun k => β k (a k))
          (fun k => dirs k (a k)) (fun k => hd k (a k)) (fun k => hf k (a k)) keep (fun k => U k (a k))
      _ = ∑' a, mass 0 a := by rw [tsum_terminalInputProduct, Fin.prod_univ_one]
      _ ≤ M := hMass 0
  obtain ⟨μ, hμ, hFourier⟩ := p8Graph_anchoredMeasure_of_transferTuples P i g j 0 hz hL
    f src β dirs hd hf keep U X hX hRead (ne_top_of_lt (hBudget.trans_lt hM))
  have hWidth : ENNReal.ofReal ((c/2)^2) ≤ (4 : ℝ≥0∞)⁻¹ := by
    rw [← show ENNReal.ofReal (4 : ℝ)⁻¹ = (4 : ℝ≥0∞)⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ (packet7InitialRadius_half_pos D).le
        (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2 2).trans_eq (by norm_num))
  exact ⟨μ, hμ.trans (mul_le_mul' hWidth hBudget), hFourier⟩

/-- The joined contribution has a single geometric bound for the
anchored measures at all ordinary orders, including order zero. -/
theorem p8JointGraph_anchoredMeasure_variation_le_geometric
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp [R]; positivity) (Fact.out : 0 < T)⟩
    let Q := nativeReceivingLowModeProjection c L j
    let w : Window := ⟨D,L,hL,0⟩
    ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 16 * Real.sqrt G ≤ ρ →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {I : Fin (r+1) → Type} (f : ∀ k, I k → ℕ) (src : Fin (r+1) → ℕ)
      (β : ∀ k a, Fin (f k a) → Bool × Bool) (dirs : ∀ k a, Fin (f k a) → List (Fin 2))
      (hd : ∀ k a l, (dirs k a l).length ≤ 2) (hf : ∀ k a, Even (f k a))
      (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k a, VectorMeasure ((Fin (f k a) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k a, IsFiniteMeasure (U k a).variation]
      (X : (ℤ × ℤ) → Fin (r+1) → Alg (irDim c L))
      (hX : ∀ n k, parityMap _ (X n k) = X n k)
      (e M : ℝ≥0∞), e < ⊤ → M < ⊤ →
    ENNReal.ofReal ((4 : ℝ)⁻¹ * (B/G)) * e ≤ (2 : ℝ≥0∞)⁻¹ →
    (∀ k, (∑' a, nativeJetMass T κ ρ R R (dirs k a) (U k a)) ≤ Fin.lastCases M (fun _ : Fin r => e) k) →
    (∀ (n : ℤ × ℤ) k u, HasSum (fun a => (basis _).coord u
      (Q (finiteWindowTransferWord w (β k a) (dirs k a)
        (fun l => if keep.symm ⟨k,l⟩ = 0 then -n else n) (U k a))))
        ((basis _).coord u (Q (X n k)))) →
    ∃ μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ,
      μ.variation Set.univ ≤
        (4 : ℝ≥0∞)⁻¹ * M * ((2 : ℝ≥0∞)⁻¹)^r ∧
      ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode T n
        let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
        p8IndexedFourierChildReadout μ v =
          ((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r (X n) scalarPart := by
  obtain ⟨κz, hκz, hZero⟩ := p8JointGraph_zero_anchoredMeasure_variation_le P
  obtain ⟨B, κs, hB, hκs, hSucc⟩ := p8JointGraph_succ_anchoredMeasure_variation_le_geometric P
  refine ⟨B, min κz κs, hB, lt_min hκz hκs, ?_⟩
  intro i g j r L hL D c T R G Q w κ ρ hκ hκCap hρ hz I f src β dirs hd hf keep U _
    X hX e M he hM hSmall hMass hRead
  cases r with
  | zero =>
    obtain ⟨μ, hμ, hFourier⟩ := hZero i g j L hL κ ρ hκ (hκCap.trans (min_le_left ..)) hρ hz
      f src β dirs hd hf keep U X hX M hM (fun k => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        exact hMass 0) hRead
    exact ⟨μ, by simpa using hμ, hFourier⟩
  | succ r =>
    obtain ⟨μ, hμ, hFourier⟩ := hSucc i g j r L hL κ ρ hκ (hκCap.trans (min_le_right ..)) hρ hz
      f src β dirs hd hf keep U X hX e M he hM hSmall hMass hRead
    refine ⟨μ, hμ.trans ?_, hFourier⟩
    exact mul_le_mul' (mul_le_mul' (ENNReal.inv_le_inv.mpr (by norm_num)) le_rfl) le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
