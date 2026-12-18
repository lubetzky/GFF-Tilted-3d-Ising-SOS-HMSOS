-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferTerminalSecondSource
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import all TiltedIsing.Impl.RG.DensityTransferTerminalMasked
import TiltedIsing.Impl.RG.DensityWardSingletonOrderSum
import all TiltedIsing.Impl.RG.DensityTransferJointTerminalOrders

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The signed history sum on the second-source anchored carrier
for a placement whose exterior degree is zero. -/
@[expose] noncomputable def terminalAnchoredHistorySum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D/2*L)]
    {r q t : ℕ} {f src : Fin (r+1) → ℕ} (ht : t = 0)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k))
    (χ ψ : Fin q → Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :
    VectorMeasure (Pos 0 2) ℂ := by
  subst t
  exact ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
    nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
      A pick H 0 χ ψ dirs keep (.inr 1) U 1

/-- The terminal tuple row puts both ordered source slots on the
second-source anchored carrier and sums the signed Wick histories
of the empty exterior placement. -/
@[expose] noncomputable def p8TerminalAnchoredTuple
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D/2*L)]
    {r : ℕ} {f src : Fin (r+1) → ℕ}
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :
    VectorMeasure (Pos 0 2) ℂ := by
  classical
  let slots : ∀ k, Fin (f k) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β slots
  have ht : firstTreeRoleCount role .external = 0 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (nativeCenteredExternalLabels β slots (fun a => Fin.elim0 a))
  exact if hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    let pick := centeredProjectedWickSlot β slots hb
    terminalAnchoredHistorySum D g j L ht A pick
      (fun l => (β (pick (.inl l)).1 (pick (.inl l)).2).1)
      (fun l => (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1) dirs keep U
  else 0

/-- The actual terminal density of a receiving tuple reads its complete
anchored row at the two opposite transfers. -/
theorem p8TerminalTransferTuple_areaIntegral_eq_anchoredFourier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r : ℕ} {f src : Fin (r+1) → ℕ}
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (hd : ∀ k l, (dirs k l).length ≤ 2) (hf : ∀ k, Even (f k))
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation] (n : ℤ × ℤ) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let p := packet7C3WardPeriodicMode T n
    let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    let phase y := ∏ l : Fin 2, (finiteWindowTransferCharacter T
      (y (keep l).1 (.inr (keep l).2)) (if l = 0 then -n else n))⁻¹
    ((L : ℂ)^2)⁻¹ * (∫ᵛ y, phase y *
      p8TerminalHistoryDensity D g j L β dirs (fun k l => y k (.inl l))
        ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) =
      ((c/2 : ℝ) : ℂ)^2 * p8IndexedFourierChildReadout
        (p8TerminalAnchoredTuple D g j L β dirs keep U) v := by
  classical
  intro D c T p v τ phase
  let slots : ∀ k, Fin (f k) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β slots
  unfold p8TerminalHistoryDensity p8TerminalAnchoredTuple
  dsimp only
  by_cases hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · dsimp only [role, slots] at hbal
    simp only [dite_eq_left hbal]
    have hRead {q t : ℕ} (ht : t = 0)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
        (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k))
        (hb : A.blackVertex = fun k => (pick (.inl k)).1)
        (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
        (χ ψ : Fin q → Bool) :
        let pos y k := y (pick k).1 (.inl (pick k).2)
        let M y := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
          (pos y ∘ Sum.inl) (pos y ∘ Sum.inr ∘ Sum.inl)
          (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
          (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
        ((L : ℂ)^2)⁻¹ * (∫ᵛ y, phase y *
          ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
            nativePositionHistoryDensity A (M y) H.1.val H.2.val
            ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) =
          ((c/2 : ℝ) : ℂ)^2 * p8IndexedFourierChildReadout
            (terminalAnchoredHistorySum D g j L ht A pick χ ψ dirs keep U) v := by
      subst t
      exact p8TerminalPlacedTuple_areaIntegral_eq_anchoredFourier P i g j hz hL
        A pick hb hw 0 χ ψ dirs hd hf keep U n
    have ht : firstTreeRoleCount role .external = 0 := by
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (nativeCenteredExternalLabels β slots (fun a => Fin.elim0 a))
    let pick := centeredProjectedWickSlot β slots hbal
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hbal)
    exact hRead ht A pick rfl rfl _ _
  · dsimp only [role, slots] at hbal
    simp only [dite_eq_right hbal, mul_zero, VectorMeasure.integral_zero,
      p8IndexedFourierChildReadout, VectorMeasure.integral_zero_vectorMeasure]

/-- The complete second-source anchored tuple has the same degree and
factorial price in variation as its signed Fourier read. -/
theorem p8TerminalAnchoredTuple_variation_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let d := packet7InitialRadius D / 2
    let T := d*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {f src : Fin (r+2) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool)
      (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k, IsFiniteMeasure (U k).variation],
    ENNReal.ofReal ((r.factorial : ℝ)⁻¹) *
      (p8TerminalAnchoredTuple D g j L β dirs keep U).variation Set.univ ≤
    ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1)) *
      ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hHist⟩ := selectedPositionTorusHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D d T R G _ _ κ ρ hκ hκCap hρ hz f src β dirs hDirs hf keep U _
  have hRead {q t : ℕ} (ht : t = 0)
      (A : GaussianOccurrenceFamily (Fin (r+2)) (q+q+t))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k))
      (hb : A.blackVertex = fun k => (pick (.inl k)).1)
      (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
      (χ ψ : Fin q → Bool) :
      ENNReal.ofReal ((r.factorial : ℝ)⁻¹) *
        (terminalAnchoredHistorySum D g j L ht A pick χ ψ dirs keep U).variation Set.univ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1)) *
        ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k) := by
    subst t
    let I := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let ν (H : I) := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
      A pick H 0 χ ψ dirs keep (.inr 1) U 1
    change ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * (∑ H : I, ν H).variation Set.univ ≤ _
    let J := ∑ k, ordinaryJetOrder (dirs k)
    let M := ∏ k, ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(U k).variation
    let price := (B/R)^(r+1) * (G*R)^(q-(r+1)) * (2*R)^J
    have hHistMass (H : I) : IsFiniteMeasure (ν H).variation ∧
        (ν H).variation Set.univ ≤ ENNReal.ofReal price * M := by
      let e (l : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator l) 1
      let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
      obtain ⟨coeff, hCoeff, hWeight, _⟩ := hHist i g j hz hL κ hκ hκCap A e u pick
        χ ψ keep (.inr 1) dirs hDirs hb hw H hf (by simp) 0
      have hν : coeff U = ν H := by
        rw [hCoeff U, nativeCenteredRetainedWord_coord_eq_one]
      have hWeight' := hWeight U
      rw [hν] at hWeight'
      refine ⟨hWeight'.1, ?_⟩
      have hJ : (∑ l, (dirs (pick (.inl l)).1 (pick (.inl l)).2).length) +
          (∑ l, (dirs (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).length) = J := by
        let F (x : Σ k, Fin (f k)) := (dirs x.1 x.2).length
        rw [show J = ∑ x, F x from (Fintype.sum_sigma F).symm, ← pick.sum_comp F,
          Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero]
      have hWeightLe := hWeight'.2.1
      rw [nativeCenteredRetainedWord_coord_eq_one, enorm_one, one_mul, hJ] at hWeightLe
      calc
        _ = ∫⁻ x, 1 ∂(ν H).variation := lintegral_one.symm
        _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν H).variation :=
          lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le _ _ hκ _
        _ ≤ _ := hWeightLe.trans_eq (by
          unfold price
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity : 0 ≤ B/R)]
          dsimp only [M, R, T, G, d, D]
          ac_rfl)
    let emit (H : I) : ℂ := ((ν H).variation Set.univ).toReal
    have hEmit (H : I) : ‖emit H‖ₑ = (ν H).variation Set.univ := by
      haveI : IsFiniteMeasure (ν H).variation := (hHistMass H).1
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hSum := p8TerminalHistorySum_enorm_le_of_weightedJetTuple pick keep
      A.blackVertex A.whiteVertex dirs hDirs U T κ hB.le (by dsimp [G]; positivity)
      (by dsimp [R]; positivity) hρ emit (fun H => (hEmit H).trans_le (hHistMass H).2)
    have hVar : (∑ H : I, ν H).variation Set.univ ≤ ∑ H : I, (ν H).variation Set.univ := by
      simpa only [Measure.finsetSum_apply] using
        (VectorMeasure.variation_finsetSum_le Finset.univ ν) Set.univ
    refine (mul_le_mul' le_rfl hVar).trans ?_
    rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast,
      show (∑ H : I, emit H) = ((∑ H : I, ((ν H).variation Set.univ).toReal : ℝ) : ℂ) by
        simp [emit],
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)] at hSum
    have hMass (H : I) :
        ENNReal.ofReal ((ν H).variation Set.univ).toReal = (ν H).variation Set.univ := by
      haveI : IsFiniteMeasure (ν H).variation := (hHistMass H).1
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    simpa only [hMass] using hSum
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
    exact hRead ht A pick rfl rfl _ _
  · dsimp only [role, slots] at hbal
    simp [hbal]

/-- Summing the anchored terminal variations over the incoming word
labels preserves the product price of the receiving slots. -/
theorem p8TerminalAnchoredTuples_tsum_variation_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let d := packet7InitialRadius D / 2
    let T := d*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {I : Fin (r+2) → Type} (f : ∀ k, I k → ℕ) {src : Fin (r+2) → ℕ}
      (β : ∀ k a, Fin (f k a) → Bool × Bool) (dirs : ∀ k a, Fin (f k a) → List (Fin 2)),
    (∀ k a l, (dirs k a l).length ≤ 2) → (∀ k a, Even (f k a)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k a, VectorMeasure ((Fin (f k a) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k a, IsFiniteMeasure (U k a).variation] (E : Fin (r+2) → ℝ≥0∞),
    (∀ k, (∑' a, nativeJetMass T κ ρ R R (dirs k a) (U k a)) ≤ E k) →
    (∑' a : ∀ k, I k,
      ENNReal.ofReal ((r.factorial : ℝ)⁻¹) *
      (p8TerminalAnchoredTuple D g j L (fun k => β k (a k)) (fun k => dirs k (a k))
        keep (fun k => U k (a k))).variation Set.univ) ≤
    ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1)) * ∏ k, E k := by
  obtain ⟨B, κ₀, hB, hκ₀, hPrice⟩ := p8TerminalAnchoredTuple_variation_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D d T R G _ _ κ ρ hκ hCap hρ hz I f src β dirs hDirs hf keep U _ E hE
  let mass (k : Fin (r+2)) (a : I k) := nativeJetMass T κ ρ R R (dirs k a) (U k a)
  let cost := ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1))
  let row (a : ∀ k, I k) := p8TerminalAnchoredTuple D g j L (fun k => β k (a k))
    (fun k => dirs k (a k)) keep (fun k => U k (a k))
  have hTuple (a : ∀ k, I k) :
      ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * (row a).variation Set.univ ≤
        cost * ∏ k, mass k (a k) :=
    hPrice i g j r L hL κ ρ hκ hCap hρ hz (fun k => β k (a k)) (fun k => dirs k (a k))
      (fun k => hDirs k (a k)) (fun k => hf k (a k)) keep (fun k => U k (a k))
  change (∑' a : ∀ k, I k, ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * (row a).variation Set.univ) ≤ _
  calc
    _ ≤ ∑' a : ∀ k, I k, cost * ∏ k, mass k (a k) := ENNReal.tsum_le_tsum hTuple
    _ = cost * ∏ k, ∑' a, mass k a := by rw [ENNReal.tsum_mul_left, tsum_terminalInputProduct]
    _ ≤ _ := mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => hE k)

/-- The signed scalar of one ordinary order is the sum of the
Fourier reads of its anchored terminal tuples. Both the ordinary
factorial and the conversion from adapted area are explicit. -/
theorem p8Graph_hasSum_of_anchoredTransferTuples
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    {vertices : ℕ} {I : Fin (vertices+1) → Type}
    (f : ∀ k, I k → ℕ) (src : Fin (vertices+1) → ℕ)
    (β : ∀ k a, Fin (f k a) → Bool × Bool)
    (dirs : ∀ k a, Fin (f k a) → List (Fin 2))
    (hd : ∀ k a l, (dirs k a l).length ≤ 2)
    (hf : ∀ k a, Even (f k a))
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k (a : I k), VectorMeasure ((Fin (f k a) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k a, IsFiniteMeasure (U k a).variation] (n : ℤ × ℤ)
    (X : Fin (vertices+1) → Alg (irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))
    (hX : ∀ k, parityMap _ (X k) = X k) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let q (l : Fin 2) := if l = 0 then -n else n
    let tr (k : Fin (vertices+1)) (l : Fin (src k)) := q (keep.symm ⟨k,l⟩)
    let w : Window := ⟨D,L,hL,0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let p := packet7C3WardPeriodicMode T n
    let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    (∀ k u, HasSum (fun a => (basis _).coord u
      (Q (finiteWindowTransferWord w (β k a) (dirs k a) (tr k) (U k a))))
      ((basis _).coord u (Q (X k)))) →
    HasSum (fun a : ∀ k, I k => ((r.factorial : ℂ)⁻¹ * ((c/2 : ℝ) : ℂ)^2) *
      p8IndexedFourierChildReadout
        (p8TerminalAnchoredTuple D g j L (fun k => β k (a k)) (fun k => dirs k (a k))
          keep (fun k => U k (a k))) v)
      (((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r X scalarPart) := by
  intro D c T q tr w Q p v hRows
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < ((2 : ℝ)^j)⁻¹ * T) := ⟨mul_pos (by positivity) Fact.out⟩
  have hGraph := p8Graph_hasSum_of_transferHistories w g j r f (fun k _ => src k)
    β dirs (fun k _ => tr k) U X hX hf hRows
  apply hGraph.congr_fun
  intro a
  have hPhase (y : ∀ k, (Fin (f k (a k)) ⊕ Fin (src k)) → ℝ × ℝ) :
      (∏ k, ∏ l, (finiteWindowTransferCharacter T (y k (.inr l)) (tr k l))⁻¹) =
        ∏ l : Fin 2, (finiteWindowTransferCharacter T
          (y (keep l).1 (.inr (keep l).2)) (q l))⁻¹ := by
    let F (z : Σ k, Fin (src k)) :=
      (finiteWindowTransferCharacter T (y z.1 (.inr z.2)) (tr z.1 z.2))⁻¹
    rw [← Fintype.prod_sigma F, ← keep.prod_comp F]
    simp [F, tr]
  let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k (a k)))
  let density (y : ∀ k, (Fin (f k (a k)) ⊕ Fin (src k)) → ℝ × ℝ) :=
    p8TerminalHistoryDensity D g j L (fun k => β k (a k)) (fun k => dirs k (a k))
      (fun k l => y k (.inl l))
  symm
  change ((L : ℂ)^2)⁻¹ * ((r.factorial : ℂ)⁻¹ * ∫ᵛ y,
    (∏ k, ∏ l, (finiteWindowTransferCharacter T (y k (.inr l)) (tr k l))⁻¹) * density y
      ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) = _
  simp_rw [hPhase]
  rw [mul_left_comm ((L : ℂ)^2)⁻¹ (r.factorial : ℂ)⁻¹, p8TerminalTransferTuple_areaIntegral_eq_anchoredFourier P i g j hz hL
    (fun k => β k (a k)) (fun k => dirs k (a k)) (fun k => hd k (a k)) (fun k => hf k (a k))
    keep (fun k => U k (a k)) n, ← mul_assoc]

/-- Sum the signed terminal tuples into one ordered measure for every
opposite-transfer sample of this ordinary graph order. -/
theorem p8Graph_anchoredMeasure_of_transferTuples
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    {vertices : ℕ} {I : Fin (vertices+1) → Type}
    (f : ∀ k, I k → ℕ) (src : Fin (vertices+1) → ℕ)
    (β : ∀ k a, Fin (f k a) → Bool × Bool)
    (dirs : ∀ k a, Fin (f k a) → List (Fin 2))
    (hd : ∀ k a l, (dirs k a l).length ≤ 2) (hf : ∀ k a, Even (f k a))
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k (a : I k), VectorMeasure ((Fin (f k a) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k a, IsFiniteMeasure (U k a).variation]
    (X : (ℤ × ℤ) → Fin (vertices+1) → Alg (irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))
    (hX : ∀ n k, parityMap _ (X n k) = X n k) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D,L,hL,0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let row (a : ∀ k, I k) := p8TerminalAnchoredTuple D g j L
      (fun k => β k (a k)) (fun k => dirs k (a k)) keep (fun k => U k (a k))
    let mass := ∑' a, ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * (row a).variation Set.univ
    (∀ (n : ℤ × ℤ) k u, HasSum (fun a => (basis _).coord u
      (Q (finiteWindowTransferWord w (β k a) (dirs k a)
        (fun l => if keep.symm ⟨k,l⟩ = 0 then -n else n) (U k a))))
        ((basis _).coord u (Q (X n k)))) →
    mass ≠ ⊤ →
    ∃ μ : VectorMeasure (Pos 0 2) ℂ,
      μ.variation Set.univ ≤ ENNReal.ofReal ((c/2)^2) * mass ∧
      ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode T n
        let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
        p8IndexedFourierChildReadout μ v =
          ((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r (X n) scalarPart := by
  intro D c T w Q row mass hRows hMass
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let factor : ℝ := (r.factorial : ℝ)⁻¹ * (c/2)^2
  let scaled (a : ∀ k, I k) := factor • row a
  have hBound : (∑' a, (scaled a).variation Set.univ) ≤ ENNReal.ofReal ((c/2)^2) * mass := by
    calc
      _ ≤ ∑' a, ENNReal.ofReal factor * (row a).variation Set.univ := by
        apply ENNReal.tsum_le_tsum
        intro a
        dsimp only [scaled]
        rw [VectorMeasure.variation_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
        change ‖factor‖ₑ * (row a).variation Set.univ ≤ _
        rw [← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ factor by dsimp [factor]; positivity)]
      _ = _ := by
        dsimp only [factor, mass]
        rw [ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal ((r.factorial : ℝ)⁻¹))]
        simp only [ENNReal.tsum_mul_left, mul_assoc]
  obtain ⟨μ, hμ, hSum⟩ := exists_wardAnchoredFourierSum_of_variation scaled
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMass) hBound)
  refine ⟨μ, hμ.trans hBound, fun n => ?_⟩
  dsimp only
  refine (hSum _).unique ((p8Graph_hasSum_of_anchoredTransferTuples P i g j r hz hL
    f src β dirs hd hf keep U n (X n) (hX n) (hRows n)).congr_fun fun a => ?_)
  simp only [scaled, p8IndexedFourierChildReadout, VectorMeasure.integral_smul_vectorMeasure,
    Complex.real_smul, factor, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, row, T, c, D]

/-- The signed anchored graph measure is bounded in variation by the
product of the weighted masses of its incoming slots. -/
theorem p8Graph_anchoredMeasure_variation_le_of_slotMass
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
    ∀ {I : Fin (r+2) → Type} (f : ∀ k, I k → ℕ) (src : Fin (r+2) → ℕ)
      (β : ∀ k a, Fin (f k a) → Bool × Bool) (dirs : ∀ k a, Fin (f k a) → List (Fin 2))
      (hd : ∀ k a l, (dirs k a l).length ≤ 2) (hf : ∀ k a, Even (f k a))
      (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k a, VectorMeasure ((Fin (f k a) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k a, IsFiniteMeasure (U k a).variation]
      (X : (ℤ × ℤ) → Fin (r+2) → Alg (irDim c L))
      (hX : ∀ n k, parityMap _ (X n k) = X n k)
      (E : Fin (r+2) → ℝ≥0∞) (hE : ∀ k, E k < ⊤),
    (∀ k, (∑' a, nativeJetMass T κ ρ R R (dirs k a) (U k a)) ≤ E k) →
    (∀ (n : ℤ × ℤ) k u, HasSum (fun a => (basis _).coord u
      (Q (finiteWindowTransferWord w (β k a) (dirs k a)
        (fun l => if keep.symm ⟨k,l⟩ = 0 then -n else n) (U k a))))
        ((basis _).coord u (Q (X n k)))) →
    ∃ μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ,
      μ.variation Set.univ ≤
        ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * ∏ k, E k ∧
      ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode T n
        let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
        p8IndexedFourierChildReadout μ v =
          ((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r (X n) scalarPart := by
  obtain ⟨B, κ₀, hB, hκ₀, hPrice⟩ := p8TerminalAnchoredTuples_tsum_variation_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D c T R G Q w κ ρ hκ hκCap hρ hz I f src β dirs hd hf keep U _
    X hX E hE hMass hRead
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp [R]; positivity) (Fact.out : 0 < T)⟩
  have hBudget := hPrice i g j r L hL κ ρ hκ hκCap hρ hz f β dirs hd hf keep U E hMass
  have hBudgetFinite : ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1)) * (∏ k, E k) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.prod_lt_top fun k _ => hE k)
  obtain ⟨μ, hμ, hFourier⟩ := p8Graph_anchoredMeasure_of_transferTuples P i g j r hz hL
    f src β dirs hd hf keep U X hX hRead (ne_top_of_lt (hBudget.trans_lt hBudgetFinite))
  have hWidth : (c/2)^2 ≤ (4 : ℝ)⁻¹ := by
    have hCap := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2
    exact (pow_le_pow_left₀ (packet7InitialRadius_half_pos D).le hCap 2).trans_eq (by norm_num)
  refine ⟨μ, hμ.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hWidth) hBudget).trans_eq ?_), hFourier⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc ((4 : ℝ)⁻¹), ← pow_succ']

/-- The signed separate-slot order measure has a geometric variation
bound under the same small-activity condition as the terminal scalar. -/
theorem p8Graph_separateAnchoredMeasure_variation_le_geometric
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
    ∀ {I : Fin (r+2) → Type} (f : ∀ k, I k → ℕ) (src : Fin (r+2) → ℕ)
      (β : ∀ k a, Fin (f k a) → Bool × Bool) (dirs : ∀ k a, Fin (f k a) → List (Fin 2))
      (hd : ∀ k a l, (dirs k a l).length ≤ 2) (hf : ∀ k a, Even (f k a))
      (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k a, VectorMeasure ((Fin (f k a) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k a, IsFiniteMeasure (U k a).variation]
      (X : (ℤ × ℤ) → Fin (r+2) → Alg (irDim c L))
      (hX : ∀ n k, parityMap _ (X n k) = X n k)
      (e BX BY : ℝ≥0∞), e < ⊤ → BX < ⊤ → BY < ⊤ →
    ENNReal.ofReal (B/G) * e ≤ (2 : ℝ≥0∞)⁻¹ →
    (∀ k, (∑' a, nativeJetMass T κ ρ R R (dirs k a) (U k a)) ≤
      Fin.addCases (fun _ : Fin r => e) (fun l : Fin 2 => if l = 0 then BX else BY) k) →
    (∀ (n : ℤ × ℤ) k u, HasSum (fun a => (basis _).coord u
      (Q (finiteWindowTransferWord w (β k a) (dirs k a)
        (fun l => if keep.symm ⟨k,l⟩ = 0 then -n else n) (U k a))))
        ((basis _).coord u (Q (X n k)))) →
    ∃ μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ,
      μ.variation Set.univ ≤
        ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY * ((2 : ℝ≥0∞)⁻¹)^r ∧
      ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode T n
        let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
        p8IndexedFourierChildReadout μ v =
          ((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r (X n) scalarPart := by
  obtain ⟨B, κ₀, hB, hκ₀, hPrice⟩ := p8Graph_anchoredMeasure_variation_le_of_slotMass P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D c T R G Q w κ ρ hκ hκCap hρ hz I f src β dirs hd hf keep U _
    X hX e BX BY he hBX hBY hSmall hMass hRead
  let E : Fin (r+2) → ℝ≥0∞ := Fin.addCases (fun _ : Fin r => e) (fun l : Fin 2 => if l = 0 then BX else BY)
  have hE (k : Fin (r+2)) : E k < ⊤ := by
    refine Fin.addCases (fun _ => ?_) (fun l => ?_) k
    · simpa [E] using he
    · simp only [E, Fin.addCases_right]
      split_ifs <;> assumption
  have hProd : ∏ k, E k = e^r * BX * BY := by
    rw [Fin.prod_univ_add]
    simp [E, Fin.prod_univ_two, mul_assoc]
  obtain ⟨μ, hμ, hFourier⟩ := hPrice i g j r L hL κ ρ hκ hκCap hρ hz
    f src β dirs hd hf keep U X hX E hE hMass hRead
  rw [hProd] at hμ
  exact ⟨μ, hμ.trans (p8TerminalOrderBudget_le_geometric hB.le (by dsimp [G]; positivity)
    hSmall BX BY r), hFourier⟩

/-- At positive ordinary order the joined vertex carries both source
slots. The anchored measure includes the factorial for that order. -/
theorem p8JointGraph_succ_anchoredMeasure_variation_le_geometric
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
    ∀ {I : Fin (r+2) → Type} (f : ∀ k, I k → ℕ) (src : Fin (r+2) → ℕ)
      (β : ∀ k a, Fin (f k a) → Bool × Bool) (dirs : ∀ k a, Fin (f k a) → List (Fin 2))
      (hd : ∀ k a l, (dirs k a l).length ≤ 2) (hf : ∀ k a, Even (f k a))
      (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k a, VectorMeasure ((Fin (f k a) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k a, IsFiniteMeasure (U k a).variation]
      (X : (ℤ × ℤ) → Fin (r+2) → Alg (irDim c L))
      (hX : ∀ n k, parityMap _ (X n k) = X n k)
      (e M : ℝ≥0∞), e < ⊤ → M < ⊤ →
    ENNReal.ofReal ((4 : ℝ)⁻¹ * (B/G)) * e ≤ (2 : ℝ≥0∞)⁻¹ →
    (∀ k, (∑' a, nativeJetMass T κ ρ R R (dirs k a) (U k a)) ≤ Fin.lastCases M (fun _ : Fin (r+1) => e) k) →
    (∀ (n : ℤ × ℤ) k u, HasSum (fun a => (basis _).coord u
      (Q (finiteWindowTransferWord w (β k a) (dirs k a)
        (fun l => if keep.symm ⟨k,l⟩ = 0 then -n else n) (U k a))))
        ((basis _).coord u (Q (X n k)))) →
    ∃ μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ,
      μ.variation Set.univ ≤
        (16 : ℝ≥0∞)⁻¹ * M * ((2 : ℝ≥0∞)⁻¹)^(r+1) ∧
      ∀ n : ℤ × ℤ,
        let p := packet7C3WardPeriodicMode T n
        let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
        p8IndexedFourierChildReadout μ v =
          ((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) (r+1) (X n) scalarPart := by
  obtain ⟨B, κ₀, hB, hκ₀, hPrice⟩ := p8Graph_anchoredMeasure_variation_le_of_slotMass P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D c T R G Q w κ ρ hκ hκCap hρ hz I f src β dirs hd hf keep U _
    X hX e M he hM hSmall hMass hRead
  let E : Fin (r+2) → ℝ≥0∞ := Fin.lastCases M (fun _ : Fin (r+1) => e)
  have hE (k : Fin (r+2)) : E k < ⊤ := by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa [E] using hM
    · simpa [E] using he
  have hProd : ∏ k, E k = e^(r+1) * M := by
    rw [Fin.prod_univ_castSucc]
    simp [E]
  obtain ⟨μ, hμ, hFourier⟩ := hPrice i g j r L hL κ ρ hκ hκCap hρ hz
    f src β dirs hd hf keep U X hX E hE hMass hRead
  let α : ℝ := ((r+1 : ℕ) : ℝ)⁻¹
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos r)
  have hReshape :
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * (e^(r+1) * M) =
        (16 : ℝ≥0∞)⁻¹ * M * (ENNReal.ofReal ((4 : ℝ)⁻¹ * (B/G)) * e)^(r+1) := by
    have hG : 0 < G := by dsimp [G]; positivity
    rw [show r+3 = 2+(r+1) by omega, pow_add]
    simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, mul_pow]
    rw [show ENNReal.ofReal (4 : ℝ)⁻¹ ^ 2 = (16 : ℝ≥0∞)⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.inv_pow]
      norm_num]
    ac_rfl
  rw [hProd, hReshape] at hμ
  refine ⟨α • μ, ?_, fun n => ?_⟩
  · rw [VectorMeasure.variation_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
    change ‖α‖ₑ * μ.variation Set.univ ≤ _
    rw [← ofReal_norm, Real.norm_of_nonneg hα]
    calc
      _ ≤ 1 * μ.variation Set.univ := mul_le_mul' (ENNReal.ofReal_le_one.mpr hα₁) le_rfl
      _ ≤ _ := by rw [one_mul]; exact hμ.trans (mul_le_mul' le_rfl (pow_le_pow_left' hSmall _))
  · dsimp only
    simp only [p8IndexedFourierChildReadout, VectorMeasure.integral_smul_vectorMeasure,
      Complex.real_smul] at hFourier ⊢
    rw [hFourier n, p8Graph_succ_ordinaryOrder, mul_left_comm]
    simp only [α, Complex.ofReal_inv, Complex.ofReal_natCast] <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
