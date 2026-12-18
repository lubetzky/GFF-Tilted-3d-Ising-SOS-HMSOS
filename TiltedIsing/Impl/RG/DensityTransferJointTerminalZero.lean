-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferTerminalMasked
import all TiltedIsing.Impl.RG.DensityTransferTerminalMasked
import TiltedIsing.Impl.RG.WardAbsoluteUnaryHistory
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import TiltedIsing.Impl.RG.DensityTransferNativeCumulant
import TiltedIsing.Impl.RG.DensityTransferTerminalHistoryMass
public import TiltedIsing.Impl.RG.DensityTransferSampling
import TiltedIsing.Impl.RG.WardMixedMaskedRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
public import TiltedIsing.Impl.Reference.LabelledNorm
import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge

/-! # The terminal joint graph at ordinary order zero -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The single joint Wick history has a weighted variation bound before
its signed Fourier test. -/
theorem placedJointHistory_zeroOrder_weightedVariation_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      {L : ℝ}, 0 < L →
    let D := packet7C3SelectedChart P i
    let d := packet7InitialRadius D/2
    let T := d*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {q : ℕ} {f src : Fin 1 → ℕ}
      (A : GaussianOccurrenceFamily (Fin 1) (q+q+0))
      (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k)),
    A.blackVertex = (fun k => (pick (.inl k)).1) →
    A.whiteVertex = (fun k => (pick (.inr (.inl k))).1) →
    ∀ (root : Fin 1) (χ ψ : Fin q → Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k)) (anchor : Fin 2)
      (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k, IsFiniteMeasure (U k).variation]
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex),
    let ν := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
      A pick H root χ ψ dirs keep (.inr anchor) U 1
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂ν.variation) ≤
      nativeJetMass T κ ρ R R (dirs 0) (U 0) := by
  classical
  obtain ⟨_, κ₀, _, hκ₀, hHist⟩ := selectedPositionTorusHistory_weightedCoefficient P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j L hL D d T R G _ _ κ ρ hκ hκCap hρ hz q f src A pick
    hb hw root χ ψ dirs hDirs hf keep anchor U _ H ν
  let e (l : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator l) 1
  let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
  obtain ⟨coeff, hCoeff, hWeight, _⟩ := hHist i g j hz hL κ hκ hκCap A e u pick
    χ ψ keep (.inr anchor) dirs hDirs hb hw H hf (by simp) root
  have hν : coeff U = ν := by
    rw [hCoeff U, nativeCenteredRetainedWord_coord_eq_one]
  have hWeightLe := (hWeight U).2.1
  rw [hν, nativeCenteredRetainedWord_coord_eq_one, enorm_one, one_mul] at hWeightLe
  have hf₀ : f 0 = 2*q := by
    simpa only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_one,
      two_mul, add_zero] using (Fintype.card_congr pick).symm
  have hs₀ : src 0 = 2 := by
    simpa only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_one] using
      (Fintype.card_congr keep).symm
  have hJ : (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
      (∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length) =
      ordinaryJetOrder (dirs 0) := by
    let N (x : Σ k, Fin (f k)) := (dirs x.1 x.2).length
    rw [show ordinaryJetOrder (dirs 0) = ∑ x, N x by
      rw [Fintype.sum_sigma]
      simp [N, ordinaryJetOrder]]
    rw [← pick.sum_comp N, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero]
  have hJcap : ordinaryJetOrder (dirs 0) ≤ 4*q := by
    calc
      _ ≤ ∑ _ : Fin (f 0), (2 : ℕ) := Finset.sum_le_sum fun l _ => hDirs 0 l
      _ = _ := by simp [hf₀]; omega
  have hR : 0 < R := by dsimp [R]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hDeg : G^q * (2 : ℝ)^ordinaryJetOrder (dirs 0) ≤ ρ^(2*q) := calc
    _ ≤ G^q * (2 : ℝ)^(4*q) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hJcap) (pow_nonneg hG.le _)
    _ = (4 * Real.sqrt G)^(2*q) := by
      rw [show 4*q = 2*(2*q) by omega, pow_mul (2 : ℝ) 2, mul_pow,
        pow_mul (Real.sqrt G) 2, Real.sq_sqrt hG.le]
      norm_num
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg G)).trans hρ) _
  have hScalar :
      (G*R)^q * (2*R)^ordinaryJetOrder (dirs 0) ≤
        ρ^f 0 * (Real.sqrt R)^f 0 * R^(ordinaryJetOrder (dirs 0) + src 0) / R^2 := by
    have hPowers := congrArg (fun m : ℕ => ρ^m * (Real.sqrt R)^m) hf₀
    change ρ^(f 0) * (Real.sqrt R)^(f 0) = ρ^(2*q) * (Real.sqrt R)^(2*q) at hPowers
    rw [hPowers, hs₀, pow_add R _ 2, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne'),
      pow_mul (Real.sqrt R), Real.sq_sqrt hR.le]
    calc
      _ = (G^q * (2 : ℝ)^ordinaryJetOrder (dirs 0)) *
        (R^q * R^ordinaryJetOrder (dirs 0)) := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hDeg
          (show 0 ≤ R^q * R^ordinaryJetOrder (dirs 0) by positivity)
  rw [hJ, Fin.prod_univ_one] at hWeightLe
  rw [nativeJetMass]
  simp only [pow_zero, tsub_zero, one_mul] at hWeightLe
  rw [← ENNReal.ofReal_mul (by positivity)] at hWeightLe
  exact hWeightLe.trans ((mul_comm _ _).le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hScalar) _))

private theorem placedJointTuple_zeroOrder_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      {L : ℝ}, 0 < L →
    let D := packet7C3SelectedChart P i
    let d := packet7InitialRadius D/2
    let T := d*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {q t : ℕ} {f src : Fin 1 → ℕ}, t = 0 →
    ∀ (A : GaussianOccurrenceFamily (Fin 1) (q+q+t))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k)),
    A.blackVertex = (fun k => (pick (.inl k)).1) →
    A.whiteVertex = (fun k => (pick (.inr (.inl k))).1) →
    ∀ (_root : Fin 1) (χ ψ : Fin q → Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k, IsFiniteMeasure (U k).variation] (n : ℤ × ℤ),
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    let phase (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :=
      ∏ l : Fin 2, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2))
        (if l = 0 then -n else n))⁻¹
    let pos y k := y (pick k).1 (.inl (pick k).2)
    let M y := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (pos y ∘ Sum.inl) (pos y ∘ Sum.inr ∘ Sum.inl)
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
    ‖((L : ℂ)^2)⁻¹ * (∫ᵛ y,
        phase y * ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
          nativePositionHistoryDensity A (M y) H.1.val H.2.val
        ∂[ContinuousLinearMap.mul ℝ ℂ; τ])‖ₑ ≤
      ‖(d : ℂ)^2‖ₑ * (nativeJetMass T κ ρ R R (dirs 0) (U 0)) := by
  classical
  obtain ⟨κ₀, hκ₀, hHist⟩ := placedJointHistory_zeroOrder_weightedVariation_le P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j L hL D d T R G _ _ κ ρ hκ hκCap hρ hz q t f src ht A pick
    hb hw root χ ψ dirs hDirs hf keep U _ n τ phase pos M
  subst t
  let I := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let p := packet7C3WardPeriodicMode T n
  let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := ∏ l, o4WardSamplingPhase (v l) (x l)
  let e (l : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator l) 1
  let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
  let ν (H : I) := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
    A pick H root χ ψ dirs keep (.inr 0) U 1
  let emit (H : I) := p8IndexedFourierChildReadout (ν H) v
  let Y := ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
  let part (H : I) (y : Y) := phase y * nativePositionHistoryDensity A (M y) H.1.val H.2.val
  have hF : Measurable F := Finset.measurable_prod _ (fun l _ =>
    (o4WardSamplingPhase_continuous (v l)).measurable.comp (measurable_pi_apply l))
  have hNorm (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : ‖F x‖ ≤ 1 := by
    simp [F, o4WardSamplingPhase_norm]
  have hInt (H : I) : τ.Integrable (part H) := by
    have hExact : part H = _ := funext fun y =>
      terminalHistoryTest_eq_transferDensity D g j L A pick H χ ψ dirs keep n y
    rw [hExact]
    obtain ⟨hm, K, hK⟩ := mixedRestoredWordTest_measurable_bounded
      D g j L hL A e u H.1.val H.1.property H.2.val pick χ ψ dirs keep (.inr 0) F hF 1 hNorm
    let hFinite (k : Fin 1) : IsFiniteMeasure (referenceUV_restoreCoefficient T (U k)).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U k))
    have hτ : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite _
    exact Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ hK)
  have hSplit : (fun y => phase y * ∑ H : I, nativePositionHistoryDensity A (M y) H.1.val H.2.val) =
      fun y => ∑ H : I, part H y := by
    funext y
    exact Finset.mul_sum ..
  rw [hSplit, VectorMeasure.integral_finsetSum _ (fun H _ => hInt H)]
  have hSum : ((L : ℂ)^2)⁻¹ * ∑ H : I, ∫ᵛ y, part H y ∂[ContinuousLinearMap.mul ℝ ℂ; τ] =
      (d : ℂ)^2 * ∑ H : I, emit H := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun H _ =>
      (p8TerminalHistory_areaIntegral_eq_fourier P i g j hz hL A pick hb hw H root χ ψ dirs hDirs hf
        keep U n κ hκ).2.1
  rw [hSum, enorm_mul]
  apply mul_le_mul_right
  have hCount : Fintype.card I = 1 :=
    WardMerger.nativePositionOneVertex_history_card q A.blackVertex A.whiteVertex
  have hEach (H : I) : ‖emit H‖ₑ ≤ nativeJetMass T κ ρ R R (dirs 0) (U 0) := by
    exact (p8IndexedFourierChildReadout_enorm_le_terminalWeight R T κ hκ (ν H) v).trans
      (hHist i g j hL κ ρ hκ hκCap hρ hz A pick hb hw root χ ψ dirs hDirs hf keep 0 U H)
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun H _ => hEach H).trans_eq ?_)
  simp [hCount]

private theorem terminalJointTransferTuple_zeroOrder_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      {L : ℝ}, 0 < L →
    let D := packet7C3SelectedChart P i
    let d := packet7InitialRadius D/2
    let T := d*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {f src : Fin 1 → ℕ}
      (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k, IsFiniteMeasure (U k).variation] (n : ℤ × ℤ) (q : ∀ k, Fin (src k) → ℤ × ℤ),
    (∀ l, q (keep l).1 (keep l).2 = if l = 0 then -n else n) →
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    ‖((L : ℂ)^2)⁻¹ * (∫ᵛ y,
        (∏ k, ∏ l, (finiteWindowTransferCharacter T (y k (.inr l)) (q k l))⁻¹) *
          p8TerminalHistoryDensity D g j L β dirs (fun k l => y k (.inl l))
        ∂[ContinuousLinearMap.mul ℝ ℂ; τ])‖ₑ ≤
      ‖(d : ℂ)^2‖ₑ * (nativeJetMass T κ ρ R R (dirs 0) (U 0)) := by
  classical
  obtain ⟨κ₀, hκ₀, hTuple⟩ := placedJointTuple_zeroOrder_enorm_le P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j L hL D d T R G _ _ κ ρ hκ hκCap hρ hz f src β dirs hDirs hf
    keep U _ n q hq τ
  let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β k
  unfold p8TerminalHistoryDensity
  dsimp only
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · dsimp only [role, k] at hb
    have h : ∀ y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ,
        (∏ k, ∏ l, (finiteWindowTransferCharacter T (y k (.inr l)) (q k l))⁻¹) =
          ∏ l : Fin 2, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2))
            (if l = 0 then -n else n))⁻¹ := by
      intro y
      let phase (x : Σ k, Fin (src k)) :=
        (finiteWindowTransferCharacter T (y x.1 (.inr x.2)) (q x.1 x.2))⁻¹
      rw [show (∏ k, ∏ l, (finiteWindowTransferCharacter T (y k (.inr l)) (q k l))⁻¹) =
        ∏ x, phase x from (Fintype.prod_sigma phase).symm, ← keep.prod_comp phase]
      exact Finset.prod_congr rfl fun l _ => by simp only [phase, hq l]
    have ht : firstTreeRoleCount role .external = 0 := by
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (nativeCenteredExternalLabels β k (fun a => Fin.elim0 a))
    let pick := centeredProjectedWickSlot β k hb
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    have hBlack : A.blackVertex = fun k => (pick (.inl k)).1 := rfl
    have hWhite : A.whiteVertex = fun k => (pick (.inr (.inl k))).1 := rfl
    simp only [dite_eq_left hb, h]
    exact hTuple i g j hL κ ρ hκ hκCap hρ hz ht A pick hBlack hWhite 0
      (fun l => (β (pick (.inl l)).1 (pick (.inl l)).2).1)
      (fun l => (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1) dirs hDirs hf keep U n
  · dsimp only [role, k] at hb
    simp only [dite_eq_right hb, mul_zero, VectorMeasure.integral_zero, enorm_zero, zero_le]

/-- At ordinary order zero, the joint vertex contributes one terminal
graph whose area-normalized read is bounded by the joint jet mass. -/
theorem p8JointGraph_zero_enorm_le_of_selectedTransferRows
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
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {I : Fin 1 → Type} (f src : ∀ k, I k → ℕ)
      (β : ∀ k u, Fin (f k u) → Bool × Bool) (dirs : ∀ k u, Fin (f k u) → List (Fin 2)),
    (∀ k u l, (dirs k u l).length ≤ 2) → (∀ k u, Even (f k u)) →
    ∀ (q : ∀ k u, Fin (src k u) → ℤ × ℤ) (n : ℤ × ℤ),
    (∀ p : ∀ k, I k, ∃ keep : Fin 2 ≃ Σ k, Fin (src k (p k)),
      ∀ l, q (keep l).1 (p (keep l).1) (keep l).2 = if l = 0 then -n else n) →
    ∀ (U : ∀ k u, VectorMeasure ((Fin (f k u) ⊕ Fin (src k u)) → ℝ × ℝ) ℂ)
      [∀ k u, IsFiniteMeasure (U k u).variation] (X : Fin 1 → Alg (irDim c L)),
    (∀ k, parityMap _ (X k) = X k) →
    let window : Window := ⟨D, L, hL, 0⟩
    let C := nativeReceivingCovariance D g L j
    let Q := nativeReceivingLowModeProjection c L j
    let rows k u := finiteWindowTransferWord window (β k u) (dirs k u) (q k u) (U k u)
    (∀ k v, HasSum (fun u => (basis _).coord v (Q (rows k u))) ((basis _).coord v (Q (X k)))) →
    ∀ E : Fin 1 → ℝ≥0∞,
    (∀ k, (∑' u, nativeJetMass T κ ρ R R (dirs k u) (U k u)) ≤ E k) →
    ‖((L : ℂ)^2)⁻¹ * p8Graph c L C 0 (n := 0) X scalarPart‖ₑ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹) * E 0 := by
  obtain ⟨κ₀, hκ₀, hTuple⟩ := terminalJointTransferTuple_zeroOrder_enorm_le P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j L hL D c T R G _ _ κ ρ hκ hκCap hρ hz I f src β dirs hDirs hf
    q n hKeep U _ X hX window C Q rows hRows E hE
  have hGraph := p8Graph_enorm_le_of_transferTuplePrice window g j 0 f src β dirs q U X hX hf κ ρ
    (‖((c/2 : ℝ) : ℂ)^2‖ₑ) E hRows
  refine (hGraph ?_ hE).trans ?_
  · intro p
    obtain ⟨keep, hq⟩ := hKeep p
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    change _ ≤ ‖((c/2 : ℝ) : ℂ)^2‖ₑ *
      ∏ k : Fin 1, nativeJetMass T κ ρ R R (dirs k (p k)) (U k (p k))
    rw [Fin.prod_univ_one]
    exact hTuple i g j hL κ ρ hκ hκCap hρ hz (fun k => β k (p k)) (fun k => dirs k (p k))
      (fun k => hDirs k (p k)) (fun k => hf k (p k)) keep (fun k => U k (p k)) n (fun k => q k (p k)) hq
  · have hArea : ‖((c/2 : ℝ) : ℂ)^2‖ₑ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹) := by
      rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg]
      · apply ENNReal.ofReal_le_ofReal
        have hWidth := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2
        exact (pow_le_pow_left₀ (packet7InitialRadius_half_pos D).le hWidth 2).trans_eq (by norm_num)
      · exact (packet7InitialRadius_half_pos D).le
    rw [Fin.prod_univ_one]
    exact mul_le_mul' hArea le_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
