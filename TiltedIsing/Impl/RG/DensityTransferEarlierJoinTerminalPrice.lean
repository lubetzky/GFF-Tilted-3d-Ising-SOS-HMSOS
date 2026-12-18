-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackTerminal
import TiltedIsing.Impl.RG.DensityTransferDividedRows
import TiltedIsing.Impl.RG.DensityTransferJointTerminalOrders
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.ReceivingParity

/-! # Volume-uniform terminal price of an earlier join -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Each terminal ordinary order of the actual masked joint read is
bounded by the root mass times the corresponding power of the ordinary
activity. The inverse-area read and the field division are retained. -/
theorem selectedEarlierJoinTerminalOrder_enorm_le_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    ∀ (κ A ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 16 * Real.sqrt G ≤ A →
    A * Real.sqrt ‖(nativeDivisor D g j)⁻¹‖ ≤ ρ →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    (∀ {I H : Type} (ordinary : I → NativeEarlierJoinWord 0) (root : H → NativeEarlierJoinWord 2)
      (J : Alg (irDim c L)) (n : ℤ × ℤ) (e M : ℝ≥0∞),
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let q (l : Fin 2) := if l = 0 then -n else n
      parityMap _ J = J → e < ⊤ → M < ⊤ →
      nativeEarlierJoinFamilyMass ordinary T κ A R ≤ e →
      nativeEarlierJoinFamilyMass root T κ ρ R ≤ M →
      (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w Fin.elim0 (ordinary a))))
        ((basis _).coord u (Q V))) →
      (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w q (root a))))
        ((basis _).coord u (Q J))) →
      ∀ r, ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r
        (Fin.lastCases (rescaleEven (nativeDivisor D g j)⁻¹ J) (fun _ : Fin r => V)) scalarPart‖ₑ ≤
        (M * (4 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal ((4 : ℝ)⁻¹ * (B/G)) * e)^r) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hGraph⟩ := p8JointGraph_enorm_le_of_selectedTransferRows P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j L hL D c T R G w Q C V κ A ρ hκ hcap hA hReserve hz
    I H ordinary root J n e M q hJ he hM hOrd hRoot hOrdRead hRootRead r
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  have hApos : 0 < A := (mul_pos (by norm_num) (Real.sqrt_pos.2 (by dsimp [G]; positivity))).trans_le hA
  have hDiv := inv_ne_zero (nativeDivisor_ne_zero_of_stepRatio_le D g j hz)
  have hρ : 0 < ρ := (mul_pos hApos (Real.sqrt_pos.2 (norm_pos_iff.mpr hDiv))).trans_le hReserve
  have hOrdFinite (a : I) : IsFiniteMeasure (ordinary a).measure.variation :=
    earlierJoin_finite_variation w ordinary κ A R hκ hApos hR (hOrd.trans_lt he) a
  have hRootFinite (a : H) : IsFiniteMeasure (root a).measure.variation :=
    earlierJoin_finite_variation w root κ ρ R hκ hρ hR (hRoot.trans_lt hM) a
  rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] at hOrd hRoot
  let d := (nativeDivisor D g j)⁻¹
  let divided (a : H) : NativeEarlierJoinWord 2 :=
    { root a with measure := d ^ ((root a).degree/2) • (root a).measure }
  letI : ∀ a : H, IsFiniteMeasure (root a).measure.variation := hRootFinite
  obtain ⟨hDivMass, hDivRead⟩ := nativeTransfer_dividedMass_and_hasSum_of_orderedRows w g j κ A ρ
    hApos.le hReserve (fun a => (root a).degree) (fun a => (root a).even)
    (fun a => (root a).colors) (fun a => (root a).dirs) (fun a => (root a).measure)
    q (fun _ => J) M hRoot hRootRead
  have hDivFinite (a : H) : IsFiniteMeasure (divided a).measure.variation := by
    letI := hRootFinite a
    dsimp only [divided]
    infer_instance
  have hFour : ENNReal.ofReal ((4 : ℝ)⁻¹) = (4 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  let src : Fin (r+1) → ℕ := Fin.cases 2 (fun _ => 0)
  let K : Fin (r+1) → Type := Fin.cases H (fun _ => I)
  let words (k : Fin (r+1)) : K k → NativeEarlierJoinWord (src k) :=
    Fin.cases (motive := fun k => K k → NativeEarlierJoinWord (src k)) divided (fun _ => ordinary) k
  let keep := twoSourceTransferRootSlots r
  let q' (k : Fin (r+1)) (_ : K k) (l : Fin (src k)) := q (keep.symm ⟨k,l⟩)
  let X : Fin (r+1) → Alg (irDim c L) := Fin.cases (rescaleEven d J) (fun _ => V)
  let E : Fin (r+1) → ℝ≥0∞ := Fin.cases M (fun _ => e)
  letI (k) (a : K k) : IsFiniteMeasure (words k a).measure.variation := by
    revert a
    refine Fin.cases ?_ (fun k => ?_) k
    · intro a
      exact hDivFinite a
    · intro a
      exact hOrdFinite a
  have hTransfers (p : ∀ k, K k) :
      ∃ k : Fin 2 ≃ Σ k, Fin (src k), ∀ l, q' (k l).1 (p (k l).1) (k l).2 = q l :=
    ⟨keep, fun l => congrArg q (keep.symm_apply_apply l)⟩
  have hEven (k) : parityMap _ (X k) = X k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [X, Fin.cases_zero, parityMap_rescaleEven, hJ]
    · exact p8Exponent_even D g L j
  have hRead (k) u : HasSum
      (fun a : K k => (basis _).coord u (Q (finiteWindowTransferWord
        w (words k a).colors (words k a).dirs (q' k a) (words k a).measure)))
      ((basis _).coord u (Q (X k))) := by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact hDivRead u
    · have hq (a : K k.succ) : q' k.succ a = Fin.elim0 := by
        funext l
        exact Fin.elim0 l
      simp only [hq]
      exact hOrdRead u
  have hBudget (k) : (∑' a : K k, nativeJetMass T κ A R R
      (words k a).dirs (words k a).measure) ≤ E k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact hDivMass
    · exact hOrd
  have h := hGraph i g j r L hL κ A hκ hcap hA hz
    (fun k a => (words k a).degree) (fun k _ => src k)
    (fun k a => (words k a).colors) (fun k a => (words k a).dirs)
    (fun k a => (words k a).dirs_length) (fun k a => (words k a).even)
    q' n hTransfers (fun k a => (words k a).measure) X hEven hRead E hBudget
  have hProd : ∏ k, E k = M * e ^ r := by
    rw [Fin.prod_univ_succ]
    simp [E]
  have hReindex : Fin.lastCases (rescaleEven d J) (fun _ : Fin r => V) = X ∘ Fin.revPerm := by
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp [X]
    · simp [X, Fin.rev_castSucc]
  change ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r (Fin.lastCases (rescaleEven d J) (fun _ => V))
    scalarPart‖ₑ ≤ _
  rw [hReindex, ← p8Graph_eq c L C r (X ∘ Fin.revPerm) (fun k => hEven (Fin.revPerm k)) scalarPart]
  change ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r X scalarPart‖ₑ ≤
    ENNReal.ofReal ((4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ * (B/G))^r) * ∏ k, E k at h
  rw [← p8Graph_eq c L C r X hEven scalarPart] at h
  let F := fun k => splitAlg (substitute (X k))
  have hComm (k l) : Commute (F k) (F l) := by
    apply gaussianExternal_commute_of_parity
    change parityMap _ (splitAlg (substitute (X k))) = splitAlg (substitute (X k))
    unfold splitAlg substitute
    rw [TiltedIsing.Impl.Reference.Packet7R1.parityMap_exteriorMap,
      TiltedIsing.Impl.Reference.Packet7R1.parityMap_exteriorMap, hEven k]
  rw [show (fun k => splitAlg (substitute ((X ∘ Fin.revPerm) k))) = F ∘ Fin.revPerm from rfl,
    referenceUV_gaussianCovarianceJointCumulant_equiv (Matrix.diagonal C) F hComm]
  refine h.trans ?_
  rw [hProd, ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)⁻¹),
    ENNReal.ofReal_pow (by dsimp [G]; positivity : 0 ≤ (4 : ℝ)⁻¹ * (B/G)), hFour]
  rw [mul_pow]
  apply le_of_eq
  ac_rfl

/-- The actual ordered two-source row pays the terminal area divisor,
uniformly in the period. The ordinary rows use the receiving exponent,
and the degree reserve pays for division of the joint row alone. -/
theorem selectedEarlierJoinTerminal_enorm_le_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    ∀ (κ A ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 16 * Real.sqrt G ≤ A →
    A * Real.sqrt ‖(nativeDivisor D g j)⁻¹‖ ≤ ρ →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    (∀ {I H : Type} (ordinary : I → NativeEarlierJoinWord 0) (root : H → NativeEarlierJoinWord 2)
      (J Y : Alg (irDim c L)) (n : ℤ × ℤ) (e M : ℝ≥0∞),
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let q (l : Fin 2) := if l = 0 then -n else n
      parityMap _ J = J → nativeReceivingVacuum D g L j ≠ 0 → scalarPart (substitute V) = 0 →
      Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
      e < ⊤ → M < ⊤ → ENNReal.ofReal ((4 : ℝ)⁻¹ * (B/G)) * e ≤ (2 : ℝ≥0∞)⁻¹ →
      nativeEarlierJoinFamilyMass ordinary T κ A R ≤ e →
      nativeEarlierJoinFamilyMass root T κ ρ R ≤ M →
      (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w Fin.elim0 (ordinary a))))
        ((basis _).coord u (Q V))) →
      (∀ u, HasSum (fun a => (basis _).coord u (Q (earlierJoinEval w q (root a))))
        ((basis _).coord u (Q J))) →
      ‖earlierJoinTerminalRead D g L j Y J‖ₑ ≤ M / 2) := by
  obtain ⟨B, κ₀, hB, hκ₀, hOrder⟩ := selectedEarlierJoinTerminalOrder_enorm_le_of_receivingRows P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j L hL D c T R G w Q C V κ A ρ hκ hcap hA hReserve hz
    I H ordinary root J Y n e M q hJ hVac hZero hLog he hM hSmall hOrd hRoot hOrdRead hRootRead
  have hFour : ENNReal.ofReal ((4 : ℝ)⁻¹) = (4 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hTwo : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hRatio : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
    rw [← hFour, ← hTwo, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)⁻¹)]
    norm_num
  have hQuarter : 2 * (M * (4 : ℝ≥0∞)⁻¹) = M / 2 := by
    rw [div_eq_mul_inv, mul_comm 2, mul_assoc, hRatio]
  rw [earlierJoinTerminalRead_apply, ← hQuarter]
  apply nativeReceivingJointTerminal_enorm_le_of_orderBounds D g L j Y J hJ hVac _ hZero hLog
  intro r
  exact (hOrder i g j L hL κ A ρ hκ hcap hA hReserve hz ordinary root J n e M hJ he hM
    hOrd hRoot hOrdRead hRootRead r).trans (mul_le_mul' le_rfl (pow_le_pow_left' hSmall r))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
