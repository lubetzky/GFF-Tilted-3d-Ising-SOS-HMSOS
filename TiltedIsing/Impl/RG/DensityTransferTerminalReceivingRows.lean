-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferTerminalMasked
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingHistoryInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting

/-! # The terminal mixed bound on the incoming receiving rows -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private structure TerminalSlotRows (window : Window) (j : ℕ) (κ ρ : ℝ)
    (m : ℕ) (q : Fin m → ℤ × ℤ)
    (X : Alg (irDim (packet7InitialRadius window.D) window.L)) (E : ℝ≥0∞) where
  Index : Type
  degree : Index → ℕ
  even : ∀ l, Even (degree l)
  colors : ∀ l, Fin (degree l) → Bool × Bool
  directions : ∀ l, Fin (degree l) → List (Fin 2)
  short : ∀ l a, (directions l a).length ≤ 2
  words : ∀ l, VectorMeasure ((Fin (degree l) ⊕ Fin m) → ℝ × ℝ) ℂ
  finite : ∀ l, IsFiniteMeasure (words l).variation
  mass : ∀ [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))],
    let R := ((2 : ℝ)^j)⁻¹
    nativeJetFamilyMass degree (packet7InitialRadius window.D / 2 * window.L) κ ρ R R
      directions words ≤ E
  read : ∀ u, HasSum (fun l => (basis _).coord u
      (nativeReceivingLowModeProjection (packet7InitialRadius window.D) window.L j
        (finiteWindowTransferWord window (colors l) (directions l) q (words l))))
      ((basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius window.D) window.L j X))

private theorem p8Graph_enorm_le_of_slotRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let G := 384 / Real.pi^2
    let window : Window := ⟨D, L, hL, 0⟩
    ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 16 * Real.sqrt G ≤ ρ →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ (V : Alg (irDim c L)) (X : Fin 2 → Alg (irDim c L)),
    parityMap _ V = V → (∀ k, parityMap _ (X k) = X k) →
    ∀ (n : ℤ × ℤ) (e : ℝ≥0∞) (E : Fin 2 → ℝ≥0∞),
    TerminalSlotRows window j κ ρ 0 Fin.elim0 V e →
    (∀ k, TerminalSlotRows window j κ ρ 1 (fun _ => if k = 0 then -n else n) (X k) (E k)) →
    ‖((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r (n := r+1)
      (Fin.addCases (m := r) (n := 2) (fun _ => V) X) scalarPart‖ₑ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * (e^r * E 0 * E 1) := by
  obtain ⟨B, κ₀, hB, hκ₀, hGraph⟩ := p8Graph_enorm_le_of_selectedTransferRows P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D c G window κ ρ hκ hcap hρ hz V X hv hx n e E ordinary marked
  let T := c/2*L
  let R := ((2 : ℝ)^j)⁻¹
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
  let src (k : Fin (r+2)) : ℕ := if r ≤ k.val then 1 else 0
  have hLeft (l : Fin r) : src (Fin.castAdd 2 l) = 0 := ite_eq_right (not_le.mpr l.isLt)
  have hRight (l : Fin 2) : src (Fin.natAdd r l) = 1 := ite_eq_left (Nat.le_add_right r _)
  let transfers (k : Fin (r+2)) : Fin (src k) → ℤ × ℤ :=
    fun _ => if k = Fin.natAdd r (0 : Fin 2) then -n else n
  let values : Fin (r+2) → Alg (irDim c L) := Fin.addCases (fun _ : Fin r => V) X
  let budget : Fin (r+2) → ℝ≥0∞ := Fin.addCases (fun _ : Fin r => e) E
  let rows (k : Fin (r+2)) :
      TerminalSlotRows window j κ ρ (src k) (transfers k) (values k) (budget k) :=
    Fin.addCases (motive := fun k =>
      TerminalSlotRows window j κ ρ (src k) (transfers k) (values k) (budget k))
      (fun l => by
        simp only [transfers, values, budget, Fin.addCases_left]
        rw [hLeft]
        have ht : (fun _ : Fin 0 => if Fin.castAdd 2 l = Fin.natAdd r (0 : Fin 2) then -n else n)
            = Fin.elim0 := funext (fun v => v.elim0)
        rw [ht]
        exact ordinary)
      (fun l => by
        simp only [transfers, values, budget, Fin.addCases_right, Fin.natAdd_inj]
        rw [hRight]
        exact marked l) k
  let axis (x : Σ k, Fin (src k)) : Fin 2 := ⟨x.1.val-r, by omega⟩
  let place (k : Fin 2) : Σ l, Fin (src l) :=
    ⟨Fin.natAdd r k, ⟨0, by rw [hRight]; decide⟩⟩
  let keep : Fin 2 ≃ Σ k, Fin (src k) :=
    { toFun := place
      invFun := axis
      left_inv := fun k => Fin.ext (Nat.add_sub_cancel_left r k.val)
      right_inv := fun ⟨k, v⟩ => by
        have hk : r ≤ k.val := by
          by_contra! hk
          have hv := v.isLt
          change v.val < (if r ≤ k.val then 1 else 0) at hv
          rw [ite_eq_right (not_le.mpr hk)] at hv
          omega
        have hidx : (place (axis ⟨k, v⟩)).1 = k := Fin.ext (Nat.add_sub_of_le hk)
        apply Sigma.ext hidx
        have hSub : Subsingleton (Fin (src k)) := by
          rw [show src k = 1 from ite_eq_left hk]
          infer_instance
        have hCast : hidx ▸ (place (axis ⟨k, v⟩)).2 = v := Subsingleton.elim _ _
        exact (eqRec_heq (φ := fun k => Fin (src k)) hidx _).symm.trans (heq_of_eq hCast) }
  have hKeep (k : Fin 2) : transfers (keep k).1 (keep k).2 = if k = 0 then -n else n := by
    change transfers (place k).1 (place k).2 = _
    simp [transfers, place, Fin.natAdd_inj]
  have hvAll (k : Fin (r+2)) : parityMap _ (values k) = values k := by
    refine Fin.addCases (motive := fun k => parityMap _ (values k) = values k)
      (fun l => by simpa [values] using hv) (fun l => by simpa [values] using hx l) k
  let (k : Fin (r+2)) (l : (rows k).Index) := (rows k).finite l
  have h := hGraph i g j r L hL κ ρ hκ hcap hρ hz
    (fun k => (rows k).degree) (fun k _ => src k)
    (fun k => (rows k).colors) (fun k => (rows k).directions)
    (fun k => (rows k).short) (fun k => (rows k).even) (fun k _ => transfers k)
    n (fun _ => ⟨keep, hKeep⟩) (fun k => (rows k).words) values hvAll
    (fun k => (rows k).read) budget (fun k => (rows k).mass)
  simpa [values, budget, Fin.prod_univ_add, Fin.prod_univ_two, mul_assoc] using h

private theorem terminalOrdinarySlotRows (window : Window) (g : ℂ) (j : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (e : ℝ≥0∞) (he : e < ⊤) :
    let D := window.D
    let L := window.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels := (nativePositionTrackLabels base j).2
    let V := p8Exponent D g L j
    let Q := nativeReceivingLowModeProjection c L j
    ∀ (U : NativePositionWords labels),
    nativeJetFamilyMassAt (labels.degree 0) T κ ρ R R (labels.directions 0) (U 0) ≤ e →
    (∀ (hT : 0 < T) (read : Alg (irDim c L) →ₗ[ℂ] ℂ), (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 U l)) (read (Q V))) →
    Nonempty (TerminalSlotRows window j κ ρ 0 Fin.elim0 V e) := by
  intro D L c T R base labels V Q U hMass hRead
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) window.pos
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRT : 0 < R*T := mul_pos hR hT
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨hRT⟩
  rw [nativeJetFamilyMassAt, dite_eq_left hRT] at hMass
  refine ⟨⟨_, labels.degree 0, labels.even 0, labels.colors 0, labels.directions 0,
    nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0,
    U 0, ?_, (fun [_] => hMass), ?_⟩⟩
  · intro l
    exact isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR
      (labels.positive 0 l) _ _ ((ENNReal.le_tsum l).trans_lt (hMass.trans_lt he))
  · intro u
    obtain ⟨μ, hμ, hCoord⟩ := coord_receivingProjection c L j u
    let b := (basis (irDim c L)).coord u
    have hPaired (l : _) : finiteWindowTransferWord window
        (labels.colors 0 l) (labels.directions 0 l) Fin.elim0 (U 0 l) =
        nativePositionTorusTrackRow base D j L hT 0 U l := by
      rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = (fun _ => 0) from funext (fun v => v.elim0)]
      exact finiteWindowTransferWord_zeroTransfer_eq_paired window _ _ _
    change HasSum (fun l => b (Q (finiteWindowTransferWord window
      (labels.colors 0 l) (labels.directions 0 l) Fin.elim0 (U 0 l)))) (b (Q V))
    simp only [hPaired]
    change ∀ Z, b (Q Z) = μ * b Z at hCoord
    rcases hμ with rfl | rfl
    · simp only [hCoord, zero_mul]
      exact hasSum_zero
    · have hMask (Z : Alg (irDim c L)) : b (Q Z) = b Z := by
        simpa only [one_mul] using hCoord Z
      simpa only [hMask] using hRead hT b hMask

private theorem terminalMarkedSlotRows {window : Window} {j : ℕ} {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {Z : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)} {M : ℝ≥0∞}
    (hZ : NativeMovingMarkedReceivingRep window κ ρ j Z M) (a : ℤ × ℤ) :
    Nonempty (TerminalSlotRows window j κ ρ 1 (fun _ => a) (Z a) M) := by
  obtain ⟨_, labs, words, hDirs, hFinite, hM, hRows⟩ := hZ.historyInput hκ hρ
  exact ⟨⟨_, labs.degree 1, labs.even 1, labs.colors 1, labs.directions 1, hDirs,
    words, hFinite, (fun [_] => hM), hRows a⟩⟩

/-- Signed, area-normalized terminal order with two separate marked vertices. -/
@[expose] noncomputable def nativeReceivingSeparateTerminalOrder
  (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j r : ℕ)
  (X Y : Alg (irDim (packet7InitialRadius D) L)) : ℂ :=
let c := packet7InitialRadius D
let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
((L : ℂ)^2)⁻¹ * p8Graph c L (nativeReceivingCovariance D g L j) r (n := r+1)
  (Fin.addCases (m := r) (n := 2) (fun _ => p8Exponent D g L j)
    (fun k => if k = 0 then divide X else divide Y)) scalarPart

/-- Divide the terminal mixed read by the torus area and bound it by
the two incoming marked masses. The first mark carries transfer `-n`
and the second carries transfer `n`. The ordinary exponent uses its
selected position track at the same receiving weight and spatial cap. -/
theorem p8TerminalScalar_and_orders_enorm_le_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    let window : Window := ⟨D, L, hL, 0⟩
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels := (nativePositionTrackLabels base j).2
    let V := p8Exponent D g L j
    let C := nativeReceivingCovariance D g L j
    let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt G ≤ ρ →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    nativeReceivingVacuum D g L j ≠ 0 → scalarPart (substitute V) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
    ∀ (U : NativePositionWords labels) (e BX BY : ℝ≥0∞), e < ⊤ →
    ENNReal.ofReal (B/G) * e ≤ (2 : ℝ≥0∞)⁻¹ →
    nativeJetFamilyMassAt (labels.degree 0) T κ ρ R R (labels.directions 0) (U 0) ≤ e →
    (∀ (hT : 0 < T) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      let Q := nativeReceivingLowModeProjection c L j
      (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 U l)) (read (Q V))) →
    ∀ (X Y : (ℤ × ℤ) → Alg (irDim c L)),
    (∀ n, parityMap _ (X n) = X n) → (∀ n, parityMap _ (Y n) = Y n) →
    NativeMovingMarkedReceivingRep window κ ρ j (fun n => divide (X n)) BX →
    NativeMovingMarkedReceivingRep window κ ρ j (fun n => divide (Y n)) BY →
    ∀ n, (‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j (Y n) (X (-n), 0))‖ₑ ≤
      2 * (ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY)) ∧
    ∀ r, ‖nativeReceivingSeparateTerminalOrder D g L j r (X (-n)) (Y n)‖ₑ ≤
    ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY * ((2 : ℝ≥0∞)⁻¹)^r := by
  obtain ⟨B, κ₀, hB, hκ₀, hGraph⟩ := p8Graph_enorm_le_of_slotRows P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j L hL D c T R G window base labels V C divide
    κ ρ hκ hcap hρ hρG hz hVac hZero hLog U e BX BY he hSmall hMass hRead X Y hx hy hX hY n
  obtain ⟨hOrd⟩ := terminalOrdinarySlotRows window g j hκ hρ e he U hMass hRead
  have hEven (Z : Alg (irDim c L)) (hZ : parityMap _ Z = Z) :
      parityMap _ (divide Z) = divide Z :=
    (parityMap_rescaleEven _ Z).trans (congrArg divide hZ)
  have hG : 0 < G := by dsimp [G]; positivity
  have hOrder r : ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r (n := r+1)
      (Fin.addCases (m := r) (n := 2) (fun _ => V)
        (fun k => if k = 0 then divide (X (-n)) else divide (Y n))) scalarPart‖ₑ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * (e^r * BX * BY) := by
    let values (k : Fin 2) := if k = 0 then divide (X (-n)) else divide (Y n)
    let budget (k : Fin 2) := if k = 0 then BX else BY
    have hOrdEven : parityMap _ V = V := p8Exponent_even D g L j
    have hValues (k : Fin 2) : parityMap _ (values k) = values k := by
      fin_cases k
      · simpa [values] using hEven (X (-n)) (hx (-n))
      · simpa [values] using hEven (Y n) (hy n)
    have hRows (k : Fin 2) :
        Nonempty (TerminalSlotRows window j κ ρ 1 (fun _ => if k = 0 then -n else n) (values k) (budget k)) := by
      by_cases hk : k = 0
      · simpa [values, budget, hk] using terminalMarkedSlotRows hκ hρ hX (-n)
      · simpa [values, budget, hk] using terminalMarkedSlotRows hκ hρ hY n
    simpa [values, budget] using
      hGraph i g j r L hL κ ρ hκ hcap hρG hz V values hOrdEven hValues n e budget hOrd (fun k => (hRows k).some)

  exact ⟨p8TerminalScalar_enorm_le_of_selectedOrderBounds D g L j (X (-n)) (Y n)
    (hx (-n)) (hy n) hVac hB.le hG e BX BY hSmall hZero hLog hOrder,
    fun r => (hOrder r).trans (p8TerminalOrderBudget_le_geometric hB.le hG hSmall BX BY r)⟩

/-- Sum the signed terminal orders on the selected receiving rows. -/
theorem p8TerminalScalar_enorm_le_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    let window : Window := ⟨D, L, hL, 0⟩
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels := (nativePositionTrackLabels base j).2
    let V := p8Exponent D g L j
    let C := nativeReceivingCovariance D g L j
    let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt G ≤ ρ →
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    nativeReceivingVacuum D g L j ≠ 0 → scalarPart (substitute V) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
    ∀ (U : NativePositionWords labels) (e BX BY : ℝ≥0∞), e < ⊤ →
    ENNReal.ofReal (B/G) * e ≤ (2 : ℝ≥0∞)⁻¹ →
    nativeJetFamilyMassAt (labels.degree 0) T κ ρ R R (labels.directions 0) (U 0) ≤ e →
    (∀ (hT : 0 < T) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      let Q := nativeReceivingLowModeProjection c L j
      (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 U l)) (read (Q V))) →
    ∀ (X Y : (ℤ × ℤ) → Alg (irDim c L)),
    (∀ n, parityMap _ (X n) = X n) → (∀ n, parityMap _ (Y n) = Y n) →
    NativeMovingMarkedReceivingRep window κ ρ j (fun n => divide (X n)) BX →
    NativeMovingMarkedReceivingRep window κ ρ j (fun n => divide (Y n)) BY →
    ∀ n, ‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j (Y n) (X (-n), 0))‖ₑ ≤
      2 * (ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY) := by
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := p8TerminalScalar_and_orders_enorm_le_of_receivingRows P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j L hL D c T R G window base labels V C divide
    κ ρ hκ hcap hρ hρG hz hVac hZero hLog U e BX BY he hSmall hMass hRead X Y hx hy hX hY n
  exact (hBound i g j L hL κ ρ hκ hcap hρ hρG hz hVac hZero hLog U e BX BY he hSmall
    hMass hRead X Y hx hy hX hY n).1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
