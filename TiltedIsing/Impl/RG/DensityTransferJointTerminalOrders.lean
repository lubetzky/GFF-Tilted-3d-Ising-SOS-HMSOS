-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferTerminalMasked
import TiltedIsing.Impl.RG.DensityTransferJointTerminalZero

/-! # Positive ordinary orders of the terminal joint-seed read -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem p8Graph_succ_ordinaryOrder {n : ℕ} (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (r : ℕ) (V : Fin (n+1) → Alg (irDim c L)) (R : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    p8Graph c L C (r+1) V R = ((r+1 : ℕ) : ℂ)⁻¹ * p8Graph c L C r V R := by
  unfold p8Graph
  simp only [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  ring

/-- For a joint insertion and at least one ordinary vertex, both
source slots may sit on the single joint vertex. The history bound
uses the same vertex count, with the factorial for the actual number
of ordinary vertices restored in the read. -/
theorem p8JointGraph_succ_enorm_le_of_selectedTransferRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (r : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {I : Fin (r+2) → Type} (f src : ∀ k, I k → ℕ)
      (β : ∀ k u, Fin (f k u) → Bool × Bool) (dirs : ∀ k u, Fin (f k u) → List (Fin 2)),
    (∀ k u l, (dirs k u l).length ≤ 2) → (∀ k u, Even (f k u)) →
    ∀ (q : ∀ k u, Fin (src k u) → ℤ × ℤ) (n : ℤ × ℤ),
    (∀ p : ∀ k, I k, ∃ keep : Fin 2 ≃ Σ k, Fin (src k (p k)),
      ∀ l, q (keep l).1 (p (keep l).1) (keep l).2 = if l = 0 then -n else n) →
    ∀ (U : ∀ k u, VectorMeasure ((Fin (f k u) ⊕ Fin (src k u)) → ℝ × ℝ) ℂ)
      [∀ k u, IsFiniteMeasure (U k u).variation] (X : Fin (r+2) → Alg (irDim c L)),
    (∀ k, parityMap _ (X k) = X k) →
    let window : Window := ⟨D, L, hL, 0⟩
    let C := nativeReceivingCovariance D g L j
    let Q := nativeReceivingLowModeProjection c L j
    let rows k u := finiteWindowTransferWord window (β k u) (dirs k u) (q k u) (U k u)
    (∀ k v, HasSum (fun u => (basis _).coord v (Q (rows k u))) ((basis _).coord v (Q (X k)))) →
    ∀ E : Fin (r+2) → ℝ≥0∞,
    (∀ k, (∑' u, nativeJetMass T κ ρ R R (dirs k u) (U k u)) ≤ E k) →
    ‖((L : ℂ)^2)⁻¹ * p8Graph c L C (r+1) (n := r+1) X scalarPart‖ₑ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * ∏ k, E k := by
  obtain ⟨B, κ₀, hB, hκ₀, hGraph⟩ := p8Graph_enorm_le_of_selectedTransferRows P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D c T R G _ _ κ ρ hκ hκCap hρ hz I f src β dirs hDirs hf
    q n hKeep U _ X hX window C Q rows hRows E hE
  have h := hGraph i g j r L hL κ ρ hκ hκCap hρ hz f src β dirs hDirs hf
    q n hKeep U X hX hRows E hE
  rw [p8Graph_succ_ordinaryOrder, mul_left_comm, enorm_mul]
  have hInv : ‖(((r+1 : ℕ) : ℂ)⁻¹)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
    exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos r))
  calc
    _ ≤ 1 * ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r X scalarPart‖ₑ := mul_le_mul' hInv le_rfl
    _ ≤ _ := by simpa only [one_mul] using h

/-- The selected joint terminal order has a single geometric constant
for every ordinary order. Order zero uses the single joint
vertex with both source slots. -/
theorem p8JointGraph_enorm_le_of_selectedTransferRows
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
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {I : Fin (r+1) → Type} (f src : ∀ k, I k → ℕ)
      (β : ∀ k u, Fin (f k u) → Bool × Bool) (dirs : ∀ k u, Fin (f k u) → List (Fin 2)),
    (∀ k u l, (dirs k u l).length ≤ 2) → (∀ k u, Even (f k u)) →
    ∀ (q : ∀ k u, Fin (src k u) → ℤ × ℤ) (n : ℤ × ℤ),
    (∀ p : ∀ k, I k, ∃ keep : Fin 2 ≃ Σ k, Fin (src k (p k)),
      ∀ l, q (keep l).1 (p (keep l).1) (keep l).2 = if l = 0 then -n else n) →
    ∀ (U : ∀ k u, VectorMeasure ((Fin (f k u) ⊕ Fin (src k u)) → ℝ × ℝ) ℂ)
      [∀ k u, IsFiniteMeasure (U k u).variation] (X : Fin (r+1) → Alg (irDim c L)),
    (∀ k, parityMap _ (X k) = X k) →
    let window : Window := ⟨D, L, hL, 0⟩
    let C := nativeReceivingCovariance D g L j
    let Q := nativeReceivingLowModeProjection c L j
    let rows k u := finiteWindowTransferWord window (β k u) (dirs k u) (q k u) (U k u)
    (∀ k v, HasSum (fun u => (basis _).coord v (Q (rows k u))) ((basis _).coord v (Q (X k)))) →
    ∀ E : Fin (r+1) → ℝ≥0∞,
    (∀ k, (∑' u, nativeJetMass T κ ρ R R (dirs k u) (U k u)) ≤ E k) →
    ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r (n := r) X scalarPart‖ₑ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ * (B/G))^r) * ∏ k, E k := by
  obtain ⟨κz, hκz, hZero⟩ := p8JointGraph_zero_enorm_le_of_selectedTransferRows P
  obtain ⟨B, κs, hB, hκs, hSucc⟩ := p8JointGraph_succ_enorm_le_of_selectedTransferRows P
  refine ⟨B, min κz κs, hB, lt_min hκz hκs, ?_⟩
  intro i g j r L hL D c T R G _ _ κ ρ hκ hκCap hρ hz I f src β dirs hDirs hf
    q n hKeep U _ X hX window C Q rows hRows E hE
  cases r with
  | zero =>
    have hProduct : (∏ k : Fin (0+1), E k) = E 0 := Fin.prod_univ_one E
    rw [hProduct, pow_zero, mul_one]
    exact hZero i g j L hL κ ρ hκ (hκCap.trans (min_le_left ..)) hρ hz
      f src β dirs hDirs hf q n hKeep U X hX hRows E hE
  | succ r =>
    refine (hSucc i g j r L hL κ ρ hκ (hκCap.trans (min_le_right ..)) hρ hz
      f src β dirs hDirs hf q n hKeep U X hX hRows E hE).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hCoeff : (4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1) =
        (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ * (B/G))^(r+1)) := by
      rw [mul_pow, show r+3 = (r+1)+2 by omega, pow_add]
      ring
    rw [hCoeff]
    exact mul_le_of_le_one_left (by dsimp [G]; positivity) (by norm_num)

/-- The geometrically priced ordinary orders of a joined insertion
sum to its terminal scalar bound. This applies after transporting an
earlier creation tuple to the receiving shell. -/
theorem nativeReceivingJointTerminal_enorm_le_of_orderBounds
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (Y J : Alg (irDim (packet7InitialRadius D) L)) (hJ : parityMap _ J = J)
    (hVac : nativeReceivingVacuum D g L j ≠ 0) (M : ℝ≥0∞) :
    let c := packet7InitialRadius D
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let U := rescaleEven (nativeDivisor D g j)⁻¹ J
    scalarPart (substitute V) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
    (∀ r, ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r
      (Fin.lastCases U (fun _ : Fin r => V)) scalarPart‖ₑ ≤ M * ((2 : ℝ≥0∞)⁻¹)^r) →
    ‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j Y (0, J))‖ₑ ≤ 2 * M := by
  intro c C V U hZero hLog hOrder
  have hSum := (p8Joint_sum D g L j Y J hJ hVac hZero hLog scalarPart).mul_left
    (((L : ℂ)^2)⁻¹)
  apply hSum.enorm_le_of_bounded (g := fun r => M * ((2 : ℝ≥0∞)⁻¹)^r)
  · have hs : HasSum (fun r => M * ((2 : ℝ≥0∞)⁻¹)^r)
        (∑' r, M * ((2 : ℝ≥0∞)⁻¹)^r) := ENNReal.summable.hasSum
    rwa [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm M 2] at hs
  · exact hOrder

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
