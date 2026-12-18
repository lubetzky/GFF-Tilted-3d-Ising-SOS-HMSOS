-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredScaledPair
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
public import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.SelectedCenteredPairHistory
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedReadoutSum
public import TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Connected centered readout at the receiving shell scale -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredLogCoefficient_read_eq_of_lowModes
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (n : ℕ)
    (hmesh : planeNorm (adaptedMode L (0,0)) ≤ packet7InitialRadius D / 2^j)
    (J : Alg (irDim (packet7InitialRadius D) L))
    (hJ : nativeReceivingLowModeProjection (packet7InitialRadius D) L j J =
      nativeReceivingLowModeProjection (packet7InitialRadius D) L j (nativeCenteredPositionInput D g L j)) :
    let cov l := nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
    let read := nativeOutgoingProbe D g w L (j+1)
    read (nativeCenteredLogCoefficient D g w L j x τ n) =
      read (stepLogCoefficient cov (substitute J) n) := by
  intro cov read
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let Q := nativeReceivingLowModeProjection c L j
  let F := partialWick cov
  let X := substitute (nativeCenteredPositionInput D g L j)
  let Y := substitute J
  have hcov (l : Fin (irDim c L)) (hl : l ∉ lowShellModes c L j) : cov l = 0 := by
    change nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l) = 0
    rw [show nativeReceivingCovariance D g L j l = 0 from
      P.shellCovariance_eq_zero_off_lowShellModes c (packet7Radius_pos D) L j
        (nativeStepRatio D g j) l hl, zero_mul]
  have hWick (Z : Alg (irDim c L)) : Q (F (Q Z)) = Q (F Z) :=
    partialWick_lowModeProjection c L j cov hcov Z
  have hSub (Z : Alg (irDim c L)) : Q (substitute Z) = substitute (Q Z) :=
    torus_substitute_of_mode (fun l => if l ∈ lowShellModes c L j then 1 else 0) Z
  have hXY : Q X = Q Y := by
    change Q (substitute (nativeCenteredPositionInput D g L j)) = Q (substitute J)
    rw [hSub, hSub, hJ]
  have hM : PowerSeries.map Q.toRingHom (firstSourceExternalMomentSeries F X) =
      PowerSeries.map Q.toRingHom (firstSourceExternalMomentSeries F Y) := by
    ext k
    simp only [PowerSeries.coeff_map, firstSourceExternalMomentSeries,
      PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe]
    change Q (((k.factorial : ℂ)⁻¹) • F (X^k)) = Q (((k.factorial : ℂ)⁻¹) • F (Y^k))
    simp only [map_smul, ← hWick (X^k), ← hWick (Y^k), map_pow, hXY]
  have hQ : Q (stepLogCoefficient cov X n) = Q (stepLogCoefficient cov Y n) := by
    rw [stepLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient_map_algHom,
      firstSourceOrdinaryLogCoefficient_map_algHom, hM]
  have hRead (Z : Alg (irDim c L)) : read (Q Z) = read Z :=
    nativeOutgoingProbe_lowModeProjection D g w L j (j+1) hmesh Z
  rw [(nativeCenteredLogCoefficient_eq_localizedKinetic D g w L j x τ n hmesh).2]
  have he := congrArg read hQ
  rwa [hRead, hRead] at he

/-- Every nonlinear arity of the actual selected centered covariance pencil
has a geometric envelope in terms of the ordinary input mass. The
engineering weight per incoming block extracts one outgoing shell
radius. The signed kinetic coefficient can occur as a degree-two
input in the supplied coefficient series (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredLog_nonlinear_le_of_scaledInputSeries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ μ κ : ℝ, 1 ≤ Γ ∧ 0 < μ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        planeNorm (adaptedMode L (0,0)) ≤ c / 2^j →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ [Fact (0 < T)] {I : Type*} (d : I → ℕ) (_hd : ∀ l, Even (d l)) (β : ∀ l, Fin (d l) → Bool × Bool)
          (U : ∀ l, VectorMeasure ((Fin (d l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
        ∀ A : ℝ, 1 + 4 * Real.sqrt Γ ≤ A →
          let mass := ∑' l, ENNReal.ofReal (A^(d l) * (r^(d l/2) / r^2)) * (U l).variation Set.univ
          let θ := ENNReal.ofReal (μ/Γ)
          θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          ∀ J : Alg (irDim c L),
          nativeReceivingLowModeProjection c L j J =
            nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) →
          let Y l := nativeCenteredPairedWord c L T a (β l) (U l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) →
          let q τ n := nativeOutgoingProbe D g w L (j+1)
            (nativeCenteredLogCoefficient D g w L j x τ n)
          let C := ENNReal.ofReal (‖nativeCarry D j g‖ * (t*Q.sqrtDisc) * r)
          (∀ n, ‖q τ (n+2)‖ₑ ≤ C * (2 * θ * mass^2) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
          (∑' n, ‖q τ (n+2)‖ₑ) ≤ C * (4 * θ * mass^2) := by
  classical
  obtain ⟨Γ, μ, κ, hΓ, hμ, hκ, H⟩ := selectedCenteredOccupiedPair_placements_scaled_le P
  refine ⟨Γ, μ, κ, hΓ, hμ, hκ, ?_⟩
  intro i g w L hL j x τ D Q c t T a r hz hmesh hτ hn _ I d hd β U _ A hA mass θ hsmall J hMask Y hs hJ q C
  have hp : ‖adaptedMode L (0,0)‖ ≤ c*r :=
    (norm_le_planeNorm _).trans (by simpa only [div_eq_mul_inv] using hmesh)
  let F (n : ℕ) (l : Fin (n+2) → I) :=
    ∑ k : {k : (∀ i, Fin (d (l i)) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
      nativeCenteredRestoredPairPlacementMass D g w L j x τ
        (fun i => β (l i)) k (fun i => U (l i))
  let K (n : ℕ) : ℝ := 2 * (n.factorial : ℝ) / 4^(n+2) * (μ/Γ)^(n+1)
  let B (l : I) := ENNReal.ofReal (A^(d l) * (r^(d l/2) / r^2)) * (U l).variation Set.univ
  have hθ₀ : 0 ≤ μ/Γ := div_nonneg hμ.le (zero_le_one.trans hΓ)
  have hArity (n : ℕ) : (∑' l, F n l) ≤ C * ENNReal.ofReal (K n) * mass^(n+2) := by
    calc
      _ ≤ ∑' l : Fin (n+2) → I, (C * (∏ j, B (l j))) * ENNReal.ofReal (K n) :=
        ENNReal.tsum_le_tsum fun l => H i g w hL j x τ hz hp hτ hn n (d ∘ l) (fun i => hd (l i))
          (fun j => β (l j)) (fun j => U (l j)) A hA
      _ = C * ENNReal.ofReal (K n) * mass^(n+2) := by
        simp_rw [mul_right_comm C, ENNReal.tsum_mul_left]
        rw [tsum_pi_product (fun _ : Fin (n+2) => B), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
  have hfactor (n : ℕ) :
      ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹) * ENNReal.ofReal (K n) ≤ 2 * θ^(n+1) := by
    have hNat : (n.factorial : ℝ) ≤ (n+2).factorial := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ n+2)
    have hp : 1 ≤ (4 : ℝ)^(n+2) := one_le_pow₀ (by norm_num)
    have hc : 0 < ((n+2).factorial : ℝ) := by positivity
    have h0 : (2 * (n.factorial : ℝ) / 4^(n+2)) ≤ 2 * (n+2).factorial := by
      exact (div_le_self (by positivity) hp).trans (mul_le_mul_of_nonneg_left hNat (by norm_num))
    have h1 : ((↑(n+2).factorial : ℝ)⁻¹) * (2 * (n.factorial : ℝ) / 4^(n+2)) ≤ 2 := by
      rw [inv_mul_le_iff₀ hc, mul_comm _ (2 : ℝ)]
      exact h0
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    rw [← htwo, show θ = ENNReal.ofReal (μ/Γ) from rfl, ← ENNReal.ofReal_pow hθ₀,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [K]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hθ₀ _)
  have hterm (n : ℕ) : ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹) * (∑' l, F n l) ≤
      C * (2 * θ * mass^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    let a := ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹)
    calc
      _ ≤ a * (C * ENNReal.ofReal (K n) * mass^(n+2)) :=
        mul_le_mul' le_rfl (hArity n)
      _ = C * ((a * ENNReal.ofReal (K n)) * mass^(n+2)) := by ac_rfl
      _ ≤ C * (2 * θ^(n+1) * mass^(n+2)) :=
        mul_le_mul' le_rfl (mul_le_mul' (hfactor n) le_rfl)
      _ = C * (2 * θ * mass^2) * (θ*mass)^n := by
        rw [pow_succ θ, pow_add mass, mul_pow]
        ring
      _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)
  let cov l := nativeReceivingCovariance D g L j l *
    (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
  let read := nativeOutgoingProbe D g w L (j+1)
  have hq (n : ℕ) : ‖q τ (n+2)‖ₑ ≤
      ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹) * ∑' l, F n l := by
    have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
      d c L T a β U cov read J (n+2) hs hJ
    change ‖read (nativeCenteredLogCoefficient D g w L j x τ (n+2))‖ₑ ≤ _
    rw [centeredLogCoefficient_read_eq_of_lowModes D g w L j x τ (n+2) hmesh J hMask,
      ← ENNReal.tsum_mul_left]
    apply hsum.enorm_le_of_bounded ENNReal.summable.hasSum
    intro l
    rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
    exact mul_le_mul' le_rfl (nativeCenteredPair_wordIntegral_le_occupied D g w L j x τ hn
      (fun i => β (l i)) (fun i => hd (l i)) (fun i => U (l i)))
  refine ⟨fun n => (hq n).trans (hterm n), ?_⟩
  calc
    _ ≤ ∑' n, C * (2 * θ * mass^2) * (2 : ℝ≥0∞)⁻¹ ^ n :=
      ENNReal.tsum_le_tsum fun n => (hq n).trans (hterm n)
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      have h : (4 : ℝ≥0∞) = 2*2 := by norm_num
      rw [h]
      ac_rfl

/-- The first connected order of the selected centered pencil is
bounded by the full ordinary input mass, with exactly one factor of
the shell radius after putting the incoming words in engineering units. -/
theorem selectedCenteredLog_one_le_of_scaledInputSeries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ : ℝ, 1 ≤ Γ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        planeNorm (adaptedMode L (0,0)) ≤ c / 2^j →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ [Fact (0 < T)] {I : Type*} (d : I → ℕ) (_hd : ∀ l, Even (d l)) (β : ∀ l, Fin (d l) → Bool × Bool)
          (U : ∀ l, VectorMeasure ((Fin (d l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
        ∀ A : ℝ, 1 + 4 * Real.sqrt Γ ≤ A →
          let mass := ∑' l, ENNReal.ofReal (A^(d l) * (r^(d l/2) / r^2)) * (U l).variation Set.univ
          ∀ J : Alg (irDim c L),
          nativeReceivingLowModeProjection c L j J =
            nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) →
          let Y l := nativeCenteredPairedWord c L T a (β l) (U l)
          (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) →
          (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J)) →
          ‖nativeOutgoingProbe D g w L (j+1) (nativeCenteredLogCoefficient D g w L j x τ 1)‖ₑ ≤
            ENNReal.ofReal (‖nativeCarry D j g‖ * (t*Q.sqrtDisc) * r) * mass := by
  classical
  obtain ⟨Γ, κ, hΓ, hκ, H⟩ := selectedCenteredOccupiedPair_single_placements_scaled_le P
  refine ⟨Γ, κ, hΓ, hκ, ?_⟩
  intro i g w L hL j x τ D Q c t T a r hz hmesh hτ hn _ I d hd β U _ A hA mass J hMask Y hs hJ
  have hp : ‖adaptedMode L (0,0)‖ ≤ c*r :=
    (norm_le_planeNorm _).trans (by simpa only [div_eq_mul_inv] using hmesh)
  let cov l := nativeReceivingCovariance D g L j l *
    (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
  let read := nativeOutgoingProbe D g w L (j+1)
  let E := ENNReal.ofReal (‖nativeCarry D j g‖ * (t*Q.sqrtDisc) * r)
  let B (l : I) := ENNReal.ofReal (A^(d l) * (r^(d l/2) / r^2)) * (U l).variation Set.univ
  rw [centeredLogCoefficient_read_eq_of_lowModes D g w L j x τ 1 hmesh J hMask]
  have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
    d c L T a β U cov read J 1 hs hJ
  have hb : ‖read (stepLogCoefficient cov (substitute J) 1)‖ₑ ≤
      ∑' p : Fin 1 → I, E * B (p 0) := by
    apply hsum.enorm_le_of_bounded ENNReal.summable.hasSum
    intro p
    rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, ENNReal.ofReal_one, one_mul]
    exact (nativeCenteredPair_wordIntegral_le_occupied D g w L j x τ hn
      (fun l => β (p l)) (fun l => hd (p l)) (fun l => U (p l))).trans
        (H i g w hL j x τ hz hp hτ hn (d ∘ p) (fun l => β (p l)) (fun l => U (p l)) A hA)
  refine hb.trans_eq ?_
  change (∑' p : Fin 1 → I, E * B (p 0)) = E * ∑' l, B l
  rw [← ENNReal.tsum_mul_left]
  exact (Equiv.funUnique (Fin 1) I).tsum_eq (fun l => E * B l)

end TiltedIsing.Impl.Reference.Packet7R1
