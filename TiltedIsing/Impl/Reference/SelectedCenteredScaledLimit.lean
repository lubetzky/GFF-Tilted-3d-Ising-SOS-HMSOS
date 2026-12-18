-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredScaledLog
import all TiltedIsing.Impl.Reference.SelectedCenteredScaledLog
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroArityLimit
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredPlacementLimit
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.Reference.SelectedCenteredPairHistory

/-! # Signed plane limits for the centered readout at a fixed shell -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredScaleWeight_mono {k k' : ℝ} (h : k ≤ k') (r : ℝ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (continuumSourceJetWeight k r x).toReal ≤ (continuumSourceJetWeight k' r x).toReal := by
  classical
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  let X := Finset.univ.image (fun i : Fin 2 ⊕ Fin 1 =>
    r • Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => 0) i)
  change ENNReal.ofReal (referenceUV_steinerWeight k X) ≤ ENNReal.ofReal (referenceUV_steinerWeight k' X)
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerWeight
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
    (referenceUV_steinerLength_nonneg X (Finset.univ_nonempty.image _))

/-- At a fixed receiving shell, each signed ordinary arity has a plane
limit if the ordinary coefficients converge in variation and their
engineering-weighted masses have a common summable envelope. The
finite series need only reconstruct the ordinary input on the incoming
mode mask. The contact subtraction stays in the covariance pencil. -/
theorem selectedCenteredLog_arity_tendsto_of_scaledInputSeries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ A κ : ℝ, 1 ≤ A ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ)
        (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        ∀ {I : Type*} (f : I → ℕ) (hf : ∀ l, Even (f l))
          (β : ∀ l, Fin (f l) → Bool × Bool)
          (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ L l, IsFiniteMeasure (U L l).variation] [∀ l, IsFiniteMeasure (V l).variation],
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) →
        ∀ E : I → ℝ≥0∞, (∑' l, E l) < ⊤ →
          (∀ᶠ L : ℝ in atTop,
            (∀ l, ENNReal.ofReal (A^(f l) * (r^(f l/2) / r^2)) *
              (U L l).variation Set.univ ≤ E l) ∧
            ∀ hT : 0 < t*L, letI : Fact (0 < t*L) := ⟨hT⟩
            ∃ J : Alg (irDim c L),
              nativeReceivingLowModeProjection c L j J =
                nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) ∧
              let Y l := nativeCenteredPairedWord c L (t*L) a (β l) (U L l)
              (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
              (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J))) →
          ∀ n, ∃ v : ℂ, Tendsto (fun L : ℝ => nativeOutgoingProbe D g w L (j+1)
            (nativeCenteredLogCoefficient D g w L j x τ n)) atTop (𝓝 v) := by
  classical
  obtain ⟨Γ₁,κ₁,hΓ₁,hκ₁,H₁⟩ := selectedCenteredOccupiedPair_single_placements_scaled_le P
  obtain ⟨Γ₂,μ,κ₂,hΓ₂,hμ,hκ₂,H₂⟩ := selectedCenteredOccupiedPair_placements_scaled_le P
  let A := max (1 + 4 * Real.sqrt Γ₁) (1 + 4 * Real.sqrt Γ₂)
  let κ := max κ₁ κ₂
  have hA : 1 ≤ A := (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * Real.sqrt Γ₁)).trans
    (le_max_left _ _)
  refine ⟨A,κ,hA,hκ₁.trans_le (le_max_left _ _),?_⟩
  intro i g w j x τ D Q c t a r hz hτ I f hf β U V _ _ hUV E hE hSeries n
  have hτ' {k : ℝ} (hk : k ≤ κ) :
      ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight k r x).toReal) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (centeredScaleWeight_mono hk r x)
      (by positivity)) (norm_nonneg _)).trans hτ
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  cases n with
  | zero =>
    refine ⟨0,tendsto_const_nhds.congr fun L => ?_⟩
    simp [nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  | succ n =>
    let cov (L : ℝ) (l : Fin (irDim c L)) := nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
    let read L := nativeOutgoingProbe D g w L (j+1)
    let F (L : ℝ) (p : Fin (n+1) → I) : ℂ := if hT : 0 < t*L then
      letI : Fact (0 < t*L) := ⟨hT⟩
      ∫ᵛ y, read L (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (cov L))
        (fun i => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (f (p i))
          (fun l => packet7C3RetainedPositionProbe c L (t*L) a (β (p i) l) (y i (.inl l))))))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
          (fun i => referenceUV_restoreCoefficient (t*L) (U L (p i)))]
      else 0
    have hLim (p : Fin (n+1) → I) : ∃ v, Tendsto (fun L => F L p) atTop (𝓝 v) :=
      tendsto_nativeCenteredPair_wordIntegral_of_variation (fun i => hf (p i)) D g w j hz x τ
        (fun i => β (p i)) (fun L i => U L (p i)) (fun i => V (p i)) (fun i => hUV (p i))
    let C := ENNReal.ofReal (‖nativeCarry D j g‖ * (t*Q.sqrtDisc) * r)
    let order : ℕ → ℝ≥0∞
      | 0 => 1
      | k+1 => ENNReal.ofReal (2 * (k.factorial : ℝ) / 4^(k+2) * (μ/Γ₂)^(k+1))
    let B (p : Fin (n+1) → I) := C * (∏ i, E (p i)) * order n
    have hB : (∑' p, B p) ≠ ⊤ := by
      unfold B
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      rw [tsum_pi_product (fun _ : Fin (n+1) => E), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hE.ne))
        (by cases n <;> simp [order])
    have hDom : ∀ᶠ L : ℝ in atTop, ∀ p, ‖F L p‖ₑ ≤ B p := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D,
        eventually_selectedProbe_in_lowShell D j, hSeries] with L hL hn hmesh hData p
      have hp : ‖adaptedMode L (0,0)‖ ≤ c*r :=
        (norm_le_planeNorm _).trans (by simpa only [div_eq_mul_inv] using hmesh)
      have hT := mul_pos ht hL
      letI periodPositive : Fact (0 < t*L) := ⟨hT⟩
      dsimp only [F]
      rw [dite_eq_left hT]
      refine (nativeCenteredPair_wordIntegral_le_occupied D g w L j x τ hn
        (fun i => β (p i)) (fun i => hf (p i)) (fun i => U L (p i))).trans ?_
      unfold B
      cases n with
      | zero =>
        refine (H₁ i g w hL j x τ hz hp (hτ' (le_max_left _ _)) hn (f ∘ p)
          (fun l => β (p l)) (fun l => U L (p l)) A (le_max_left _ _)).trans ?_
        have hprod : (∏ l : Fin 1, E (p l)) = E (p 0) := Fin.prod_univ_one _
        rw [hprod, show order 0 = 1 by rfl, mul_one]
        exact mul_le_mul' le_rfl (hData.1 (p 0))
      | succ n =>
        refine (H₂ i g w hL j x τ hz hp (hτ' (le_max_right _ _)) hn n (f ∘ p)
          (fun l => hf (p l)) (fun l => β (p l)) (fun l => U L (p l)) A (le_max_right _ _)).trans ?_
        exact mul_le_mul' (mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hData.1 (p k))) le_rfl
    obtain ⟨v,hv⟩ := tendsto_tsum_of_enorm_bound F B hB hDom hLim
    refine ⟨_, (hv.const_mul ((↑(n+1).factorial : ℂ)⁻¹)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_selectedProbe_in_lowShell D j, hSeries]
      with L hL hmesh hData
    have hT := mul_pos ht hL
    letI periodPositive : Fact (0 < t*L) := ⟨hT⟩
    obtain ⟨J,hMask,hs,hJ⟩ := hData.2 hT
    have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
      f c L (t*L) a β (U L) (cov L) (read L) J (n+1) hs hJ
    have hEq : HasSum (fun p => ((↑(n+1).factorial : ℂ)⁻¹) * F L p)
        (read L (stepLogCoefficient (cov L) (substitute J) (n+1))) := by
      simpa only [F, dite_eq_left hT] using hsum
    rw [centeredLogCoefficient_read_eq_of_lowModes D g w L j x τ (n+1) hmesh J hMask]
    change ((↑(n+1).factorial : ℂ)⁻¹) * (∑' p, F L p) =
      read L (stepLogCoefficient (cov L) (substitute J) (n+1))
    rw [← hEq.tsum_eq, tsum_mul_left]

end TiltedIsing.Impl.Reference.Packet7R1
