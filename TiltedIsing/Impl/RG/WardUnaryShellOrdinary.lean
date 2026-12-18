-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUnaryShellFromRows
public import TiltedIsing.Impl.RG.WardInteractionFromRows
import all TiltedIsing.Impl.RG.WardRootedShellAssembly
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

public section

open MeasureTheory PowerSeries
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock

/-- The finite-budget one-source clause follows from the actual
ordinary row representation at the selected shell, with one common
activity threshold for the scalar and positive-degree terms. -/
theorem selectedWardUnaryShell_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/201 →
        ∀ (L : ℝ), 0 < L → let T := c/2*L
        ∀ (hT : 0 < T) [Fact (0 < T)] [Fact (0 < R*T)]
          (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        let A := (99/100)*ρ
        ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        Γ ≤ (A/4)^2 → 16*Γ/A^2 ≤ 1/100 →
        (16*(384/Real.pi^2))*(201/200)/ρ^2 ≤ 1/100 →
        ∀ {I : Type} [Countable I] (f : I → ℕ) (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D (g : ℂ) j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ ENNReal.ofReal (1/800) →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D (g : ℂ) L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        let B := RootedWardRepresented D L hT κ ρ
        ∀ x a, a < ⊤ → B j x a →
          ∃ b c, B (j+1) (nativeSelfContraction D g L j x) b ∧
            B (j+1) (nativeInteractionInsertion D g L j x) c ∧
            ENNReal.ofReal (2/3)*a + (b+c) ≤ ENNReal.ofReal q*a ∧
            ‖scalarPart (read D g L false j 0 0 x)‖ₑ + ENNReal.ofReal q*a ≤ a := by
  classical
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hContract⟩ :=
    selectedWardUnaryShell_of_ordinaryRows_and_interaction P
  obtain ⟨θs, Γs, κs, hθs, hΓs, hκs, hSc⟩ := selectedWardUnaryScalar_bounds_of_ordinaryRows P
  obtain ⟨θi, Γi, κi, hθi, hΓi, hκi, hInt⟩ := selectedWardInteraction_represented_of_ordinaryRows P
  let θ := max θc (max θs θi)
  let Γ := max Γc (max Γs Γi)
  let κ₀ := min κc (min κs κi)
  have hθ : 0 < θ := hθc.trans_le (le_max_left _ _)
  refine ⟨θ, Γ, κ₀, hθ, hΓc.trans (le_max_left _ _), lt_min hκc (lt_min hκs hκi), ?_⟩
  intro i g j D c R hz L hL T hT _ _ κ ρ hκ hcap hρ A hRes hGram hPrice hScalarPrice
    I _ f hf β dirs hDirs U _ V O Q Y E hE hO hW hYs hY B
  have hR : 0 < R := by dsimp only [R]; positivity
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let ζ := (nativeDivisor D (g : ℂ) j)⁻¹
  let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
  have hz' : ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hζ : ‖ζ‖ ≤ 201/200 := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hδ : δ ≤ 1 := by
    apply le_trans _ (show (1/100 : ℝ) ≤ 1 by norm_num)
    refine le_trans ?_ hScalarPrice
    unfold δ
    gcongr
  have hSmall (x : ℝ) (hx : x ≤ θ) : ENNReal.ofReal x * E ≤ ENNReal.ofReal (1/800) :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hx) le_rfl).trans hE
  have hhalf : ENNReal.ofReal (1/800 : ℝ) ≤ (1/2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hReserve (x : ℝ) (hx : x ≤ Γ) : ρ * Real.sqrt (1/2) + 4*Real.sqrt x ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by norm_num))).trans hRes
  have hReserveS : 4*Real.sqrt Γs ≤ A := (le_add_of_nonneg_left (by positivity)).trans
    (hReserve Γs ((le_max_left _ _).trans (le_max_right _ _)))
  have hEC : ENNReal.ofReal θc * E ≤ ENNReal.ofReal (1/800) := hSmall _ (le_max_left _ _)
  have hES : ENNReal.ofReal θs * E ≤ ENNReal.ofReal (1/800) :=
    hSmall _ ((le_max_left _ _).trans (le_max_right _ _))
  have hEI : ENNReal.ofReal θi * E ≤ ENNReal.ofReal (1/800) :=
    hSmall _ ((le_max_right _ _).trans (le_max_right _ _))
  have hMoment (x : Field D L) (a : ℝ≥0∞) (ha : a < ⊤)
      (he : parityMap _ x = x) (hx : B j x a) :
      Summable (fun r : ℕ => ‖scalarPart (coeff (r+1)
        (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
          (substitute O) (substitute (rescaleEven ζ x))))‖) := by
    have h := (hSc i g j hz' hζ L hL hT κ ρ hκ
      (hcap.trans ((min_le_right _ _).trans (min_le_left _ _))) hρ hReserveS hδ
      f hf β dirs hDirs U (hES.trans hhalf) hO hW hYs hY x a ha he hx).2
    have hBnd : 8 * ENNReal.ofReal θs * a * E ≤ ENNReal.ofReal (1/100)*a := by
      calc
        _ = (8 * (ENNReal.ofReal θs * E)) * a := by ac_rfl
        _ ≤ (8 * ENNReal.ofReal (1/800)) * a := mul_le_mul' (mul_le_mul' le_rfl hES) le_rfl
        _ = _ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    exact tsum_enorm_ne_top_iff_summable_norm.mp
      ((h.trans hBnd).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha)).ne
  have hInteraction (x : Field D L) (a : ℝ≥0∞) (ha : a < ⊤)
      (he : parityMap _ x = x) (hx : B j x a) :
      B (j+1) (nativeInteractionInsertion D g L j x) (ENNReal.ofReal (1/100) * a) := by
    have h := hInt i (g : ℂ) j hz' hζ L hL hT κ ρ hκ
      (hcap.trans ((min_le_right _ _).trans (min_le_right _ _))) hρ
      (hReserve Γi ((le_max_right _ _).trans (le_max_right _ _)))
      f hf β dirs hDirs U (hEI.trans hhalf) hO hW hYs hY x a ha he hx (hMoment x a ha he hx)
    apply RootedWardRepresented.mono h
    calc
      _ = (8 * (ENNReal.ofReal θi * E)) * a := by
        change 8 * ENNReal.ofReal θi * a * E = _
        ac_rfl
      _ ≤ (8 * ENNReal.ofReal (1/800)) * a := mul_le_mul' (mul_le_mul' le_rfl hEI) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  exact hContract i g j hz L hL hT κ ρ hκ (hcap.trans (min_le_left _ _)) hρ
    (hReserve Γc (le_max_left _ _)) ((le_max_left Γc _).trans hGram)
    (le_trans (by gcongr; exact le_max_left Γc _) hPrice) hScalarPrice
    f hf β dirs hDirs U hEC hO hW hYs hY hInteraction

end TiltedIsing.Impl.RG.Weak51.WardMerger
