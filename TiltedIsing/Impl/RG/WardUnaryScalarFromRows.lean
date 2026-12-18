-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardScalarCumulantSeries
public import TiltedIsing.Impl.RG.WardUnaryScalarEmission
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import all TiltedIsing.Impl.Reference.PositionSourceLogReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.RG.WardNativeSelfContraction
import all TiltedIsing.Impl.RG.WardRootedUnaryMass
import Mathlib.Tactic

public section

open MeasureTheory PowerSeries
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

/-- The scalar emission estimate on a native receiving shell from its
ordinary row representation and ordinary activity. The constant is the
zeroth-order Gram reserve plus the positive-order activity gain. -/
theorem selectedWardUnaryScalar_bounds_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let ζ := (nativeDivisor D (g : ℂ) j)⁻¹
        ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/2 → ‖ζ‖ ≤ 201/200 →
        ∀ (L : ℝ), 0 < L →
        let T := c/2*L
        ∀ (hT : 0 < T) [Fact (0 < T)] [Fact (0 < R*T)]
          (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        let A := (99/100)*ρ
        let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
        4*Real.sqrt Γ ≤ A → δ ≤ 1 →
        ∀ {I : Type} (f : I → ℕ) (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D (g : ℂ) j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ 1/2 →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D (g : ℂ) L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        ∀ (x : Field D L) (a : ℝ≥0∞), a < ⊤ → parityMap _ x = x →
          RootedWardRepresented D L hT κ ρ j x a →
          let SLog := markedStepLogSeries (partialWick (nativeReceivingCovariance D (g : ℂ) L j))
            (substitute O) (substitute (rescaleEven ζ x))
          (‖scalarPart (read D g L false j 0 0 x)‖ₑ ≤
            ENNReal.ofReal δ * a + 8 * ENNReal.ofReal θ * a * E) ∧
          (∑' r : ℕ, ‖scalarPart (coeff (r+1) SLog)‖ₑ) ≤ 8 * ENNReal.ofReal θ * a * E := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSeries⟩ := selectedWardScalarCumulantSeries_mass_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D c R ζ hz hζ L hL T hT _ _ κ ρ hκ hcap hρ A δ hA hδ
    I f hf β dirs hDirs U _ V O Q Y E hsmall hO hW hYs hY x a ha hEven hx SLog
  have hR : 0 < R := by dsimp only [R]; positivity
  have hE : E < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro h
    rw [h, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hθ))] at hsmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hsmall
  let price := 8 * ENNReal.ofReal θ * a * E
  have hp : price < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) ha) hE
  suffices hPos : (∑' r : ℕ, ‖scalarPart (coeff (r+1) SLog)‖ₑ) ≤ price from
    ⟨wardUnaryScalar_emission_le_of_positiveOrders D g L j hL hz hT κ ρ hκ hρ x a price ha hp hx hW hO hδ hPos,
      hPos⟩
  obtain ⟨_, H, S, _, hS, hMass⟩ := hx
  let Z (h : H) := rootedJetWord D L (S h).colors (S h).directions (S h).coefficient
  have hMassFin : (∑' h, rootedJetMass T κ ρ R (S h).directions (S h).coefficient) < ⊤ :=
    hMass.trans_lt ha
  have hZs (u) : Summable (fun h => ‖(basis _).coord u (Q (Z h))‖) :=
    (wardRootedProjected_summable D L j κ ρ R hκ hρ hR u S hMassFin).norm
  have hRead (z : Field D L) : scalarPart (Q z) = scalarPart z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (m := irDim c L) (fun k => if blockMode k ∈ lowShellModes c L j then 1 else 0) z)
  let J := H ⊕ I
  let F : J → ℕ := Sum.elim (fun h => (S h).fields) f
  let src : J → ℕ := Sum.elim (fun h => (S h).sources) (fun _ => 0)
  let colors : ∀ l : J, Fin (F l) → Bool × Bool :=
    fun l => Sum.casesOn (motive := fun l => Fin (F l) → Bool × Bool)
      l (fun h => (S h).colors) β
  let ds : ∀ l : J, Fin (F l) → List (Fin 2) :=
    fun l => Sum.casesOn (motive := fun l => Fin (F l) → List (Fin 2))
      l (fun h => (S h).directions) dirs
  let μ : ∀ l : J, VectorMeasure (Slots (F l) (src l)) ℂ :=
    fun l => Sum.casesOn (motive := fun l => VectorMeasure (Slots (F l) (src l)) ℂ)
      l (fun h => (S h).coefficient) U
  haveI (l : J) : IsFiniteMeasure (μ l).variation := by
    cases l with
    | inl h => exact (S h).finite_variation
    | inr l => exact inferInstanceAs (IsFiniteMeasure (U l).variation)
  have hF (l : J) : Even (F l) := by
    cases l with
    | inl h => exact (S h).even
    | inr l => exact hf l
  have hDs : ∀ (l : J) (k : Fin (F l)), (ds l k).length ≤ 2 := by
    rintro (h | l) k
    · exact (S h).directions_le k
    · exact hDirs l k
  let B (h : H) := ENNReal.ofReal (A^((S h).fields) *
    (Real.sqrt R)^((S h).fields) * R^(ordinaryJetOrder (S h).directions)) *
    (‖ζ^((S h).fields/2)‖ₑ *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(S h).coefficient.variation)
  have hB (h : H) : B h ≤ rootedJetMass T κ ρ R (S h).directions (S h).coefficient := by
    unfold B rootedJetMass
    rw [← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc
      _ = (‖ζ^((S h).fields/2)‖ * A^((S h).fields)) *
          ((Real.sqrt R)^((S h).fields) * R^(ordinaryJetOrder (S h).directions)) := by ring
      _ ≤ _ := by
        rw [mul_pow ρ, mul_assoc (ρ^((S h).fields))]
        exact mul_le_mul_of_nonneg_right (rootedUnary_degreeReserve ζ hζ ρ hρ (S h).even)
          (show 0 ≤ (Real.sqrt R)^((S h).fields) * R^(ordinaryJetOrder (S h).directions) by positivity)
  have hBsum : (∑' h, B h) ≤ a := (ENNReal.tsum_le_tsum hB).trans hMass
  let Cov := Matrix.diagonal (nativeReceivingCovariance D (g : ℂ) L j)
  let scaled (n : ℕ) (h : H) (p : Fin (n+1) → I) :=
    ((n+1).factorial : ℂ)⁻¹ * ζ^((S h).fields/2) *
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant Cov (fun l =>
        splitAlg (substitute (Fin.cons (α := fun _ => Field D L) (Z h) (Y ∘ p) l)))))
  have hSeries' := hSeries i g j hz L hL κ hκ hcap
    (Sum.inl : H → J) (Sum.inr : I → J) F src (fun h => (S h).hasSource) hF colors ds hDs μ A hA hsmall
  have hMass' : (∑' n, ∑' h, ∑' p, ‖scaled n h p‖ₑ) ≤ 8 * ENNReal.ofReal θ * (∑' h, B h) * E := by
    refine hSeries'.trans' ?_
    apply ENNReal.tsum_le_tsum
    intro n
    apply ENNReal.tsum_le_tsum
    intro h
    apply ENNReal.tsum_le_tsum
    intro p
    have hVec (l : Fin (n+2)) :
        let d : Fin (n+2) → J := Fin.cases (Sum.inl h) (Sum.inr ∘ p)
        rootedJetWord D L (colors (d l)) (ds (d l))
          (if l = 0 then μ (d l) else referenceUV_restoreCoefficient T (μ (d l))) =
          Fin.cons (α := fun _ => Field D L) (Z h) (Y ∘ p) l := by
      refine Fin.cases ?_ (fun k => ?_) l
      · simp only [Fin.cases_zero, ite_true, Fin.cons_zero]
        rfl
      · simp only [Fin.cases_succ, Fin.succ_ne_zero, ite_false, Fin.cons_succ, Function.comp_apply]
        rfl
    let d : Fin (n+2) → J := Fin.cases (Sum.inl h) (Sum.inr ∘ p)
    let v (l : Fin (n+2)) := rootedJetWord D L (colors (d l)) (ds (d l))
      (if l = 0 then μ (d l) else referenceUV_restoreCoefficient T (μ (d l)))
    have hv : v = Fin.cons (α := fun _ => Field D L) (Z h) (Y ∘ p) := funext hVec
    change ‖scaled n h p‖ₑ ≤ ‖(((n+1).factorial : ℂ)⁻¹ * ζ^((S h).fields/2)) *
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant Cov
        (fun l => splitAlg (substitute (v l)))))‖ₑ
    rw [hv]
  have hC (n : ℕ) : HasSum (fun p : H × (Fin (n+1) → I) => scaled n p.1 p.2)
      (scalarPart (coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D (g : ℂ) L j))
        (substitute O) (substitute (rescaleEven ζ x))))) := by
    have ht := nativeMarkedOrder_hasSum_of_maskedRows_of_even D (g : ℂ) L j (n+1) x hEven Y Z
      hYs hY hZs hS scalarPart hRead
    refine ht.congr_fun fun p => ?_
    have hDiv : rescaleEven ζ (Z p.1) = ζ^((S p.1).fields/2) • Z p.1 := by
      haveI := (S p.1).finite_variation
      unfold Z
      rw [rootedJetWord_rescaleEven, rootedJetWord_complex_smul]
    dsimp only [scaled]
    rw [hDiv, cumulantRead_cons_smul]
    ring
  have hPos (n : ℕ) : ‖scalarPart (coeff (n+1) SLog)‖ₑ ≤ ∑' h, ∑' p, ‖scaled n h p‖ₑ :=
    ((hC n).enorm_le_of_bounded ENNReal.summable.hasSum fun _ => le_rfl).trans_eq ENNReal.tsum_prod'
  exact (ENNReal.tsum_le_tsum hPos).trans (hMass'.trans
    (mul_le_mul' (mul_le_mul' le_rfl hBsum) le_rfl))

/-- The scalar emission bound obtained from the positive-order series
and the zeroth-order reserve. -/
theorem selectedWardUnaryScalar_emission_le_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let ζ := (nativeDivisor D (g : ℂ) j)⁻¹
        ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/2 → ‖ζ‖ ≤ 201/200 →
        ∀ (L : ℝ), 0 < L →
        let T := c/2*L
        ∀ (hT : 0 < T) [Fact (0 < T)] [Fact (0 < R*T)]
          (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        let A := (99/100)*ρ
        let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
        4*Real.sqrt Γ ≤ A → δ ≤ 1 →
        ∀ {I : Type} (f : I → ℕ) (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D (g : ℂ) j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ 1/2 →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D (g : ℂ) L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        ∀ (x : Field D L) (a : ℝ≥0∞), a < ⊤ → parityMap _ x = x →
          RootedWardRepresented D L hT κ ρ j x a →
          ‖scalarPart (read D g L false j 0 0 x)‖ₑ ≤
            ENNReal.ofReal δ * a + 8 * ENNReal.ofReal θ * a * E := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hBound⟩ := selectedWardUnaryScalar_bounds_of_ordinaryRows P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D c R ζ hz hζ L hL T hT _ _ κ ρ hκ hcap hρ A δ hA hδ
    I f hf β dirs hDirs U _ V O Q Y E hsmall hO hW hYs hY x a ha hEven hx
  exact (hBound i g j hz hζ L hL hT κ ρ hκ hcap hρ hA hδ f hf β dirs hDirs U
    hsmall hO hW hYs hY x a ha hEven hx).1

end TiltedIsing.Impl.RG.Weak51.WardMerger
