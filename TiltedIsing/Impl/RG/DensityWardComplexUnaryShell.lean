-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexRootedRead
public import TiltedIsing.Impl.RG.WardRootedUnaryScalar
public import TiltedIsing.Impl.RG.WardScalarCumulantSeries
public import TiltedIsing.Impl.RG.WardUnaryShellReserve
public import TiltedIsing.Impl.RG.WardRootedMask
public import TiltedIsing.Impl.RG.WardReceivingContractionMask
public import TiltedIsing.Impl.RG.WardInteractionFromRows
import all TiltedIsing.Impl.RG.WardUnaryScalarResummation
import all TiltedIsing.Impl.Reference.ReceivingSeries
import Mathlib.Tactic
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import all TiltedIsing.Impl.Reference.PositionSourceLogReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.RG.WardNativeSelfContraction
import all TiltedIsing.Impl.RG.WardRootedUnaryMass
import TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.RG.WardRootedShellAssembly
import TiltedIsing.Impl.Reference.NativeColumnCarry

public section

open MeasureTheory PowerSeries
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock

/-- Summability of the scalar coefficients suffices to read the actual
unary shell emission. The moment resummation takes place after the
augmentation, on the same native receiving vacuum. -/
theorem complexWardUnaryScalar_hasSum_coeff_of_scalarSummable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) (z : Field D L)
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ z)
    let F := partialWick (nativeReceivingCovariance D g L j)
    let b (r : ℕ) := scalarPart (coeff r (markedStepLogSeries F X J))
    scalarPart X = 0 → Summable (fun r => ‖b r‖) →
      HasSum b (scalarPart (complexWardRead D g L false j 0 0 z)) := by
  intro c P X J F b hX hs
  have h₀ : scalarPart (F (expTrunc X)) ≠ 0 := hW
  have hRead :
      scalarPart (complexWardRead D g L false j 0 0 z) =
        scalarPart (F (expTrunc X * J)) / scalarPart (F (expTrunc X)) := by
    let W := packet7C3WardAbsorbedWeight D g L j (0,0,z)
    change scalarPart W.mixedLog = _
    have hOrd : W.ordinary = F (expTrunc X) := rfl
    have hLeft : W.left = 0 := by
      change F (expTrunc X * substitute (rescaleEven (nativeDivisor D g j)⁻¹ 0)) = 0
      simp only [map_zero, mul_zero]
    have hMixed : W.mixed = F (expTrunc X * J) := by
      change F (expTrunc X * (J + substitute (rescaleEven (nativeDivisor D g j)⁻¹ 0) *
        substitute (rescaleEven (nativeDivisor D g j)⁻¹ 0))) = _
      simp only [map_zero, zero_mul, add_zero]
    have hWN : scalarPart W.ordinary ≠ 0 := hOrd.symm ▸ h₀
    rw [W.scalarPart_mixedLog hWN, hOrd, hLeft, hMixed, map_zero, zero_div, zero_mul, sub_zero]
  rw [hRead]
  exact markedStepLog_scalar_hasSum_of_scalarSummable F
    (partialWick_one (nativeReceivingCovariance D g L j)) hX J h₀ hs

/-- The actual unary scalar emission pays the proved zeroth-order Gram
reserve and the total positive ordinary-order scalar budget. Only the
scalar coefficient series enters this estimate. -/
theorem complexWardUnaryScalar_emission_le_of_positiveOrders
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (hT : 0 < (packet7InitialRadius D/2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x : Field D L) (a b : ℝ≥0∞) (ha : a < ⊤) (hb : b < ⊤)
    (hx : RootedWardRepresented D L hT κ ρ j x a)
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let ζ := (nativeDivisor D g j)⁻¹
    let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
    let S := markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j)) X
      (substitute (rescaleEven ζ x))
    scalarPart X = 0 → δ ≤ 1 →
    (∑' r : ℕ, ‖scalarPart (coeff (r+1) S)‖ₑ) ≤ b →
    ‖scalarPart (complexWardRead D g L false j 0 0 x)‖ₑ ≤ ENNReal.ofReal δ * a + b := by
  intro c P X ζ δ S hX hδ hPos
  let F (r : ℕ) := scalarPart (coeff r S)
  have h₀ : ‖F 0‖ₑ ≤ ENNReal.ofReal δ * a :=
    wardUnaryScalar_zeroOrder_mass_le_of_rootedRepresentation D g j hL hz hT κ ρ hκ hρ x a hx hδ X
  have hSum : (∑' r, ‖F r‖ₑ) ≤ ENNReal.ofReal δ * a + b := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    exact add_le_add h₀ hPos
  have hFin : (∑' r, ‖F r‖ₑ) < ⊤ :=
    hSum.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha, hb⟩)
  have hSumm : Summable (fun r => ‖F r‖) := (Summable.of_enorm hFin.ne).norm
  have hRead : HasSum F (scalarPart (complexWardRead D g L false j 0 0 x)) :=
    complexWardUnaryScalar_hasSum_coeff_of_scalarSummable D g L j x hW hX hSumm
  exact (hRead.enorm_le_of_bounded ENNReal.summable.hasSum fun _ => le_rfl).trans hSum

/-- The scalar emission estimate on a native receiving shell from its
ordinary row representation and ordinary activity. The constant is the
zeroth-order Gram reserve plus the positive-order activity gain. -/
theorem selectedWardComplexUnaryScalar_bounds_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let ζ := (nativeDivisor D g j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖ζ‖ ≤ 201/200 →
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
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ 1/2 →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D g L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        ∀ (x : Field D L) (a : ℝ≥0∞), a < ⊤ → parityMap _ x = x →
          RootedWardRepresented D L hT κ ρ j x a →
          let SLog := markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
            (substitute O) (substitute (rescaleEven ζ x))
          (‖scalarPart (complexWardRead D g L false j 0 0 x)‖ₑ ≤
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
    ⟨complexWardUnaryScalar_emission_le_of_positiveOrders D g L j hL hz hT κ ρ hκ hρ x a price ha hp hx hW hO hδ hPos,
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
  let Cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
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
      (scalarPart (coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
        (substitute O) (substitute (rescaleEven ζ x))))) := by
    have ht := nativeMarkedOrder_hasSum_of_maskedRows_of_even D g L j (n+1) x hEven Y Z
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
theorem selectedWardComplexUnaryScalar_emission_le_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let ζ := (nativeDivisor D g j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖ζ‖ ≤ 201/200 →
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
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ 1/2 →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D g L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        ∀ (x : Field D L) (a : ℝ≥0∞), a < ⊤ → parityMap _ x = x →
          RootedWardRepresented D L hT κ ρ j x a →
          ‖scalarPart (complexWardRead D g L false j 0 0 x)‖ₑ ≤
            ENNReal.ofReal δ * a + 8 * ENNReal.ofReal θ * a * E := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hBound⟩ := selectedWardComplexUnaryScalar_bounds_of_ordinaryRows P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D c R ζ hz hζ L hL T hT _ _ κ ρ hκ hcap hρ A δ hA hδ
    I f hf β dirs hDirs U _ V O Q Y E hsmall hO hW hYs hY x a ha hEven hx
  exact (hBound i g j hz hζ L hL hT κ ρ hκ hcap hρ hA hδ f hf β dirs hDirs U
    hsmall hO hW hYs hY x a ha hEven hx).1

/-- The unary contraction and scalar rows give the one-source clause
once the positive-degree interaction rows fit their activity budget.
Parity is used on the incoming receiving mask. -/
theorem selectedWardComplexUnaryShell_of_ordinaryRows_and_interaction
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/201 →
        ∀ (L : ℝ), 0 < L → let T := c/2*L
        ∀ (hT : 0 < T) [Fact (0 < T)] [Fact (0 < R*T)]
          (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        let A := (99/100)*ρ
        ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        Γ ≤ (A/4)^2 → 16*Γ/A^2 ≤ 1/100 →
        (16*(384/Real.pi^2))*(201/200)/ρ^2 ≤ 1/100 →
        ∀ {I : Type} (f : I → ℕ) (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ ENNReal.ofReal (1/800) →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D g L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        let B := RootedWardRepresented D L hT κ ρ
        (∀ x a, a < ⊤ → parityMap _ x = x → B j x a →
          B (j+1) (nativeInteractionInsertion D g L j x) (ENNReal.ofReal (1/100)*a)) →
        ∀ x a, a < ⊤ → B j x a →
          ∃ b c, B (j+1) (nativeSelfContraction D g L j x) b ∧
            B (j+1) (nativeInteractionInsertion D g L j x) c ∧
            ENNReal.ofReal (2/3)*a + (b+c) ≤ ENNReal.ofReal q*a ∧
            ‖scalarPart (complexWardRead D g L false j 0 0 x)‖ₑ + ENNReal.ofReal q*a ≤ a := by
  obtain ⟨θ, Γs, κs, hθ, hΓs, hκs, hScalar⟩ := selectedWardComplexUnaryScalar_emission_le_of_ordinaryRows P
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := selectedRootedSelfContraction_of_finiteMass P
  refine ⟨θ, max Γs Γu, min κs κu, hθ, hΓs.trans (le_max_left _ _), lt_min hκs hκu, ?_⟩
  intro i g j D c R hz L hL T hT _ _ κ ρ hκ hcap hρ A hRes hGram hPrice hScalarPrice
    I f hf β dirs hDirs U _ V O Q Y E hE hO hW hYs hY B hInteraction x a ha hx
  let ζ := (nativeDivisor D g j)⁻¹
  let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
  have hζ : ‖ζ‖ ≤ 201/200 := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hδ : δ ≤ 1/100 := by
    refine le_trans ?_ hScalarPrice
    unfold δ
    gcongr
  have hb : B (j+1) (nativeSelfContraction D g L j x) (ENNReal.ofReal (1/100)*a) := by
    have h := hUnary i g j hz L hL hT κ hκ (hcap.trans (min_le_right _ _)) ρ hρ
      ((le_max_right Γs Γu).trans hGram) x a ha hx
    exact RootedWardRepresented.mono h (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_trans (by gcongr; exact le_max_right Γs Γu)
      hPrice)) le_rfl)
  have hQ (y : Field D L) : Q (Q y) = Q y := receivingMask_idempotent c L j y
  obtain ⟨hxQ, hEven⟩ := rootedWardRepresented_mask_even D L hT κ ρ j x a hx
  have hSc : ‖scalarPart (complexWardRead D g L false j 0 0 x)‖ₑ ≤ ENNReal.ofReal (2/100)*a := by
    have hReserve : 4*Real.sqrt Γs ≤ A := by
      have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γs Γu)) (by norm_num : (0 : ℝ) ≤ 4)
      exact h.trans ((le_add_of_nonneg_left (by positivity)).trans hRes)
    have hSmall : ENNReal.ofReal (1/800 : ℝ) ≤ (1/2 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hS := hScalar i g j (hz.trans (by norm_num)) hζ L hL hT κ ρ hκ
      (hcap.trans (min_le_left _ _)) hρ hReserve (hδ.trans (by norm_num))
      f hf β dirs hDirs U (hE.trans hSmall) hO hW hYs hY (Q x) a ha hEven hxQ
    rw [complexWardRead_scalar_eq_of_receivingMask D g L false j 0 0 x 0 0 (Q x) rfl rfl (hQ _).symm]
    refine hS.trans ?_
    have hActivity : 8 * ENNReal.ofReal θ * a * E ≤ ENNReal.ofReal (1/100)*a := by
      calc
        _ = (8 * (ENNReal.ofReal θ * E)) * a := by ac_rfl
        _ ≤ (8 * ENNReal.ofReal (1/800)) * a :=
          mul_le_mul' (mul_le_mul' le_rfl hE) le_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
    rw [show (2/100 : ℝ) = 1/100+1/100 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num), add_mul]
    exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hδ) le_rfl) hActivity
  have hc : B (j+1) (nativeInteractionInsertion D g L j x) (ENNReal.ofReal (1/100)*a) := by
    have hcQ := hInteraction (Q x) a ha hEven hxQ
    exact rootedWardRepresented_congr_mask D L hT κ ρ (j+1) _ _ _ hcQ
      (scalarPart_gmt20NativeLogInsertion _ _)
      ((receivingContractions_eq_of_mask D g L j x (Q x) (hQ _).symm).2.symm)
  exact ⟨_, _, hb, hc, wardUnaryShell_budget_le a _ _ _ le_rfl le_rfl hSc⟩

/-- The finite-budget one-source clause follows from the actual
ordinary row representation at the selected shell, with one common
activity threshold for the scalar and positive-degree terms. -/
theorem selectedWardComplexUnaryShell_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/201 →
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
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ ENNReal.ofReal (1/800) →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D g L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        let B := RootedWardRepresented D L hT κ ρ
        ∀ x a, a < ⊤ → B j x a →
          ∃ b c, B (j+1) (nativeSelfContraction D g L j x) b ∧
            B (j+1) (nativeInteractionInsertion D g L j x) c ∧
            ENNReal.ofReal (2/3)*a + (b+c) ≤ ENNReal.ofReal q*a ∧
            ‖scalarPart (complexWardRead D g L false j 0 0 x)‖ₑ + ENNReal.ofReal q*a ≤ a := by
  classical
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hContract⟩ :=
    selectedWardComplexUnaryShell_of_ordinaryRows_and_interaction P
  obtain ⟨θs, Γs, κs, hθs, hΓs, hκs, hSc⟩ := selectedWardComplexUnaryScalar_bounds_of_ordinaryRows P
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
  let ζ := (nativeDivisor D g j)⁻¹
  let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
  have hz' : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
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
    have h := hInt i g j hz' hζ L hL hT κ ρ hκ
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
