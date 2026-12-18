-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticOrderSum
public import TiltedIsing.Impl.Reference.SelectedOrdinaryScaledOrders
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import TiltedIsing.Impl.Reference.SelectedCenteredScaledVacuum
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticHistoryPointwise
import Mathlib.Tactic

/-! # The kinetic successor of a weighted native shell input -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private noncomputable def quadraticSlots (m : ℕ) (β : Fin m → Bool × Bool) : Fin 2 → Bool × Bool :=
  if h : m = 2 then h ▸ β else fun _ => (false,false)

private noncomputable def quadraticMeasure (m : ℕ)
    (μ : VectorMeasure ((Fin m ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  if h : m = 2 then h ▸ μ else 0

private theorem quadraticMeasure_finite (m : ℕ)
    (μ : VectorMeasure ((Fin m ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    IsFiniteMeasure (quadraticMeasure m μ).variation := by
  by_cases h : m = 2
  · subst m
    simpa [quadraticMeasure] using (inferInstance : IsFiniteMeasure μ.variation)
  · simp [quadraticMeasure, h]
    infer_instance

private theorem quadraticMeasure_limit (m : ℕ)
    (μ : ℝ → VectorMeasure ((Fin m ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin m ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hμ : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0)) :
    Tendsto (fun L => VectorMeasure.etvDist (quadraticMeasure m (μ L))
      (quadraticMeasure m ν)) atTop (𝓝 0) := by
  by_cases h : m = 2
  · subst m
    simpa [quadraticMeasure] using hμ
  · simp [quadraticMeasure, h, VectorMeasure.etvDist]

private theorem quadraticMeasure_pair (c L T : ℝ) (a : ℂ) (m : ℕ)
    (β : Fin m → Bool × Bool) (μ : VectorMeasure ((Fin m ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (∫ᵛ x, nativeCenteredRetainedRead c L T a (nativeKineticTestTwo c L) 2 (quadraticSlots m β)
      (x ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; quadraticMeasure m μ]) =
    ∫ᵛ x, nativeCenteredRetainedRead c L T a (nativeKineticTestTwo c L) m β
      (x ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  by_cases h : m = 2
  · subst m
    simp [quadraticSlots, quadraticMeasure]
  · simp [quadraticMeasure, h, nativeKineticTestTwo_retainedRead_eq_zero_of_degree_ne _ _ _ _ h]

private theorem quadraticMeasure_mass_le (m : ℕ)
    (μ : VectorMeasure ((Fin m ⊕ Fin 0) → ℝ × ℝ) ℂ) (T r κ : ℝ) [Fact (0 < r*T)]
    (hr : 0 < r) :
    ENNReal.ofReal r * (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i)
      ∂(quadraticMeasure m μ).variation) ≤
    ENNReal.ofReal ((Real.sqrt r)^m) *
      (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂μ.variation) := by
  by_cases h : m = 2
  · subst m
    simp [quadraticMeasure, Real.sq_sqrt hr.le]
  · simp [quadraticMeasure, h]

private theorem kineticTest_two_zero_scalar (c L : ℝ) : nativeKineticTestTwo c L 1 = 0 := by
  have hzero (n : ℤ × ℤ) : nativeSourceProbe c L n 1 1 1 = 0 := by
    rw [nativeSourceProbe_eq_twoPointKernel]
    unfold twoPointKernel
    split
    · rw [pairCoeff, ← Module.Basis.coord_apply,
        show (1 : Alg (irDim c L)) = algebraMap ℂ _ 1 by simp,
        coord_algebraMap_of_nonempty (Finset.insert_nonempty _ _), neg_zero, mul_zero]
    · rfl
  simp [nativeKineticTestTwo, hzero]

private theorem summable_norm_of_enorm_bound {I : Type*} {R : I → ℂ} {E : I → ℝ≥0∞}
    {C : ℝ} (h : ∀ p, ‖R p‖ₑ ≤ ENNReal.ofReal C * E p) (hE : (∑' p, E p) ≠ ⊤) :
    Summable (fun p => ‖R p‖) := by
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  refine ((ENNReal.tsum_le_tsum h).trans_lt ?_).ne
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hE)

private theorem quadraticTupleEnvelope_le {I : Type*} (f : I → ℕ) (e : I → ℝ≥0∞)
    (r θ : ℝ) (hSmall : ENNReal.ofReal θ * (∑' l, e l) ≤ (2 : ℝ≥0∞)⁻¹) :
    let e₀ (l : I) := (2 : ℝ≥0∞)⁻¹ ^ (f l) * e l
    let K (n : ℕ) (p : Fin (n+1) → I) := ∀ k, Finset (Fin (f (p k)))
    let E (n : ℕ) (p : Σ p, K n p) := ENNReal.ofReal r * ENNReal.ofReal θ^n * ∏ k, e₀ (p.1 k)
    (∑' n, ∑' p, E n p) ≤ ENNReal.ofReal r * (2 * ∑' l, e l) := by
  classical
  intro e₀ K E
  have hsize (n : ℕ) (p : Fin (n+1) → I) :
      (Fintype.card (K n p) : ℝ≥0∞) * (∏ k, e₀ (p k)) = ∏ k, e (p k) := by
    simp only [K, Fintype.card_pi, Fintype.card_finset, Fintype.card_fin, Nat.cast_prod,
      Nat.cast_pow, Nat.cast_ofNat, e₀, ← mul_assoc,
      ← Finset.prod_mul_distrib, ← mul_pow]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    simp
  have hEach (n : ℕ) : (∑' p, E n p) =
      ENNReal.ofReal r * ENNReal.ofReal θ^n * (∑' l, e l)^(n+1) := by
    dsimp only [E]
    rw [ENNReal.tsum_sigma']
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_left_comm (↑(Fintype.card (K n _)) : ℝ≥0∞), hsize, ENNReal.tsum_mul_left]
    rw [tsum_pi_product (fun _ : Fin (n+1) => e), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  calc
    (∑' n, ∑' p, E n p) ≤
        ∑' n, (ENNReal.ofReal r * (∑' l, e l)) * (2 : ℝ≥0∞)⁻¹ ^ n := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [hEach, pow_succ' (∑' l, e l)]
      calc
        _ = (ENNReal.ofReal r * (∑' l, e l)) *
            (ENNReal.ofReal θ * (∑' l, e l))^n := by rw [mul_pow]; ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hSmall _)
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_right_comm, mul_assoc]

private theorem hasSum_sigma_of_rowSums {I : Type*} {K : I → Type*}
    [∀ i, Fintype (K i)] (R : (Σ i, K i) → ℂ) (hAbs : Summable (fun p => ‖R p‖))
    {Rrow : I → ℂ} {v : ℂ} (hOrder : HasSum Rrow v)
    (hRow : ∀ i, (∑ k : K i, R ⟨i,k⟩) = Rrow i) :
    HasSum R v := by
  have hFib (i : I) : HasSum (fun k : K i => R ⟨i,k⟩) (Rrow i) := by
    rw [← hRow]
    exact hasSum_fintype fun k : K i => R ⟨i,k⟩
  have hAll : HasSum R (∑' p, R p) := hAbs.of_norm.hasSum
  exact (hAll.sigma hFib).unique hOrder ▸ hAll

private theorem quadraticOrder_hasSum (D : AdaptedInfraredCutoffData) {L r κ : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ)
    (hModes : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    {I : Type*} {K : I → Type*} [∀ i, Fintype (K i)]
    (m : ∀ i, K i → ℕ) (β : ∀ i k, Fin (m i k) → Bool × Bool)
    (μ : ∀ i k, VectorMeasure ((Fin (m i k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (E : (Σ i, K i) → ℝ≥0∞) (hE : (∑' p, E p) ≠ ⊤) (v : ℂ) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let T := t*L
    let a : ℂ := ((Real.sqrt (t^3 * Q.sqrtDisc))⁻¹ : ℝ)
    letI periodPositive : Fact (0 < r*T) := ⟨mul_pos hr (mul_pos (half_pos (packet7Radius_pos D)) hL)⟩
    (∀ p : Σ i, K i, (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun l => r • x l)
      ∂(quadraticMeasure (m p.1 p.2) (μ p.1 p.2)).variation) ≤ E p) →
    HasSum (fun i => (T : ℂ)^2 * ∑ k, ∫ᵛ x,
      nativeCenteredRetainedRead c L T a (nativeKineticTestTwo c L) (m i k) (β i k) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ i k]) v →
    HasSum (fun p : Σ i, K i => (T : ℂ)^2 * ∫ᵛ x,
      nativeCenteredRetainedRead c L T a (nativeKineticTestTwo c L) 2
        (quadraticSlots (m p.1 p.2) (β p.1 p.2)) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; quadraticMeasure (m p.1 p.2) (μ p.1 p.2)]) v := by
  intro c t Q T a hMass hOrder
  let periodPositive : Fact (0 < r*T) := ⟨mul_pos hr (mul_pos (half_pos (packet7Radius_pos D)) hL)⟩
  let R (p : Σ i, K i) := (T : ℂ)^2 * ∫ᵛ x,
    nativeCenteredRetainedRead c L T a (nativeKineticTestTwo c L) 2
      (quadraticSlots (m p.1 p.2) (β p.1 p.2)) (x ∘ Sum.inl)
    ∂[ContinuousLinearMap.mul ℝ ℂ; quadraticMeasure (m p.1 p.2) (μ p.1 p.2)]
  have hBound (p : Σ i, K i) : ‖R p‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc/r) * E p := by
    have hp := selectedOrdinaryQuadraticRetainedRead_enorm_le D hL hModes r κ hr hκ
      (quadraticSlots (m p.1 p.2) (β p.1 p.2)) (quadraticMeasure (m p.1 p.2) (μ p.1 p.2))
    exact hp.trans (mul_le_mul' le_rfl (hMass p))
  have hAbs := summable_norm_of_enorm_bound hBound hE
  apply hasSum_sigma_of_rowSums R hAbs hOrder
  intro p
  simp only [Finset.mul_sum, R, quadraticMeasure_pair]

/-- Given the signed engineering-scale family of the actual incoming
shell, the connected tree estimate supplies the full kinetic series
at the next stop and pays its derivative at the receiving radius. The
same weighted family supplies the current shell vacuum and the absolute
vacuum logarithm from the ultraviolet and earlier-shell guards. -/
theorem selectedOrdinaryKineticSuccessor_of_weightedInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ ρ κ₀ : ℝ, 0 < θ ∧ 1 ≤ ρ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    let r := ((2 : ℝ)^j)⁻¹
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    ∀ {I : Type*} (f : I → ℕ), (∀ l, 0 < f l) → (∀ l, Even (f l)) →
    ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
      (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      [∀ L l, IsFiniteMeasure (U L l).variation] [∀ l, IsFiniteMeasure (V l).variation],
    (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) →
    ∀ (e : I → ℝ≥0∞), (∑' l, e l) ≠ ⊤ →
    ENNReal.ofReal θ * (∑' l, e l) ≤ (2 : ℝ≥0∞)⁻¹ →
    (∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < t*L) := ⟨hT⟩
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos (by positivity) hT⟩
      (∀ l, ENNReal.ofReal (ρ^(f l) * (Real.sqrt r)^(f l) / r^2) *
        (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun k => r • x k) ∂(U L l).variation) ≤ e l) ∧
      ∃ J : Alg (irDim c L),
        nativeReceivingLowModeProjection c L j J =
          nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) ∧
        let Y l := nativeCenteredPairedWord c L (t*L) a (β l) (U L l)
        (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
        (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u J))) →
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0)) →
    (∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D g L j ≠ 0) ∧
    ∃ v : ℂ, Tendsto (fun L => nativeKineticTestTwo c L
      (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g (j+1) L)) atTop (𝓝 v) ∧
      ‖nativeStepRatio D g (j+1)‖ₑ ≤ 2 * (∑' l, e l) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, H⟩ := selectedOrdinaryScaledOrders_of_weightedInput P
  obtain ⟨ΓV, BV, κV, hΓV, hBV, hκV, HV⟩ :=
    selectedCenteredLog_vacuum_summable_of_scaledInputSeries P
  let ρ₀ := max (1 + 4 * Real.sqrt Γ) (4 * Real.sqrt ΓV)
  have hρTree : 1 + 4 * Real.sqrt Γ ≤ ρ₀ := le_max_left _ _
  have hρVac : 4 * Real.sqrt ΓV ≤ ρ₀ := le_max_right _ _
  have hρ : 0 ≤ ρ₀ := (by positivity : 0 ≤ 1 + 4 * Real.sqrt Γ).trans hρTree
  refine ⟨max θ (BV/ΓV), 2*ρ₀, κ₀, hθ.trans_le (le_max_left _ _), ?_, hκ₀, ?_⟩
  · linarith [hρTree, Real.sqrt_nonneg Γ]
  intro i g j D c t Q a r hz κ hκ hk I f hfpos hf β U V _ _ hUV e he hSmall hInput hGuard
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  let reserve (l : I) := (2 : ℝ≥0∞)⁻¹ ^ (f l)
  let e₀ (l : I) := reserve l * e l
  let K (n : ℕ) (p : Fin (n+1) → I) := ∀ k, Finset (Fin (f (p k)))
  let J (n : ℕ) := Σ p, K n p
  have hSmallTree : ENNReal.ofReal θ * (∑' l, e l) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl).trans hSmall
  have hOrders (n : ℕ) := H i g j hz κ hκ hk f hf β U V hUV 1 ρ₀ zero_le_one hρTree e₀ n
  choose m γ μ ν envelope hm hOdd hμ hν hEnv hOrder using hOrders
  let mass (n : ℕ) (p : Fin (n+1) → I) := ENNReal.ofReal r * ENNReal.ofReal θ^n * ∏ k, e₀ (p k)
  let E (n : ℕ) (p : J n) := mass n p.1
  let μ₂ (L : ℝ) (n : ℕ) (p : J n) := quadraticMeasure (m n p.1 p.2) (μ n L p.1 p.2)
  let ν₂ (n : ℕ) (p : J n) := quadraticMeasure (m n p.1 p.2) (ν n p.1 p.2)
  let finiteTorus (L : ℝ) (n : ℕ) (p : J n) : IsFiniteMeasure (μ₂ L n p).variation := by
    letI := hμ n L p.1 p.2
    exact quadraticMeasure_finite _ _
  let finitePlane (n : ℕ) (p : J n) : IsFiniteMeasure (ν₂ n p).variation := by
    letI := (hν n p.1 p.2).1
    exact quadraticMeasure_finite _ _
  have hEtotal : (∑' n, ∑' p, E n p) ≤ ENNReal.ofReal r * (2 * ∑' l, e l) :=
    quadraticTupleEnvelope_le f e r θ hSmallTree
  have hEfin : (∑' n, ∑' p, E n p) ≠ ⊤ :=
    (hEtotal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr he)))).ne
  letI torusFinite : ∀ L n p, IsFiniteMeasure (μ₂ L n p).variation := finiteTorus
  letI planeFinite : ∀ n p, IsFiniteMeasure (ν₂ n p).variation := finitePlane
  have hConn := selectedNativeKineticSuccessor_of_weightedQuadraticOrders D g j r κ hr hκ
    (fun n p => quadraticSlots (m n p.1 p.2) (γ n p.1 p.2)) μ₂ ν₂
    (fun n p => quadraticMeasure_limit _ _ _ (hν n p.1 p.2).2) E hEfin
  have hReady : ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < t*L) := ⟨hT⟩
      0 < L ∧ ‖adaptedMode L (0,0)‖ ≤ c*r ∧
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      (∀ l, ENNReal.ofReal (ρ₀^(f l) * (Real.sqrt r)^(f l) / r^2) *
        (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun k => r • x k) ∂(U L l).variation) ≤ e₀ l) ∧
      ∃ B : Alg (irDim c L),
        nativeReceivingLowModeProjection c L j B =
          nativeReceivingLowModeProjection c L j (nativeCenteredPositionInput D g L j) ∧
        let Y l := nativeCenteredPairedWord c L (t*L) a (β l) (U L l)
        (∀ u, Summable (fun l => ‖(basis _).coord u (Y l)‖)) ∧
        (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u B)) := by as_aux_lemma =>
    filter_upwards [hInput, eventually_gt_atTop (0 : ℝ), eventually_selectedProbe_in_lowShell D j]
      with L hL hPos hMesh hT
    obtain ⟨hWeighted, hB⟩ := hL hT
    refine ⟨hPos, (norm_le_planeNorm _).trans (by simpa only [div_eq_mul_inv] using hMesh), ?_, hB⟩
    intro l
    apply le_of_eq_of_le _ (mul_le_mul' (a := reserve l) le_rfl (hWeighted l))
    rw [← mul_assoc (reserve l)]
    congr 1
    dsimp only [reserve]
    have hHalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hHalf, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    symm
    calc
      _ = ((2 : ℝ)⁻¹^f l * 2^f l) * (ρ₀^f l * (Real.sqrt r)^(f l) / r^2) := by
        ring
      _ = _ := by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
  have hM : ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      ∀ n p, (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun l => r • x l)
        ∂(μ₂ L n p).variation) ≤ E n p := by as_aux_lemma =>
    filter_upwards [hReady] with L hL hT n p
    obtain ⟨hPos, hMesh, hWeighted, _⟩ := hL hT
    letI : Fact (0 < t*L) := ⟨hT⟩
    letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
    have hb := ((hOrder n L hPos hMesh hWeighted).2.1 p.1)
    simp only [one_pow, one_mul] at hb
    have hm := (quadraticMeasure_mass_le (m n p.1 p.2) (μ n L p.1 p.2) (t*L) r κ hr).trans
      ((Finset.single_le_sum (f := fun k => ENNReal.ofReal ((Real.sqrt r)^(m n p.1 k)) *
        (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun l => r • x l)
          ∂(μ n L p.1 k).variation)) (fun _ _ => zero_le) (Finset.mem_univ p.2)).trans hb)
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top).mp ((hm).trans_eq ?_)
    dsimp only [E, mass]
    rw [← mul_assoc (ENNReal.ofReal r), ← mul_assoc (ENNReal.ofReal r),
      ← ENNReal.ofReal_mul hr.le, ← pow_two]
  have hVacuum : ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D g L j ≠ 0 ∧
      Summable (fun n => ‖scalarPart (nativeCenteredLogCoefficient D g 1 L j 0 0 n)‖) := by
    as_aux_lemma =>
      filter_upwards [hGuard, hReady, eventually_gt_atTop (0 : ℝ),
        eventually_selectedProbe_in_lowShell D j] with L hG hL hPos hMesh
      have hT := mul_pos ht hPos
      let periodPositive : Fact (0 < t*L) := ⟨hT⟩
      let scaledPeriodPositive : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      obtain ⟨_, _, hWeighted, B, hMask, hcoord, hsum⟩ := hL hT
      let M := ∑' l, ENNReal.ofReal (ρ₀^(f l)) *
        (ENNReal.ofReal (r^(f l/2) / r^2) * (U L l).variation Set.univ)
      have hM' : M ≤ ∑' l, e l := by
        apply ENNReal.tsum_le_tsum
        intro l
        have hPower : (Real.sqrt r)^(f l) = r^(f l/2) := by
          obtain ⟨k, hk⟩ := hf l
          rw [hk, ← two_mul, pow_mul, Real.sq_sqrt hr.le, Nat.mul_div_cancel_left _ (by decide)]
        have hVar : (U L l).variation Set.univ ≤
            ∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ
              (fun k => r • x k) ∂(U L l).variation := by
          rw [← lintegral_one]
          let positions : Nonempty (Fin (f l) ⊕ Fin 0) := ⟨.inl ⟨0,hfpos l⟩⟩
          exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le _ κ hκ _
        calc
          _ ≤ ENNReal.ofReal (ρ₀^(f l) * (Real.sqrt r)^(f l) / r^2) *
              (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ
                (fun k => r • x k) ∂(U L l).variation) := by
            rw [mul_div_assoc, ENNReal.ofReal_mul (pow_nonneg hρ _), hPower,
              mul_assoc (ENNReal.ofReal (ρ₀^(f l)))]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hVar)
          _ ≤ e₀ l := hWeighted l
          _ ≤ e l := mul_le_of_le_one_left' (pow_le_one₀ (by simp) (by norm_num))
      have hSmallV : ENNReal.ofReal (BV/ΓV) * M ≤ (2 : ℝ≥0∞)⁻¹ :=
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hM').trans hSmall
      have hV := HV i g 1 hPos j 0 0 hz hMesh (by simp) hG.1 hG.2 f hf β (U L)
        ρ₀ hρVac (hM'.trans_lt (lt_top_iff_ne_top.mpr he)) hSmallV B hMask hcoord hsum
      exact ⟨(congrArg scalarPart (nativeCenteredOrdinaryWeight_zero D g 1 L j 0)).symm.trans_ne hV.2.2,
        hV.2.1⟩
  refine ⟨hVacuum.mono fun _ h => h.1, ?_⟩
  obtain ⟨v, hv, hratio⟩ := hConn hM (by as_aux_lemma =>
    filter_upwards [hGuard, hVacuum, hReady, hM, eventually_nativeKineticModes D, eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop ((2*Real.pi/c)*2^j)] with L hG hVac hL hMass hModes hPos hSize
    refine ⟨hG.1, hG.2, hVac.2, fun n => ?_⟩
    have hT := mul_pos ht hPos
    letI : Fact (0 < t*L) := ⟨hT⟩
    obtain ⟨_, hMesh, hWeighted, B, hMask, hcoord, hsum⟩ := hL hT
    have hLow (Y : Alg (irDim c L)) :
        nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j Y) =
          nativeKineticTestTwo c L Y := by
      apply nativeKineticTestTwo_lowModeProjection
      intro m hm
      obtain ⟨hm', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c (packet7Radius_pos D)
        hPos j hSize m (by simpa only [Finset.insert_comm] using hm)
      exact ⟨hm', h 1⟩
    have hs := (hOrder n L hPos hMesh hWeighted).2.2 B hMask hcoord hsum
      (nativeKineticTestTwo c L) (kineticTest_two_zero_scalar c L) hLow
      (fun k γ y z => by
        have h := nativeKineticTestTwo_retainedRead_translate D hPos hModes k γ y z
        simpa only [Complex.ofReal_inv] using h)
    have hFiniteRow : (∑' p, E n p) ≠ ⊤ :=
      ((ENNReal.le_tsum (f := fun n => ∑' p, E n p) n).trans_lt
        (lt_top_iff_ne_top.mpr hEfin)).ne
    simp only [nativeCenteredLogCoefficient, zero_mul, add_zero, mul_one]
    simp only [← Complex.ofReal_inv] at hs
    exact quadraticOrder_hasSum D hPos hr hκ hModes
      (m n) (γ n) (μ n L) (E n) hFiniteRow _ (hMass hT n) hs)
  refine ⟨v, hv, hratio.trans (le_trans (mul_le_mul' le_rfl hEtotal) ?_)⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one,
    one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
