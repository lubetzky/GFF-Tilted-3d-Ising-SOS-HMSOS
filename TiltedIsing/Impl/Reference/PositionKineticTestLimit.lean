-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionRowContactLimit
public import TiltedIsing.Impl.Reference.PositionKineticBranchSum
public import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
import Mathlib.Tactic

/-! # The period limit of the second kinetic test and the next scalar ratio

The second kinetic test of the native potential at depth `j+1` splits, at
every large period, into a branch error of order `1/T` and `sqrtDisc * I`
times the raw kinetic contact series of the incoming torus words
(`selectedPositionOrdinaryKineticTest_eq_branchError_add_contacts`). The
branch error vanishes in the limit, the contact series of the torus words
differs from that of the plane words by a quantity controlled by the
comparison price (`selectedPositionUndividedRows_kineticContact_difference_le`),
and the contact series of the plane words converges to its plane value
(`selectedPositionUndividedRows_kineticContact_tendsto`). Hence the kinetic
test converges to `sqrtDisc * I * κ_P`, and since the native scalar ratio is
`-(lim kinetic test)/sqrtDisc` by definition, the ratio at depth `j+1` is
`-I κ_P`, with the size bound of the contact series. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- **The native scalar ratio is read from the limit of the kinetic test.**
If the second kinetic test of the native potential at depth `j+1` converges
to `h`, then the native step ratio at depth `j+1` is `-h / sqrtDisc`. -/
theorem nativeStepRatio_succ_eq_of_tendsto (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {h : ℂ}
    (hT : Tendsto (fun L => nativeKineticTestTwo (packet7InitialRadius D) L
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian g (j+1) L)) atTop (𝓝 h)) :
    nativeStepRatio D g (j+1) = -h / ((packet7C3Parameters D).sqrtDisc : ℂ) := by
  simp only [nativeKineticTestTwo_eq_grad] at hT
  simp only [nativeStepRatio, scalarRatio, limitLocalValues]
  rw [hT.limUnder_eq]

/-- The averaged raw kinetic contact series of the undivided ordinary rows at
a positive period, extended by zero to the nonpositive periods. -/
@[expose] noncomputable def nativePositionKineticContactSeries {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (Y : NativePositionWords labels) (L : ℝ) : ℂ :=
  if hL : 0 < L then
    haveI : Fact (0 < packet7InitialRadius D / 2 * L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    haveI : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L)) :=
      ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    ∑' x : Σ r, NativePositionShellTuple I 0 r, ((x.1+1 : ℕ) : ℂ)⁻¹ *
      ∑ k, nativePositionUndividedRowKineticContact labels D g j L Y x.2 k
  else 0

/-- The plane value of the averaged raw kinetic contact series. -/
@[expose] noncomputable def nativePositionKineticContactSeriesP {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (Y : NativePositionWords labels) : ℂ :=
  ∑' x : Σ r, NativePositionShellTuple I 0 r, ((x.1+1 : ℕ) : ℂ)⁻¹ *
    ∑ k, nativePositionUndividedRowKineticContactP labels D g j Y x.2 k

private theorem ennreal_one_div_eight : (1/8 : ℝ≥0∞) = ENNReal.ofReal (1/8) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

private theorem ennreal_one_div_two : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- Bookkeeping of the activity guards: with `θ M ≤ 1/8`, `θ δ = 1/8`, `E ≤ M + δ`
and `E' ≤ M`, all three guards `θ E ≤ 1/2`, `θ (E + E') ≤ 1/2`, `θ M ≤ 1/2` hold
at every `θ' ≤ θ`. -/
private theorem activity_guards {θ θ' : ℝ} (hθ' : θ' ≤ θ) {M δ E E' : ℝ≥0∞}
    (hM : ENNReal.ofReal θ * M ≤ 1/8) (hδ : ENNReal.ofReal θ * δ = 1/8) (hE : E ≤ M + δ)
    (hE' : E' ≤ M) :
    ENNReal.ofReal θ' * E ≤ 1/2 ∧ ENNReal.ofReal θ' * (E + E') ≤ 1/2 ∧
      ENNReal.ofReal θ' * M ≤ 1/2 := by
  have h1 : ENNReal.ofReal θ' ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal hθ'
  have h38 : (1/8 : ℝ≥0∞) + 1/8 + 1/8 ≤ 1/2 := by
    rw [ennreal_one_div_eight, ennreal_one_div_two, ← ENNReal.ofReal_add (by norm_num)
      (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hA : ENNReal.ofReal θ' * (E + E') ≤ 1/8 + 1/8 + 1/8 := by
    calc
      _ ≤ ENNReal.ofReal θ * ((M + δ) + M) := by gcongr
      _ = ENNReal.ofReal θ * M + ENNReal.ofReal θ * δ + ENNReal.ofReal θ * M := by ring
      _ ≤ 1/8 + 1/8 + 1/8 := by rw [hδ]; gcongr
  refine ⟨?_, hA.trans h38, ?_⟩
  · calc
      _ ≤ ENNReal.ofReal θ' * (E + E') := by gcongr; exact le_self_add
      _ ≤ _ := hA.trans h38
  · calc
      _ ≤ ENNReal.ofReal θ * M := by gcongr
      _ ≤ 1/8 + 1/8 + 1/8 := hM.trans (by rw [add_assoc]; exact le_self_add)
      _ ≤ _ := h38

private theorem nativeJetFamilyMassAt_eq_of_fact {I : Type*} {m : ℕ} (f : I → ℕ)
    (T κ A R : ℝ) [h : Fact (0 < R*T)] (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMassAt f T κ A R R dirs U = nativeJetFamilyMass f T κ A R R dirs U := by
  unfold nativeJetFamilyMassAt
  simp only [h.out, ↓reduceDIte]

/-- **Smallness of the next ratio from the contact bound.** A complex number
bounded by `72/a² · (N M + 8 θ M²)` has norm at most `η` once
`M ≤ min 1 (a² η/(72 (N + 8 θ + 1)))`. -/
theorem norm_le_of_contactBound {z : ℂ} {a N θ η : ℝ} (ha : 0 < a) (hN : 0 ≤ N)
    (hθ : 0 ≤ θ) (hη : 0 < η) {M : ℝ≥0∞}
    (hM : M ≤ ENNReal.ofReal (min 1 (a^2 * η / (72 * (N + 8 * θ + 1)))))
    (hz : ‖z‖ₑ ≤ 72 * ENNReal.ofReal ((a^2)⁻¹) *
      (ENNReal.ofReal N * M + 8 * ENNReal.ofReal θ * M * M)) :
    ‖z‖ ≤ η := by
  set m := min 1 (a^2 * η / (72 * (N + 8 * θ + 1))) with hmdef
  have hS : 0 < N + 8 * θ + 1 := by linarith
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m ≤ a^2 * η / (72 * (N + 8 * θ + 1)) := min_le_right _ _
  have h8θ : 0 ≤ 8 * θ := by positivity
  have hX0 : 0 ≤ N * m + 8 * θ * m * m :=
    add_nonneg (mul_nonneg hN hm0) (mul_nonneg (mul_nonneg h8θ hm0) hm0)
  have hz' : ‖z‖ₑ ≤ ENNReal.ofReal (72 * (a^2)⁻¹ * (N * m + 8 * θ * m * m)) := by
    refine hz.trans ?_
    rw [ENNReal.ofReal_mul (p := 72 * (a^2)⁻¹) (by positivity),
      ENNReal.ofReal_mul (p := 72) (by norm_num),
      ENNReal.ofReal_add (mul_nonneg hN hm0) (mul_nonneg (mul_nonneg h8θ hm0) hm0),
      ENNReal.ofReal_mul (p := N) hN, ENNReal.ofReal_mul (p := 8 * θ * m) (mul_nonneg h8θ hm0),
      ENNReal.ofReal_mul (p := 8 * θ) h8θ, ENNReal.ofReal_mul (p := 8) (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    gcongr
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz'
  refine hz'.trans ?_
  have hlin : N * m + 8 * θ * m * m ≤ (N + 8 * θ + 1) * m := by
    have : 8 * θ * m * m ≤ 8 * θ * m := mul_le_of_le_one_right (mul_nonneg h8θ hm0) hm1
    nlinarith
  calc
    72 * (a^2)⁻¹ * (N * m + 8 * θ * m * m) ≤ 72 * (a^2)⁻¹ * ((N + 8 * θ + 1) *
        (a^2 * η / (72 * (N + 8 * θ + 1)))) := by
      gcongr
      exact hlin.trans (mul_le_mul_of_nonneg_left hm2 hS.le)
    _ = η := by field_simp

/-- **The second kinetic test converges, and the next scalar ratio is `-I κ_P`.**
On the selected chart, let `U_L` be incoming ordinary torus words at depth `j`
satisfying, for all large periods, the hypotheses of the branch-contact split
(finite torus Steiner masses, nonvanishing UV weights and receiving vacua,
summable log coefficients, and the receiving-mask readout identity), and let
`P` be plane words with finite plane mass `M` at the price weight, with
`θ M ≤ 1/8`, such that the comparison price of `U_L - P` at the price weight
tends to zero. Then the second kinetic test of the native potential at depth
`j+1` converges to `sqrtDisc · I · κ_P`, where `κ_P` is the plane raw kinetic
contact series of `P`; the native step ratio at depth `j+1` equals `-I κ_P`;
`‖κ_P‖ ≤ 72/a² · (N M + 8 θ M²)` with `a = ρ √(1/2)`; and the ratio at depth `j+1`
has norm at most any `η > 0` once `M ≤ min 1 (a² η/(72 (N + 8 θ + 1)))` (for instance
`η = 1/100`, the disc of `Packet7R1DepthLocalState`). -/
theorem selectedPositionOrdinaryKineticTest_tendsto_of_comparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c / 2) * L
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val)) →
      ∀ (U : ℝ → NativePositionWords labels) [∀ L n l, IsFiniteMeasure (U L n l).variation]
        (Pw : NativePositionWords labels) [∀ n l, IsFiniteMeasure (Pw n l).variation]
        (ρ A : ℝ), 0 < ρ → 0 < A →
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A → ρ * Real.sqrt (1/2) + A/4 ≤ A →
      Γ ≤ (A/4)^2 →
      let M := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (Pw 0)
      M ≠ ⊤ → ENNReal.ofReal θ * M ≤ 1/8 →
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ A R R
        (labels.directions 0) (U L 0 - Pw 0)) atTop (𝓝 0) →
      (∀ᶠ L in atTop, ∀ [Fact (0 < T L)] [Fact (0 < R * T L)],
        (∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R * T L) κ (fun k => R • y k)
          ∂(U L n l).variation) < ⊤) ∧
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
          packet7Gaussian g L N) ≠ 0) ∧
        (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute (gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L))) n)‖) ∧
        (∀ v, Summable fun l : I 0 => ‖(basis (irDim c L)).coord v
          (nativeReceivingLowModeProjection c L j (nativeSuccessorPairedJetWord c L (T L)
            ((Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹) (labels.colors 0 l)
            (labels.directions 0 l) (U L 0 l)))‖) ∧
        (∀ v, HasSum (fun l : I 0 => (basis (irDim c L)).coord v
          (nativeReceivingLowModeProjection c L j (nativeSuccessorPairedJetWord c L (T L)
            ((Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹) (labels.colors 0 l)
            (labels.directions 0 l) (U L 0 l))))
          ((basis (irDim c L)).coord v (nativeReceivingLowModeProjection c L j
            (gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)))))) →
      let κP := nativePositionKineticContactSeriesP labels D g j Pw
      Tendsto (fun L => nativeKineticTestTwo c L (V (j+1) L)) atTop
          (𝓝 ((Q.sqrtDisc : ℂ) * (Complex.I * κP))) ∧
        nativeStepRatio D g (j+1) = -(Complex.I * κP) ∧
        ‖κP‖ₑ ≤ 72 * ENNReal.ofReal (((ρ * Real.sqrt (1/2))^2)⁻¹) *
          (ENNReal.ofReal N * M + 8 * ENNReal.ofReal θ * M * M) ∧
        ∀ η : ℝ, 0 < η →
          M ≤ ENNReal.ofReal (min 1 ((ρ * Real.sqrt (1/2))^2 * η / (72 * (N + 8 * θ + 1)))) →
          ‖nativeStepRatio D g (j+1)‖ ≤ η := by
  classical
  obtain ⟨θ1, Γ1, N1, κ1, hθ1, hΓ1, hN1, hκ1, H19⟩ :=
    selectedPositionOrdinaryKineticTest_eq_branchError_add_contacts P
  obtain ⟨θ2, Γ2, N2, κ2, hθ2, hΓ2, hN2, hκ2, H21⟩ :=
    selectedPositionUndividedRows_kineticContact_difference_le P
  obtain ⟨θ3, Γ3, κ3, hθ3, hΓ3, hκ3, H24⟩ := selectedPositionUndividedRows_kineticContact_tendsto.{0} P
  refine ⟨max θ1 (max θ2 θ3), max Γ1 (max Γ2 Γ3), N1, min κ1 (min κ2 κ3),
    lt_max_of_lt_left hθ1, hΓ1.trans (le_max_left _ _), hN1,
    lt_min hκ1 (lt_min hκ2 hκ3), ?_⟩
  intro i g j D R c T Q V hz κ hκ hcap I labels hDirs hSlots U _ Pw _ ρ A hρ hA hRes4 hRes
    hGram M hMtop hMsmall hCmp hEv κP
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hc2 : 0 < c / 2 := packet7InitialRadius_half_pos D
  have hθ : 0 < max θ1 (max θ2 θ3) := lt_max_of_lt_left hθ1
  have hθ1le : θ1 ≤ max θ1 (max θ2 θ3) := le_max_left _ _
  have hθ2le : θ2 ≤ max θ1 (max θ2 θ3) := (le_max_left _ _).trans (le_max_right _ _)
  have hθ3le : θ3 ≤ max θ1 (max θ2 θ3) := (le_max_right _ _).trans (le_max_right _ _)
  have hΓ1le : Γ1 ≤ max Γ1 (max Γ2 Γ3) := le_max_left _ _
  have hΓ2le : Γ2 ≤ max Γ1 (max Γ2 Γ3) := (le_max_left _ _).trans (le_max_right _ _)
  have hΓ3le : Γ3 ≤ max Γ1 (max Γ2 Γ3) := (le_max_right _ _).trans (le_max_right _ _)
  have hRes4k {Γ' : ℝ} (h : Γ' ≤ max Γ1 (max Γ2 Γ3)) :
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ' ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))).trans
      hRes4
  have ha : 0 < ρ * Real.sqrt (1/2) := mul_pos hρ (Real.sqrt_pos.mpr (by norm_num))
  -- the slack `δ` with `θ δ = 1/8`
  set δ : ℝ≥0∞ := ENNReal.ofReal (1 / (8 * max θ1 (max θ2 θ3))) with hδdef
  have hδpos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  have hθδ : ENNReal.ofReal (max θ1 (max θ2 θ3)) * δ = 1/8 := by
    rw [hδdef, ← ENNReal.ofReal_mul hθ.le, ennreal_one_div_eight]
    congr 1
    field_simp
  -- prices
  let E (L : ℝ) := nativeJetFamilyMassAt (labels.degree 0) (T L) κ A R R
    (labels.directions 0) (U L 0)
  let EP (L : ℝ) := nativeJetFamilyMassAt (labels.degree 0) (T L) κ A R R
    (labels.directions 0) (Pw 0)
  let Dm (L : ℝ) := nativeJetFamilyMassAt (labels.degree 0) (T L) κ A R R
    (labels.directions 0) (U L 0 - Pw 0)
  have hEev (δ' : ℝ≥0∞) (hδ' : 0 < δ') : ∀ᶠ L in atTop, E L ≤ M + δ' :=
    nativeJetFamilyMassAt_price_eventually_le_of_comparison (labels.degree 0) (labels.even 0)
      (hSlots 0) (labels.directions 0) T κ A A R hκ.le hA.le le_rfl (fun L => U L 0) (Pw 0)
      hCmp δ' hδ'
  have hEP (L : ℝ) : EP L ≤ M :=
    nativeJetFamilyMassAt_le_planeMass_of_le (labels.degree 0) (labels.even 0) (hSlots 0)
      (labels.directions 0) (T L) κ A A R hκ.le hA.le le_rfl (Pw 0)
  -- the contact series
  let ctU (L : ℝ) := nativePositionKineticContactSeries labels D g j (U L) L
  let ctP (L : ℝ) := nativePositionKineticContactSeries labels D g j Pw L
  let kin (L : ℝ) := nativeKineticTestTwo c L (V (j+1) L)
  let K1 : ℝ≥0∞ := 72 * ENNReal.ofReal (((ρ * Real.sqrt (1/2))^2 * R^2)⁻¹)
  let Bf (x : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (R^2) * (ENNReal.ofReal N1 * x +
    8 * ENNReal.ofReal θ1 * x * x)
  have key : ∀ᶠ L in atTop,
      ‖kin L - (Q.sqrtDisc : ℂ) * (Complex.I * ctU L)‖ₑ ≤
        ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T L * (R/2) * ρ^2))) *
          (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ENNReal.ofReal (4/R^2) *
          Bf (E L) ∧
      ‖ctU L‖ₑ ≤ K1 * Bf (E L) ∧
      ‖ctU L - ctP L‖ₑ ≤ (K1 * ENNReal.ofReal (R^2)) * (ENNReal.ofReal N2 * Dm L +
        (32 * ENNReal.ofReal θ2 * (E L + EP L) * Dm L +
          8 * ENNReal.ofReal θ2 * (E L + EP L) * Dm L)) := by
    have hT0 : Tendsto (fun L => Real.pi / T L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc2 tendsto_id)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((2 * Real.pi / c) * 2^j),
      hT0.eventually (Iic_mem_nhds (by positivity : (0:ℝ) < R / 2 / 2)), hEev δ hδpos,
      hCmp.eventually (Iic_mem_nhds zero_lt_one), hEv] with L hL hcap1 hcap2 hEL hDL hEvL
    have i1 : Fact (0 < T L) := ⟨mul_pos hc2 hL⟩
    have i2 : Fact (0 < R * T L) := ⟨mul_pos hR (mul_pos hc2 hL)⟩
    have i3 : Fact (0 < (R/2) * T L) := ⟨mul_pos (half_pos hR) (mul_pos hc2 hL)⟩
    obtain ⟨hStein, hUV, hIR, hLog, hYs, hY⟩ := hEvL
    have hEeq : E L = nativeJetFamilyMass (labels.degree 0) (T L) κ A R R
        (labels.directions 0) (U L 0) := nativeJetFamilyMassAt_eq_of_fact _ _ _ _ _ _ _
    have hEPeq : EP L = nativeJetFamilyMass (labels.degree 0) (T L) κ A R R
        (labels.directions 0) (Pw 0) := nativeJetFamilyMassAt_eq_of_fact _ _ _ _ _ _ _
    have hG1 := activity_guards hθ1le hMsmall hθδ hEL (hEP L)
    have hG2 := activity_guards hθ2le hMsmall hθδ hEL (hEP L)
    rw [hEeq] at hG1 hG2
    rw [hEPeq] at hG2
    have hκ1' : κ ≤ κ1 := hcap.trans (min_le_left _ _)
    have hκ2' : κ ≤ κ2 := hcap.trans ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨_, hctS, hEq, hBr, -, hCt⟩ := H19 i g j hz hL κ hκ hκ1' hcap1 hcap2 labels hDirs
      (U L) hStein hUV hIR ρ A hρ hA (hRes4k hΓ1le) hRes (hΓ1le.trans hGram) hG1.1 hLog hYs hY
    have hDiff := H21 i g j hz hL κ hκ hκ2' labels hDirs (U L) Pw (ρ * Real.sqrt (1/2)) A ha hA
      (hRes4k hΓ2le) hRes (hΓ2le.trans hGram) hG2.2.1
    have hctU : ctU L = ∑' x : Σ r, NativePositionShellTuple I 0 r, ((x.1+1 : ℕ) : ℂ)⁻¹ *
        ∑ k, nativePositionUndividedRowKineticContact labels D g j L (U L) x.2 k := by
      simp only [ctU, nativePositionKineticContactSeries, hL, ↓reduceDIte]
    have hctP : ctP L = ∑' x : Σ r, NativePositionShellTuple I 0 r, ((x.1+1 : ℕ) : ℂ)⁻¹ *
        ∑ k, nativePositionUndividedRowKineticContact labels D g j L Pw x.2 k := by
      simp only [ctP, nativePositionKineticContactSeries, hL, ↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hctU, hEeq]
      exact (le_of_eq (congrArg (fun z : ℂ => ‖z‖ₑ) (sub_eq_of_eq_add hEq))).trans hBr
    · rw [hctU, hEeq]
      exact hCt
    · have hDmeq : Dm L = nativeJetFamilyMass (labels.degree 0) (T L) κ A R R
          (labels.directions 0) (U L 0 - Pw 0) := nativeJetFamilyMassAt_eq_of_fact _ _ _ _ _ _ _
      have hDiff' : (∑' x : Σ r, NativePositionShellTuple I 0 r,
          ‖((x.1+1 : ℕ) : ℂ)⁻¹ *
              ∑ k, nativePositionUndividedRowKineticContact labels D g j L (U L) x.2 k -
            ((x.1+1 : ℕ) : ℂ)⁻¹ *
              ∑ k, nativePositionUndividedRowKineticContact labels D g j L Pw x.2 k‖ₑ) ≤
          (K1 * ENNReal.ofReal (R^2)) * (ENNReal.ofReal N2 * Dm L +
            (32 * ENNReal.ofReal θ2 * (E L + EP L) * Dm L +
              8 * ENNReal.ofReal θ2 * (E L + EP L) * Dm L)) := by
        rw [hEeq, hEPeq, hDmeq, mul_assoc K1]
        exact hDiff
      have hMδ : M + δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hMtop, ENNReal.ofReal_ne_top⟩
      have hEt : E L ≠ ⊤ := ne_top_of_le_ne_top hMδ hEL
      have hEPt : EP L ≠ ⊤ := ne_top_of_le_ne_top hMtop (hEP L)
      have hDt : Dm L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hDL
      have hK1 : K1 ≠ ⊤ := by simp only [K1]; finiteness
      have h8 (x : ℝ≥0∞) (hx : x ≠ ⊤) : x * ENNReal.ofReal θ2 * (E L + EP L) * Dm L ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hx ENNReal.ofReal_ne_top)
          (ENNReal.add_ne_top.mpr ⟨hEt, hEPt⟩)) hDt
      have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top hK1 ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDt,
          ENNReal.add_ne_top.mpr ⟨h8 32 (by simp), h8 8 (by simp)⟩⟩)) hDiff'
      have hsD := Summable.of_enorm hfin
      have hsP := (hctS.sub hsD).congr fun x => sub_sub_cancel _ _
      rw [hctU, hctP, ← hctS.tsum_sub hsP]
      exact enorm_tsum_le_tsum_enorm.trans hDiff'
  have hTT : Tendsto T atTop atTop := Tendsto.const_mul_atTop hc2 tendsto_id
  have hMδ : M + δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hMtop, ENNReal.ofReal_ne_top⟩
  have hK1 : K1 ≠ ⊤ := by simp only [K1]; finiteness
  -- the branch error vanishes
  have hX : Tendsto (fun L => kin L - (Q.sqrtDisc : ℂ) * (Complex.I * ctU L)) atTop (𝓝 0) := by
    refine tendsto_zero_of_enorm_le_inversePeriod hTT Q.sqrtDisc R ρ hR hρ
      (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) (ENNReal.ofReal (4/R^2)) (Bf (M + δ))
      (by finiteness) ENNReal.ofReal_ne_top (by simp only [Bf]; finiteness) (fun L => Bf (E L))
      ?_ (key.mono fun L h => h.1)
    filter_upwards [hEev δ hδpos] with L hL
    simp only [Bf]
    gcongr
  -- the torus words approach the plane words
  have hD : Tendsto (fun L => ctU L - ctP L) atTop (𝓝 0) := by
    refine tendsto_zero_of_enorm_le_differencePrice (K1 * ENNReal.ofReal (R^2))
      (ENNReal.ofReal N2) (ENNReal.ofReal θ2) (by finiteness) ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (fun L => E L + EP L) Dm ((M + δ) + M) (by finiteness) ?_ hCmp
      (key.mono fun L h => h.2.2)
    filter_upwards [hEev δ hδpos] with L hL
    exact add_le_add hL (hEP L)
  -- the plane words converge
  have hG3 := (activity_guards hθ3le hMsmall hθδ (le_self_add : M ≤ M + δ) le_rfl).2.2
  have hκ3' : κ ≤ κ3 := hcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hPl : Tendsto ctP atTop (𝓝 κP) := by
    have h := H24 i g j hz κ hκ hκ3' labels hDirs hSlots Pw (ρ * Real.sqrt (1/2)) A ha hA
      (hRes4k hΓ3le) hRes (hΓ3le.trans hGram) hMtop hG3
    exact (tendsto_dite_pos_of_subtype h).congr fun L => rfl
  have hUlim : Tendsto ctU atTop (𝓝 κP) := by
    have h := hD.add hPl
    rw [zero_add] at h
    exact h.congr fun L => sub_add_cancel _ _
  have hKin : Tendsto kin atTop (𝓝 ((Q.sqrtDisc : ℂ) * (Complex.I * κP))) := by
    have h := hX.add ((hUlim.const_mul Complex.I).const_mul (Q.sqrtDisc : ℂ))
    rw [zero_add] at h
    exact h.congr fun L => sub_add_cancel _ _
  have hRatio : nativeStepRatio D g (j+1) = -(Complex.I * κP) := by
    rw [nativeStepRatio_succ_eq_of_tendsto D g j hKin]
    have hsq : ((packet7C3Parameters D).sqrtDisc : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (packet7C3Parameters D).sqrtDisc_pos.ne'
    show -(((packet7C3Parameters D).sqrtDisc : ℂ) * (Complex.I * κP)) /
      ((packet7C3Parameters D).sqrtDisc : ℂ) = _
    rw [neg_div, mul_div_cancel_left₀ _ hsq]
  have hBound : ‖κP‖ₑ ≤ 72 * ENNReal.ofReal (((ρ * Real.sqrt (1/2))^2)⁻¹) *
      (ENNReal.ofReal N1 * M + 8 * ENNReal.ofReal (max θ1 (max θ2 θ3)) * M * M) := by
    have hb := enorm_le_of_tendsto_of_priceBound hUlim K1 hK1 (R^2) N1 θ1 E M hMtop hEev
      (key.mono fun L h => h.2.1)
    have hK : K1 * ENNReal.ofReal (R^2) =
        72 * ENNReal.ofReal (((ρ * Real.sqrt (1/2))^2)⁻¹) := by
      simp only [K1]
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    rw [← mul_assoc, hK] at hb
    refine hb.trans ?_
    gcongr
  refine ⟨hKin, hRatio, hBound, fun η hη hM => ?_⟩
  have hn : ‖nativeStepRatio D g (j+1)‖ₑ = ‖κP‖ₑ := by
    rw [hRatio, enorm_neg, enorm_mul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  exact norm_le_of_contactBound ha hN1 hθ.le hη hM (hn ▸ hBound)

end TiltedIsing.Impl.Reference.Packet7R1
