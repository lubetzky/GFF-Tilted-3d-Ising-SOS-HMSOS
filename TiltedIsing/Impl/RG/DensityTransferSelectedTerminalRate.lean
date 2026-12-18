-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferTerminalReceivingRows
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingUniform
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly

/-! # Quarter-rate terminal joins on the selected moving density rows -/

public section

open Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem terminalRep_le_degreeWeight {window : Window} {j : ℕ} {κ ρ A : ℝ}
    {Z : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)} {M : ℝ≥0∞}
    (hρ : 0 ≤ ρ) (hA : ρ ≤ A) (h : NativeMovingMarkedReceivingRep window κ A j Z M) :
    NativeMovingMarkedReceivingRep window κ ρ j Z M := by
  obtain ⟨J, labels, U, hDirs, hAtoms, hFinite, hMass, hRows⟩ := h
  let T := packet7InitialRadius window.D / 2 * window.L
  let R := ((2 : ℝ)^j)⁻¹
  have hM := nativeJetFamilyMassAt_mono_degreeWeight (labels.degree 1)
    T κ ρ A R R hρ hA (by positivity) (labels.directions 1) U
  exact ⟨J, labels, U, hDirs, hAtoms, hM.trans_lt hFinite, hM.trans hMass, hRows⟩

private theorem terminalEvolution_even {D : AdaptedInfraredCutoffData} {L : ℝ}
    (R : ℕ → ((ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)) →ₗ[ℂ]
      ((ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)))
    (hR : ∀ k X, (∀ n, parityMap _ (X n) = X n) → ∀ n, parityMap _ (R k X n) = R k X n)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L))
    (hX : ∀ n, parityMap _ (X n) = X n) (k j : ℕ) :
    ∀ n, parityMap _ (sourceRemainderEvolution R k j X n) = sourceRemainderEvolution R k j X n := by
  induction j with
  | zero => simpa only [sourceRemainderEvolution, LinearMap.id_apply] using hX
  | succ j ih =>
    by_cases h : k ≤ j
    · simpa only [sourceRemainderEvolution, ite_eq_left h, LinearMap.comp_apply] using
        hR j (sourceRemainderEvolution R k j X) ih
    · simpa only [sourceRemainderEvolution, ite_eq_right h, LinearMap.id_apply] using hX

private theorem terminalRate_lag (j k : ℕ) :
    decay (3/4) ^ (j-(k+1)) ≤ (decay (1/4))⁻¹ * decay (1/4) ^ (j-k) := by
  let q := decay (1/4)
  have hq : 0 < q := decay_pos _
  have haq : decay (3/4) ≤ q := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    norm_num
  refine (pow_le_pow_left₀ (decay_pos _).le haq _).trans ?_
  by_cases hk : k < j
  · change q^(j-(k+1)) ≤ q⁻¹ * q^(j-k)
    rw [show j-k = j-(k+1)+1 by omega, pow_succ, mul_comm (q^_), ← mul_assoc,
      inv_mul_cancel₀ hq.ne', one_mul]
  · rw [show j-k = 0 by omega, show j-(k+1) = 0 by omega, pow_zero, mul_one]
    exact (one_le_inv₀ hq).mpr (decay_lt_one (by norm_num)).le

/-- The initial and every local-birth terminal join on the common
selected UV insertion have one quarter-rate constant at opposite
periodic transfers. The disc and constant precede the chart, chirality,
coupling, depth, birth index and transfer. -/
theorem selectedNativeTerminalJoin_and_orders_quarterRate_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b),
        s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val →
    let D := packet7C3SelectedChart P
    ∀ {r : ℝ} {multiplier : _ → ℤˣ → ℂ → ℂ},
    Packet7C3NativeOneSourceComplexDisc D r multiplier →
    ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧ ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖multiplier i w g‖ ≤ 1 →
    let c := packet7InitialRadius (D i)
    ∃ X₀ : ∀ L : ℝ, (ℤ × ℤ) → Alg (irDim c L),
      (∀ᶠ L : ℝ in atTop, X₀ L 0 = nativeCalibratedInsertion (D i) g w L 0 ∧
        ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion (D i) g w L N n))
          atTop (𝓝 ((basis _).coord u (X₀ L n)))) ∧
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        let T := nativeReceivingTransferByTransfer (D i) g L
        let R := nativeReceivingRemainderByTransfer (D i) g w L
        let unit := nativeSourceUnitAtTransfer (D i) g w L
        let Y := sourceRemainderEvolution T 0 j (X₀ L)
        ∀ birth : Option ℕ, birth.getD 0 ≤ j →
          let X := match birth with
            | none => sourceRemainderEvolution R 0 j (X₀ L - nativeFiniteDensity (D i) g w L 0 • unit 0)
            | some k => sourceRemainderEvolution R k j (unit k)
          ∀ n, (‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed (D i) g L j (Y (-n)) (X n, 0))‖ ≤
            K * decay (1/4) ^ (j-birth.getD 0)) ∧
          (∀ r, ‖nativeReceivingSeparateTerminalOrder (D i) g L j r (X n) (Y (-n))‖ ≤
            K * decay (1/4) ^ (j-birth.getD 0) * (1/2 : ℝ)^r) ∧
          HasSum (fun r => nativeReceivingSeparateTerminalOrder (D i) g L j r (X n) (Y (-n)))
            (((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed (D i) g L j (Y (-n)) (X n, 0))) := by
  intro W b s P hs D r multiplier hDisc
  obtain ⟨B, κ₀, hB, hκ₀, hTerminal⟩ := p8TerminalScalar_and_orders_enorm_le_of_receivingRows P
  let G : ℝ := 384 / Real.pi^2
  have hG : 0 < G := by dsimp [G]; positivity
  obtain ⟨θv, Γv, rv, hθv, hΓv, hrv, hVacLog⟩ := selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  let θ := max (B/G) θv
  let Γ := max G Γv
  let ordinary := selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  obtain ⟨ro, κo, ρ, e, _, hro, hκo, hκCap, hρ, hρΓ, he, heSmall, _, _, _, hRows⟩ :=
    ordinary.choose_spec.2 P (hs.trans (min_le_left ..)) θ Γ κ₀
      (hθv.trans_le (le_max_right ..)) (hΓv.trans (le_max_right ..)) hκ₀
  have hSmall (t : ℝ) (ht : t ≤ θ) : t * e ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right ht he.le).trans heSmall
  have hWeight (g₀ : ℝ) (hg₀ : g₀ ≤ Γ) : 20 * Real.sqrt g₀ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg₀) (by norm_num)).trans hρΓ
  obtain ⟨rm, κ, A, hrm, hκ, hκo', hA, hρA, BX, BY, hBX, hBY, hMass⟩ :=
    selectedNativeMovingMarkedMasses_of_proposition10 support hsupport hPrinted
      P hs ρ κo hρ.le hκo hDisc
  obtain ⟨κs, hκs, hSeed⟩ := selectedNativeUVTransfer_preparedMovingSeed P
  obtain ⟨rs, C, hrs, hC, hSeed⟩ := hSeed 0 1 hκs.le le_rfl
  let d := min rm (min ro (min rv rs))
  let M := (2 : ℝ≥0∞) * (ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY)
  let q := decay (1/4)
  have hM : M < ⊤ :=
    ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBX) hBY)
  refine ⟨d, M.toReal * q⁻¹, lt_min hrm (lt_min hro (lt_min hrv hrs)),
    mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (decay_pos _).le), ?_⟩
  intro i w g hg hMultiplier c
  have hgM := ball_subset_ball (min_le_left rm _) hg
  have hDiscO : ball (0 : ℂ) d ⊆ ball 0 ro := ball_subset_ball (by dsimp [d]; simp)
  have hgS : g ∈ ball (0 : ℂ) rs := ball_subset_ball (by change d ≤ rs; dsimp [d]; simp) hg
  obtain ⟨X₀, hUV, hMRows⟩ := hMass i w g hgM hMultiplier
  refine ⟨X₀, hUV, ?_⟩
  intro j
  obtain ⟨hz, hVac, u, hu, _⟩ := hRows i
  have hZ (z : ℂ) (hz' : z ∈ ball (0 : ℂ) d) := hz z (hDiscO hz')
  have hV (k : ℕ) := (hVac k).mono fun L h z hz' => h z (hDiscO hz')
  have hOrd : SelectedOrdinaryUniformReceivingRows (D i) d κo ρ e u :=
    fun k => (hu k).mono fun L h z hz' => h z (hDiscO hz')
  have hLog := hVacLog i d κo ρ e (by dsimp [d]; simp) hκo.le
    (hWeight Γv (le_max_right ..)) (hSmall θv (le_max_right ..)) u hOrd hZ hV
  filter_upwards [hUV, hMRows j, hSeed i, hOrd j, hLog j, hV j, eventually_gt_atTop (0 : ℝ)]
    with L hUVL hML hSeedL hOL hLogL hVacL hL
  intro T R unit Y birth hb X n
  let window : Window := ⟨D i, L, hL, 0⟩
  let period := c/2*L
  let radius := ((2 : ℝ)^j)⁻¹
  have hPeriod : 0 < period := mul_pos (packet7InitialRadius_half_pos (D i)) hL
  let : Fact (0 < period) := ⟨hPeriod⟩
  let : Fact (0 < (1 : ℝ)*period) := ⟨by simpa using hPeriod⟩
  obtain ⟨seed, _, hSeedLimit, _, hCenteredEven, _⟩ := hSeedL hL g hgS w
    (fun β dirs n μ u => finiteWindowTransferWord_coord_eq_zero_of_not_all_phi
      window β dirs (fun _ => n) μ u)
  have hSame := nativeUVCalibratedTransferInsertion_limit_unique (D i) g w L hSeedLimit hUVL.2
  subst seed
  have hSeedEven (m : ℤ × ℤ) : parityMap _ (X₀ L m) = X₀ L m := by
    have hE := hCenteredEven m
    rw [map_sub, map_smul, parityMap_nativeSourceUnitAtTransfer] at hE
    exact sub_left_inj.mp hE
  have hTEven (k : ℕ) (Z : (ℤ × ℤ) → Alg (irDim c L))
      (hZ : ∀ m, parityMap _ (Z m) = Z m) (m : ℤ × ℤ) :
      parityMap _ (T k Z m) = T k Z m := parityMap_nativeReceivingTransfer (D i) g L k (hZ m)
  have hREven (k : ℕ) (Z : (ℤ × ℤ) → Alg (irDim c L))
      (hZ : ∀ m, parityMap _ (Z m) = Z m) (m : ℤ × ℤ) :
      parityMap _ (R k Z m) = R k Z m := by
    change _ = nativeReceivingRemainderByTransfer (D i) g w L k Z m
    change parityMap _ (nativeReceivingRemainderByTransfer (D i) g w L k Z m) = _
    rw [nativeReceivingRemainderByTransfer_apply, map_sub, map_smul,
      parityMap_nativeReceivingTransfer _ _ _ _ (hZ m), parityMap_nativeSourceUnitAtTransfer]
  have hYEven : ∀ m, parityMap _ (Y m) = Y m := terminalEvolution_even T hTEven _ hSeedEven 0 j
  have hXEven : ∀ m, parityMap _ (X m) = X m := by
    cases birth with
    | none => exact terminalEvolution_even R hREven _ hCenteredEven 0 j
    | some k => exact terminalEvolution_even R hREven _ (parityMap_nativeSourceUnitAtTransfer (D i) g w L k) k j
  obtain ⟨hX, hY⟩ := hML hL
  obtain ⟨hOmass, hOread⟩ := hOL g hg
  obtain ⟨hUVVac, hIRVac, hOrdLog⟩ := hLogL g hg
  have hZero := scalarPart_nativeReceivingExponent_eq_zero_of_vacua (D i) g L j hUVVac hIRVac
  have hLogSum : Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick (nativeReceivingCovariance (D i) g L j))
        (substitute (p8Exponent (D i) g L j))) t‖) := by
    simpa only [p8Exponent, nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, zero_add,
      vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
      scalarPart_phiEmbed, map_smul, smul_eq_mul] using hOrdLog
  let base := nativePositionOrdinaryTrackSeedLabels
  let labels := (nativePositionTrackLabels base j).2
  let U := nativePositionTorusTrack base (D i) g 0 (u g) j L
  have hO : nativeJetFamilyMassAt (labels.degree 0) period κ ρ radius radius (labels.directions 0) (U 0) ≤
      ENNReal.ofReal e :=
    (nativeJetFamilyMassAt_mono_spatial _ (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩)
      period hκo' ρ radius radius _ _).trans hOmass
  have hAct : ENNReal.ofReal (B/G) * ENNReal.ofReal e ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul (div_nonneg hB.le hG.le)]
    refine (ENNReal.ofReal_le_ofReal (hSmall (B/G) (le_max_left ..))).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  have hz' : ‖nativeStepRatio (D i) g j‖ ≤ 1/2 := (hZ g hg j).trans (by norm_num)
  have hDegree : 16 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg G)).trans (hWeight G (le_max_left ..))
  have hBound := hTerminal i g j L hL κ ρ hκ.le (hκo'.trans hκCap) hρ hDegree hz'
    (hVacL g hg) hZero hLogSum
    U (ENNReal.ofReal e) (BX * (ENNReal.ofReal (decay (3/4)))^(j-(birth.getD 0+1))) BY
    ENNReal.ofReal_lt_top hAct hO
    (by simpa only [nativePositionTorusTrackTarget, ite_true, zero_add, p8Exponent] using hOread)
    X Y hXEven hYEven (terminalRep_le_degreeWeight hρ.le hρA (hX birth hb))
    (terminalRep_le_degreeWeight hρ.le hρA hY) (-n)
  rw [neg_neg] at hBound
  let lagFactor := (ENNReal.ofReal (decay (3/4)))^(j-(birth.getD 0+1))
  have hMassEq :
      2 * (ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * (BX * lagFactor) * BY) =
        M * lagFactor := by dsimp only [M]; ac_rfl
  have hFinite : M * lagFactor < ⊤ :=
    ENNReal.mul_lt_top hM (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hPrice : (M * lagFactor).toReal ≤ M.toReal * q⁻¹ * q^(j-birth.getD 0) := by
    rw [ENNReal.toReal_mul, show lagFactor.toReal = (decay (3/4))^(j-(birth.getD 0+1)) by
      simp only [lagFactor, ENNReal.toReal_pow, ENNReal.toReal_ofReal (decay_pos _).le], mul_assoc]
    exact mul_le_mul_of_nonneg_left (terminalRate_lag j _) ENNReal.toReal_nonneg
  refine ⟨?_, ?_, ?_⟩
  · have hn := ENNReal.toReal_mono hFinite.ne (hBound.1.trans_eq hMassEq)
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hn
    exact hn.trans hPrice
  · intro r
    have hOrderPrice :
        ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * (BX * lagFactor) * BY ≤ M * lagFactor := by
      rw [← hMassEq]
      exact le_mul_of_one_le_left' (by norm_num)
    have hGeom : ((2 : ℝ≥0∞)⁻¹)^r < ⊤ := by
      exact ENNReal.pow_lt_top (by norm_num)
    have hn := ENNReal.toReal_mono (ENNReal.mul_lt_top hFinite hGeom).ne
      ((hBound.2 r).trans (mul_le_mul' hOrderPrice le_rfl))
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_pow] at hn
    have hHalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1/2 : ℝ) := by norm_num
    rw [hHalf] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right hPrice (by positivity))
  · exact (p8Terminal_sum_of_vacuumLog (D i) g L j (X n) (Y (-n))
      (hXEven n) (hYEven (-n)) (hVacL g hg) hZero hLogSum scalarPart).mul_left _

/-- The quarter-rate terminal scalar bound on the selected UV insertion. -/
theorem selectedNativeTerminalJoin_quarterRate_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b),
        s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val →
    let D := packet7C3SelectedChart P
    ∀ {r : ℝ} {multiplier : _ → ℤˣ → ℂ → ℂ},
    Packet7C3NativeOneSourceComplexDisc D r multiplier →
    ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧ ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖multiplier i w g‖ ≤ 1 →
    let c := packet7InitialRadius (D i)
    ∃ X₀ : ∀ L : ℝ, (ℤ × ℤ) → Alg (irDim c L),
      (∀ᶠ L : ℝ in atTop, X₀ L 0 = nativeCalibratedInsertion (D i) g w L 0 ∧
        ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion (D i) g w L N n))
          atTop (𝓝 ((basis _).coord u (X₀ L n)))) ∧
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        let T := nativeReceivingTransferByTransfer (D i) g L
        let R := nativeReceivingRemainderByTransfer (D i) g w L
        let unit := nativeSourceUnitAtTransfer (D i) g w L
        let Y := sourceRemainderEvolution T 0 j (X₀ L)
        ∀ birth : Option ℕ, birth.getD 0 ≤ j →
          let X := match birth with
            | none => sourceRemainderEvolution R 0 j (X₀ L - nativeFiniteDensity (D i) g w L 0 • unit 0)
            | some k => sourceRemainderEvolution R k j (unit k)
          ∀ n, ‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed (D i) g L j (Y (-n)) (X n, 0))‖ ≤
            K * decay (1/4) ^ (j-birth.getD 0) := by
  intro W b s P hs D r multiplier hDisc
  obtain ⟨d, K, hd, hK, hPrice⟩ :=
    selectedNativeTerminalJoin_and_orders_quarterRate_of_proposition10
      support hsupport hPrinted P hs hDisc
  refine ⟨d, K, hd, hK, ?_⟩
  intro i w g hg hMultiplier c
  obtain ⟨X₀, hUV, hRows⟩ := hPrice i w g hg hMultiplier
  refine ⟨X₀, hUV, fun j => (hRows j).mono ?_⟩
  intro L hRows T R unit Y birth hb X n
  exact (hRows birth hb n).1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
