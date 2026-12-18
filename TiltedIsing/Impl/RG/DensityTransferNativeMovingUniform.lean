-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingBounds
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingPreparedSeed
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingRescaled
import all TiltedIsing.Impl.RG.DensityTransferNativeMovingStep
public import TiltedIsing.Impl.Reference.SelectedSharpReceivingRows
public import TiltedIsing.Impl.RG.DensityReferenceVolume
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.Reference.NativeBirthTransport
import TiltedIsing.Impl.Reference.NativeColumnEvolution
import TiltedIsing.Impl.Reference.SelectedColumnSeeds
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import Mathlib.Tactic

/-! # Uniform eventual masses of the two native moving marked rows -/

public section

open Filter MeasureTheory Metric
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem movingStep_of_ordinaryTrack
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧ 0 < δ ∧
    ∀ κ ρ e : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      0 ≤ e → θ*e ≤ 1/2 →
      512*Γ/(((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 →
      64*nativePositionTorusTrimCost κ*θ*e ≤ 3/100 →
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ (L : ℝ) (hL : 0 < L),
      let T := c/2*L
      let window : Window := ⟨D, L, hL, 0⟩
      let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      1 ≤ T → 1 < R*T →
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
      Real.pi/T ≤ (1/1000)*(R/2) →
      ∀ (seed : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
      let base := nativePositionOrdinaryTrackSeedLabels
      let ord := (nativePositionTrackLabels base j).2
      let U := nativePositionTorusTrack base D g 0 seed j L
      nativeJetFamilyMassAt (ord.degree 0) T κ ρ R R (ord.directions 0) (U 0) ≤ ENNReal.ofReal e →
      let X := nativePositionTorusTrackTarget D g 1 0 j L 0
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      let Q := nativeReceivingLowModeProjection c L j
      let a : ℂ := (Real.sqrt ((c/2)^3*(packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D j L
          (mul_pos (packet7InitialRadius_half_pos D) hL) 0 U l)) (read (Q X))) →
      (∀ {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
        (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
        finiteWindowTransferWord window β dirs (fun _ => 0) V = nativeSuccessorPairedJetWord c L T a β dirs V) →
      (∀ {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
        (n : ℤ × ℤ) (V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (v : Finset (Fin (4*irDim c L))), (¬∀ l ∈ v, InPhiBlock l) →
        (basis _).coord v (finiteWindowTransferWord window β dirs (fun _ => n) V) = 0) →
      ∀ (x : (ℤ × ℤ) → Alg (irDim c L)) (m : ℝ≥0∞),
      NativeMovingMarkedReceivingRep window κ ρ j x m →
      (∀ n, parityMap _ (x n) = x n) →
      (∀ n z, nativeOrdinaryTranslate c L T z (x n) = finiteWindowTransferCharacter T z n • x n) →
      let y := nativeReceivingRemainderByTransfer D g w L j x
      nativeChargeMap c L (y 0) = y 0 →
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (y 0) = (Complex.I * ((w : ℤ) : ℂ)) • y 0 →
      NativeMovingMarkedReceivingRep window κ ρ (j+1) y
        ((if j = 0 then C else ENNReal.ofReal (decay (3/4)))*m) := by
  obtain ⟨θ, Γ, cap, δ, hθ, hΓ, hcap, hδ, hStep⟩ := selectedNativeMovingMarkedReceivingRep_step_of_finiteMass P
  refine ⟨θ, Γ, cap, δ, hθ, hΓ, hcap, hδ, ?_⟩
  intro κ ρ e hκ hκcap hρ hρΓ he hθe hUnary hConn
  obtain ⟨C, B, hC, _, hBound⟩ := hStep κ ρ e hκ hκcap hρ hρΓ he hθe hUnary hConn
  refine ⟨C, hC, ?_⟩
  intro i g w j D c R hg hz hz' L hL T window inst hSide hRT hModes hπ seed base ord U hMass X hUV hVac hLog
    Q a hRead hPaired hPhi x m hRep hEven hChar y hCharge hTurn
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  rw [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] at hMass
  have hDirs := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
  exact (@hBound i g w j hg hz hz' L hL inferInstance inferInstance inferInstance hSide hRT hModes hπ
    _ ord (U 0) hDirs hMass hUV hVac hLog hRead @hPaired @hPhi x m hRep hEven hChar hCharge hTurn).1

private theorem movingMasses_carry_fixedVolume
    (window : Window) (g : ℂ) (w : ℤˣ) (κ ρ A : ℝ) (j : ℕ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hReserve : A * Real.sqrt ‖(nativeDivisor window.D g j)⁻¹‖ ≤ ρ)
    (X₀ : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (C a B₀ BU Q : ℝ≥0∞) (ha : a < 1) :
    let D := window.D
    let L := window.L
    let c := packet7InitialRadius D
    let period := c/2*L
    let R := nativeReceivingRemainderByTransfer D g w L
    let unit := nativeSourceUnitAtTransfer D g w L
    let initial := X₀ - nativeFiniteDensity D g w L 0 • unit 0
    let path (b : Option ℕ) (t : ℕ) : (ℤ × ℤ) → Alg (irDim c L) := match b with
      | none => sourceRemainderEvolution R 0 t initial
      | some k => sourceRemainderEvolution R k t (unit k)
    let even (x : (ℤ × ℤ) → Alg (irDim c L)) := ∀ n, parityMap _ (x n) = x n
    let char (x : (ℤ × ℤ) → Alg (irDim c L)) := ∀ n z,
      nativeOrdinaryTranslate c L period z (x n) = finiteWindowTransferCharacter period z n • x n
    let turn (v : Alg (irDim c L)) := packet7C3QuarterTurnMap (packet7InitialRadius_pos D) window.pos v =
      (Complex.I * ((w : ℤ) : ℂ)) • v
    let factor := max C a
    let Binit := max B₀ (C*B₀)
    let BX := max Binit (max BU (factor*BU))
    let BY := Binit + Q*((factor*BU)*(1-a)⁻¹ + BU)
    X₀ 0 = nativeCalibratedInsertion D g w L 0 →
    (∀ t ≤ j, ‖nativeFiniteDensity D g w L t‖ₑ ≤ Q) →
    NativeMovingMarkedReceivingRep window κ ρ 0 initial B₀ → even initial → char initial →
    (∀ t, even (unit t) ∧ char (unit t)) →
    (∀ t x, even x → char x → even (R t x) ∧ char (R t x)) →
    (∀ t, turn (nativeInitialIterate D g w L t)) →
    (∀ t k, turn (nativeBirthIterate D g w L t k)) →
    (∀ t ≤ j, NativeMovingMarkedReceivingRep window κ ρ t (unit t) BU) →
    (∀ t < j, ∀ x m, NativeMovingMarkedReceivingRep window κ ρ t x m →
      even x → char x → nativeChargeMap c L ((R t x) 0) = (R t x) 0 → turn ((R t x) 0) →
      NativeMovingMarkedReceivingRep window κ ρ (t+1) (R t x) ((if t = 0 then C else a)*m)) →
    (∀ b : Option ℕ, b.getD 0 ≤ j → NativeMovingMarkedReceivingRep window κ A j
      (fun n => rescaleEven (nativeDivisor D g j)⁻¹ (path b j n)) (BX * a^(j-(b.getD 0+1)))) ∧
    NativeMovingMarkedReceivingRep window κ A j
      (fun n => rescaleEven (nativeDivisor D g j)⁻¹
        (sourceRemainderEvolution (nativeReceivingTransferByTransfer D g L) 0 j X₀ n)) BY := by
  intro D L c period R unit initial path even char turn factor Binit BX BY
    hZero hQ hSeed hEvenSeed hCharSeed hUnitSym hMovingSym hInitialTurn hBirthTurn hUnit hStep
  have hNext (birth : Option ℕ) (t : ℕ) (ht : birth.getD 0 ≤ t) :
      path birth (t+1) = R t (path birth t) := by
    cases birth
    · simp only [path, sourceRemainderEvolution, Nat.zero_le, ite_true, LinearMap.comp_apply]
    · rename_i k
      have hk : k ≤ t := ht
      simp only [path, sourceRemainderEvolution, ite_eq_left hk, LinearMap.comp_apply]
  have hSym (birth : Option ℕ) (t : ℕ) (ht : birth.getD 0 ≤ t) :
      even (path birth t) ∧ char (path birth t) := by
    induction t, ht using Nat.le_induction with
    | base =>
      cases birth with
      | none => exact ⟨hEvenSeed, hCharSeed⟩
      | some k => simpa only [path, Option.getD_some, sourceRemainderEvolution_self, LinearMap.id_apply]
          using hUnitSym k
    | succ t ht ih =>
      rw [hNext birth t ht]
      exact hMovingSym t (path birth t) ih.1 ih.2
  have hTurn (birth : Option ℕ) (t : ℕ) (ht : birth.getD 0 ≤ t) :
      nativeChargeMap c L (path birth (t+1) 0) = path birth (t+1) 0 ∧ turn (path birth (t+1) 0) := by
    cases birth with
    | none =>
      dsimp only [path]
      rw [nativeReceivingRemainderByTransfer_evolution_zero]
      have hI : initial 0 = nativeInitialInput D g w L := by
        dsimp only [initial, Pi.sub_apply, Pi.smul_apply, nativeInitialInput, unit]
        rw [hZero, nativeSourceUnitAtTransfer_zero]
      rw [hI]
      exact ⟨nativeChargeMap_initialIterate D g w L (t+1), hInitialTurn (t+1)⟩
    | some k =>
      have hk : k < t+1 := Nat.lt_succ_of_le ht
      dsimp only [path, unit]
      rw [nativeReceivingRemainderByTransfer_evolution_zero, nativeSourceUnitAtTransfer_zero,
        sourceRemainderEvolution_after_first _ k (t+1) hk]
      exact ⟨nativeChargeMap_birthIterate D g w L (t+1) k, hBirthTurn (t+1) k⟩
  let : Fact (0 < ((2 : ℝ)^j)⁻¹ * period) :=
    ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) (mul_pos (packet7InitialRadius_half_pos D) window.pos)⟩
  obtain ⟨hFirst, hSecond⟩ :=
    nativeMovingMarkedReceivingRep_pair_of_centeredSteps window g w κ ρ j hκ hρ
      X₀ C a B₀ BU Q ha hZero hQ hSeed hUnit (fun birth t m ht htj hRep => by
        obtain ⟨hEven, hChar⟩ := hSym birth t ht
        obtain ⟨hCharge, hTurned⟩ := hTurn birth t ht
        rw [hNext birth t ht] at hCharge hTurned
        exact hStep t htj (path birth t) m hRep hEven hChar hCharge hTurned)
  exact ⟨fun birth hb =>
    NativeMovingMarkedReceivingRep.rescale window g j κ A ρ hκ hA hρ hReserve _ _ (hFirst birth hb),
    NativeMovingMarkedReceivingRep.rescale window g j κ A ρ hκ hA hρ hReserve _ BY hSecond⟩

/-- Both ordinary receiving rows and calibrated finite-volume density
limits hold below this cap on the selected scale. -/
@[expose] noncomputable def selectedNativeMovingMarkedMassScale
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    {S : ℝ // 0 < S} :=
  let ordinary := selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  let density := selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10 support hsupport hPrinted
  ⟨min ordinary.choose density.choose, lt_min ordinary.choose_spec.1 density.choose_spec.1⟩

/-- Coordinatewise convergence of the ordered UV insertions determines
the whole transfer family at a fixed period. -/
theorem nativeUVCalibratedTransferInsertion_limit_unique
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    {X Y : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)}
    (hX : ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n))
      atTop (𝓝 ((basis _).coord u (X n))))
    (hY : ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n))
      atTop (𝓝 ((basis _).coord u (Y n)))) : X = Y := by
  funext n
  apply (basis _).ext_elem
  intro u
  exact tendsto_nhds_unique (hX n u) (hY n u)

/-- On the contracting multiplier branch, the same finite-period UV
seed supplies the centered first paths and the full second insertion.
The constants precede the chart, coupling, depth and transfer. -/
theorem selectedNativeMovingMarkedMasses_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b),
        s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val →
    ∀ degreeFloor spatialCap : ℝ, 0 ≤ degreeFloor → 0 < spatialCap →
    let D := packet7C3SelectedChart P
    ∀ {r : ℝ} {multiplier : _ → ℤˣ → ℂ → ℂ},
    Packet7C3NativeOneSourceComplexDisc D r multiplier →
    ∃ d κ A : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ spatialCap ∧ 0 < A ∧ degreeFloor ≤ A ∧
    ∃ BX BY : ℝ≥0∞, BX < ⊤ ∧ BY < ⊤ ∧
    ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d → ‖multiplier i w g‖ ≤ 1 →
    let c := packet7InitialRadius (D i)
    ∃ X₀ : ∀ L : ℝ, (ℤ × ℤ) → Alg (irDim c L),
      (∀ᶠ L : ℝ in atTop, X₀ L 0 = nativeCalibratedInsertion (D i) g w L 0 ∧
        ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion (D i) g w L N n))
          atTop (𝓝 ((basis _).coord u (X₀ L n)))) ∧
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        let window : Window := ⟨D i, L, hL, 0⟩
        let T := nativeReceivingTransferByTransfer (D i) g L
        let R := nativeReceivingRemainderByTransfer (D i) g w L
        let unit := nativeSourceUnitAtTransfer (D i) g w L
        (∀ birth : Option ℕ, birth.getD 0 ≤ j →
          let x := match birth with
            | none => sourceRemainderEvolution R 0 j (X₀ L - nativeFiniteDensity (D i) g w L 0 • unit 0)
            | some k => sourceRemainderEvolution R k j (unit k)
          NativeMovingMarkedReceivingRep window κ A j
            (fun n => rescaleEven (nativeDivisor (D i) g j)⁻¹ (x n))
            (BX * (ENNReal.ofReal (decay (3/4)))^(j-(birth.getD 0+1)))) ∧
        NativeMovingMarkedReceivingRep window κ A j
          (fun n => rescaleEven (nativeDivisor (D i) g j)⁻¹ (sourceRemainderEvolution T 0 j (X₀ L) n)) BY := by
  classical
  intro W b s P hs degreeFloor spatialCap hFloor hSpatialCap D r multiplier hR1
  let hPhi (window : Window) {f : ℕ} (β : Fin f → Bool × Bool)
      (dirs : Fin f → List (Fin 2)) (n : ℤ × ℤ)
      (μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
      (u : Finset (Fin (4*irDim (packet7InitialRadius window.D) window.L))) :=
    finiteWindowTransferWord_coord_eq_zero_of_not_all_phi window β dirs (fun _ => n) μ u
  let ordinary := selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  let volume := selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10 support hsupport hPrinted
  obtain ⟨dvlim, hdvlim, hVol⟩ := volume.choose_spec.2 P (hs.trans (min_le_right ..))
  let rv := min r dvlim
  have hrv : 0 < rv := lt_min hR1.1 hdvlim
  have hR1v := packet7C3NativeOneSourceComplexDisc_restrict hR1 hrv (min_le_left ..)
  obtain ⟨θs, Γs, κs, δs, hθs, hΓs, hκs, hδs, hShell⟩ :=
    movingStep_of_ordinaryTrack P
  obtain ⟨θv, Γv, dv, hθv, hΓv, hdv, hVacLog⟩ := selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  obtain ⟨κu, hκu, hSeed⟩ := selectedNativeUVTransfer_preparedMovingSeed P
  obtain ⟨δm, hδm, hMovingSym⟩ := selectedNativeMovingRemainder_even_and_translate P
  obtain ⟨δq, hδq, hQuarter⟩ := selectedInitialIterate_quarterTurn_uniform P
  obtain ⟨δb, hδb, hBirthQuarter⟩ := selectedBirthIterate_quarterTurn P
  obtain ⟨K, hK, hDensity⟩ := nativeFiniteDensity_eventually_le_of_contractingMultiplier hR1v
    (fun i w g hg t => hVol i g (ball_subset_ball (min_le_right ..) hg) w t)
  let θ := max θs θv
  let Γd := (degreeFloor+1)^2
  let Γ := max Γs (max Γv Γd)
  have hGs : Γs ≤ Γ := le_max_left Γs (max Γv Γd)
  have hGv : Γv ≤ Γ := (le_max_left Γv Γd).trans (le_max_right Γs (max Γv Γd))
  have hGd : Γd ≤ Γ := (le_max_right Γv Γd).trans (le_max_right Γs (max Γv Γd))
  let cap := min κs (min κu spatialCap)
  obtain ⟨r₀, κ, ρ, e, O, hr₀, hκ, hκcap, hρ, hρΓ, he, hθe, hO, hUnary, hConn, hOrd⟩ :=
    ordinary.choose_spec.2 P (hs.trans (min_le_left ..)) θ Γ cap (hθs.trans_le (le_max_left ..)) (hΓs.trans hGs) (lt_min hκs (lt_min hκu hSpatialCap))
  have hΓ : 1 ≤ Γ := hΓs.trans hGs
  have hρ₁ : 1 ≤ ρ := by
    have h := Real.sqrt_le_sqrt hΓ
    rw [Real.sqrt_one] at h
    linarith
  have hWeight (G : ℝ) (hG : G ≤ Γ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
  let A := (24/25 : ℝ)*ρ
  have hA : 0 < A := mul_pos (by norm_num) hρ
  have hFloor' : degreeFloor ≤ A := by
    have h := hWeight Γd hGd
    dsimp only [Γd] at h
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at h
    dsimp [A]
    linarith
  have hSmall (t : ℝ) (ht : t ≤ θ) := (mul_le_mul_of_nonneg_right ht he.le).trans hθe
  have hCost : 0 ≤ nativePositionTorusTrimCost κ := by unfold nativePositionTorusTrimCost; positivity
  have hUn : 512*Γs/(((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGs (by norm_num)) (sq_nonneg _)) hCost).trans hUnary
  have hCn : 64*nativePositionTorusTrimCost κ*θs*e ≤ 3/100 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left θs θv)
      (mul_nonneg (by norm_num) hCost)) he.le).trans hConn
  obtain ⟨C, hC, hStep⟩ := hShell κ ρ e hκ (hκcap.trans (min_le_left ..)) hρ
    (hWeight Γs hGs) he.le (hSmall θs (le_max_left ..)) hUn hCn
  obtain ⟨du, C₀, hdu, hC₀, hInitial⟩ := hSeed κ ρ ((hκcap.trans (min_le_right ..)).trans (min_le_left ..)) hρ₁
  obtain ⟨BU, hBU, hUnit⟩ := selectedNativeTransfer_unitMovingRep P κ ρ
  let d := min rv (min r₀ (min δs (min dv (min du (min δm (min δq δb))))))
  have hd : 0 < d := lt_min hrv (lt_min hr₀ (lt_min hδs (lt_min hdv (lt_min hdu
    (lt_min hδm (lt_min hδq hδb))))))
  let a := ENNReal.ofReal (decay (3/4))
  have ha : a < 1 := by
    change ENNReal.ofReal (decay (3/4)) < 1
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (decay_lt_one (by norm_num))
  let B₀ := ENNReal.ofReal C₀
  let Binit := max B₀ (C*B₀)
  let factor := max C a
  let Q := ENNReal.ofReal K
  let BX := max Binit (max BU (factor * BU))
  let BY := Binit + Q*((factor*BU)*(1-a)⁻¹ + BU)
  have hBinit : Binit < ⊤ := max_lt ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)
  have hF : factor < ⊤ := max_lt hC ENNReal.ofReal_lt_top
  have hInv : (1-a)⁻¹ < ⊤ := (ENNReal.inv_lt_top).mpr (tsub_pos_of_lt ha)
  have hBX : BX < ⊤ := max_lt hBinit (max_lt hBU (ENNReal.mul_lt_top hF hBU))
  have hBY : BY < ⊤ := ENNReal.add_lt_top.mpr ⟨hBinit, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top hF hBU) hInv, hBU⟩)⟩
  refine ⟨d, κ, A, hd, hκ, (hκcap.trans (min_le_right ..)).trans (min_le_right ..),
    hA, hFloor', BX, BY, hBX, hBY, ?_⟩
  intro i w g hg hMultiplier c
  let period (L : ℝ) := c/2*L
  let R₀ (k : ℕ) := ((2 : ℝ)^k)⁻¹
  obtain ⟨hz₀, hVac₀, u, hOrdRows₀, _⟩ := hOrd i
  have hSub : ball (0 : ℂ) d ⊆ ball 0 r₀ := ball_subset_ball (by dsimp [d]; simp)
  have hgn : ‖g‖ < d := mem_ball_zero_iff.mp hg
  have hgδ : ‖g‖ < δs := hgn.trans_le (by dsimp [d]; simp)
  have hgμ : ‖g‖ < δm := hgn.trans_le (by dsimp [d]; simp)
  have hz := hz₀ g (hSub hg)
  have hVac (k : ℕ) := (hVac₀ k).mono fun L hL g hg => hL g (hSub hg)
  have hOrdRows : SelectedOrdinaryUniformReceivingRows (D i) d κ ρ e u :=
    fun k => (hOrdRows₀ k).mono fun L hL g hg => hL g (hSub hg)
  have hLog := hVacLog i d κ ρ e (by dsimp [d]; simp) hκ.le
    (hWeight Γv hGv) (hSmall θv (le_max_right ..)) u hOrdRows
    (fun z hz => hz₀ z (hSub hz)) hVac
  have hR (k : ℕ) : 0 < R₀ k := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT (L : ℝ) (hL : 0 < L) : 0 < period L := mul_pos (packet7InitialRadius_half_pos (D i)) hL
  have hSide : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ period L := by
    have h := (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos (D i))).mpr tendsto_id
    exact (eventually_gt_atTop (0 : ℝ)).and (h.eventually_ge_atTop 1)
  let seedLimit (L : ℝ) (x : (ℤ × ℤ) → Alg (irDim c L)) : Prop :=
    ∀ n u, Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion (D i) g w L N n))
      atTop (𝓝 ((basis _).coord u (x n)))
  let chooseSeed (L : ℝ) : (ℤ × ℤ) → Alg (irDim c L) :=
    if h : ∃ x, seedLimit L x then h.choose else 0
  have hChosen (L : ℝ) (x : (ℤ × ℤ) → Alg (irDim c L)) (hx : seedLimit L x) : chooseSeed L = x := by
    have h : ∃ x, seedLimit L x := ⟨x, hx⟩
    dsimp only [chooseSeed]
    rw [dif_pos h]
    exact nativeUVCalibratedTransferInsertion_limit_unique (D i) g w L h.choose_spec hx
  refine ⟨chooseSeed, ?_, ?_⟩
  · filter_upwards [hInitial i, hSide] with L hUVSeed hSideL
    let window : Window := ⟨D i, L, hSideL.1, 0⟩
    let : Fact (0 < period L) := ⟨hT L hSideL.1⟩
    let : Fact (0 < (1:ℝ)*period L) := ⟨by simpa using hT L hSideL.1⟩
    obtain ⟨x, hZero, hLimit, _, _, _⟩ :=
      hUVSeed hSideL.1 g (ball_subset_ball (by dsimp [d]; simp) hg) w (@hPhi window)
    rw [hChosen L x hLimit]
    exact ⟨hZero, hLimit⟩
  intro j
  have hPull (k : ℕ) := ((hOrdRows k).and (hLog k)).and
    (eventually_nativeColumn_cornerGuards (D i) k (by norm_num : (0 : ℝ) < 1/1000))
  have hPrefix := (Filter.eventually_all_finset (Finset.range (j+1))).2 (fun k _ => hPull k)
  filter_upwards [hInitial i, hSide, hPrefix, hQuarter i,
    hDensity i w g (ball_subset_ball (min_le_left ..) hg) hMultiplier j]
    with L hUVSeed hSideL hData hTurnInitL hQL
  intro hL
  let window : Window := ⟨D i, L, hL, 0⟩
  let : Fact (0 < period L) := ⟨hT L hL⟩
  let : Fact (0 < (1:ℝ)*period L) := ⟨by simpa using hT L hL⟩
  let : Fact (0 < R₀ j * period L) := ⟨mul_pos (hR j) (hT L hL)⟩
  obtain ⟨X₀, hZero, hLimit, hSeedRep, hEvenSeed, hCharSeed⟩ :=
    hUVSeed hL g (ball_subset_ball (by dsimp [d]; simp) hg) w (hPhi window)
  let unit := nativeSourceUnitAtTransfer (D i) g w L
  have hUnitSym (t : ℕ) :
      (∀ n, parityMap _ (unit t n) = unit t n) ∧
      ∀ n z, nativeOrdinaryTranslate c L (period L) z (unit t n) =
        finiteWindowTransferCharacter (period L) z n • unit t n :=
    ⟨parityMap_nativeSourceUnitAtTransfer (D i) g w L t,
      fun n z => nativeOrdinaryTranslate_nativeSourceUnitAtTransfer (D i) g w L t n (period L) z⟩
  have hUnits k (_ : k ≤ j) : NativeMovingMarkedReceivingRep window κ ρ k (unit k) BU := by
    let : Fact (0 < R₀ k * period L) := ⟨mul_pos (hR k) (hT L hL)⟩
    exact hUnit i g w k L hL ((hz k).trans (by norm_num))
  have hReserve : A * Real.sqrt ‖(nativeDivisor (D i) g j)⁻¹‖ ≤ ρ :=
    movingStep_inputReserve (D i) g j (hz j) ρ hρ 1
  have hQL' (t : ℕ) (ht : t ≤ j) : ‖nativeFiniteDensity (D i) g w L t‖ₑ ≤ Q := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hQL t ht)
  rw [hChosen L X₀ hLimit]
  refine movingMasses_carry_fixedVolume window g w κ ρ A j hκ.le hρ hA.le hReserve
    X₀ C a B₀ BU Q ha hZero hQL' hSeedRep hEvenSeed hCharSeed hUnitSym
    (fun t => hMovingSym i g hgμ L hL hSideL.2 t w)
    (hTurnInitL g (ball_subset_ball (by dsimp [d]; simp) hg) w hL hSideL.2)
    (hBirthQuarter i g (hgn.trans_le (by dsimp [d]; simp)) w L hL hSideL.2) hUnits ?_
  intro t ht x m hRep hEven hChar hCharge hTurned
  obtain ⟨⟨hOrdL, hLogL⟩, _, hRT, hModes, hπ⟩ :=
    hData t (Finset.mem_range.mpr (ht.trans (Nat.lt_succ_self j)))
  obtain ⟨hUV, hVacL, hLogL'⟩ := hLogL g hg
  obtain ⟨hMassL, hReadL⟩ := hOrdL g hg
  have hStepAt := hStep i g w t hgδ (hz t) (hz (t+1)) L hL hSideL.2 hRT hModes hπ (u g)
  have hOrdAt := hStepAt hMassL hUV hVacL hLogL' (hReadL (hT L hL))
  have hTransferAt := hOrdAt (@finiteWindowTransferWord_zeroTransfer_eq_paired window)
    (@hPhi window) x m
  exact hTransferAt hRep hEven hChar hCharge hTurned

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
