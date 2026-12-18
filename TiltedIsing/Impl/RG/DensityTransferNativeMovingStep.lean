-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingRep
public import TiltedIsing.Impl.RG.DensityTransferRawMass
import TiltedIsing.Impl.Reference.PositionShellStepReads
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import Mathlib.Tactic

/-! # One selected moving marked step with a numerical mass bound -/

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem movingStep_inputReserve (D : AdaptedInfraredCutoffData) (g : ℂ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/201) (ρ : ℝ) (hρ : 0 < ρ) (k : Fin 2) :
    let d : ℂ := if k = 0 then 1 else (nativeDivisor D g j)⁻¹
    ((24/25 : ℝ)*ρ) * Real.sqrt ‖d‖ ≤ ρ := by
  intro d
  fin_cases k
  · change ((24/25 : ℝ)*ρ) * Real.sqrt ‖(1 : ℂ)‖ ≤ ρ
    simp only [norm_one, Real.sqrt_one, mul_one]
    linarith
  · have h : Real.sqrt ‖(nativeDivisor D g j)⁻¹‖ ≤ 25/24 := by
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,
        (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz).trans (by norm_num)⟩
    change ((24/25 : ℝ)*ρ) * Real.sqrt ‖(nativeDivisor D g j)⁻¹‖ ≤ ρ
    calc
      _ ≤ ((24/25 : ℝ)*ρ) * (25/24) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

/-- The native centered column bound acts on the zero-transfer fibre,
while the selected signed shell reads carry all transfers on the very
same labels. The outgoing projection subtracts the zero-transfer probe. -/
theorem selectedNativeMovingMarkedReceivingRep_step_of_finiteMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧ 0 < δ ∧
    ∀ κ ρ e : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      0 ≤ e → θ*e ≤ 1/2 →
      512*Γ/(((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 →
      64*nativePositionTorusTrimCost κ*θ*e ≤ 3/100 →
    ∃ C B : ℝ≥0∞, C < ⊤ ∧ B < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ (L : ℝ) (hL : 0 < L),
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
      let T := c/2*L
      1 ≤ T → 1 < R*T →
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
      Real.pi/T ≤ (1/1000)*(R/2) →
      let window : Window := ⟨D, L, hL, 0⟩
      ∀ {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
        (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l k, (ord.directions 0 l k).length ≤ 2) →
      nativeJetFamilyMass (ord.degree 0) T κ ρ R R (ord.directions 0) U₀ ≤ ENNReal.ofReal e →
      let X := nativePositionTorusTrackTarget D g 1 0 j L 0
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      let Q := nativeReceivingLowModeProjection c L j
      let a : ℂ := (Real.sqrt ((c/2)^3*(packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
          (ord.colors 0 l) (ord.directions 0 l) (U₀ l))) (read (Q X))) →
      (∀ {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
        (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
        finiteWindowTransferWord window β dirs (fun _ => 0) U =
          nativeSuccessorPairedJetWord c L T a β dirs U) →
      (∀ {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
        (n : ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (u : Finset (Fin (4*irDim c L))), (¬∀ l ∈ u, InPhiBlock l) →
        (basis _).coord u (finiteWindowTransferWord window β dirs (fun _ => n) U) = 0) →
      ∀ (x : (ℤ × ℤ) → Alg (irDim c L)) (m : ℝ≥0∞),
      NativeMovingMarkedReceivingRep window κ ρ j x m →
      (∀ n, parityMap _ (x n) = x n) →
      (∀ n z, nativeOrdinaryTranslate c L T z (x n) = finiteWindowTransferCharacter T z n • x n) →
      let transfer := nativeReceivingTransfer D g L j
      let probe := nativeOutgoingProbe D g w L (j+1) (transfer (x 0))
      let y n := transfer (x n) - probe • nativeSourceUnitAtTransfer D g w L (j+1) n
      nativeChargeMap c L (y 0) = y 0 →
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (y 0) = (Complex.I * ((w : ℤ) : ℂ)) • y 0 →
      NativeMovingMarkedReceivingRep window κ ρ (j+1) y
        ((if j = 0 then C else ENNReal.ofReal (decay (3/4)))*m) ∧ ‖probe‖ₑ ≤ B*m := by
  classical
  obtain ⟨θn, Γn, κn, δn, hθn, hΓn, hκn, hδn, hNeutralStep⟩ :=
    selectedPositionColumn_boundedStep_of_finiteMass P
  obtain ⟨θa, Γa, κa, δm, hθa, hΓa, hκa, hδm, hActivity⟩ :=
    selectedNativeTransferShell_maskedHasSum_of_activity P
  let θ := max θn θa
  let Γ := max Γn Γa
  let cap := min κn κa
  refine ⟨θ, Γ, cap, min δn δm, hθn.trans_le (le_max_left ..), hΓn.trans (le_max_left ..),
    lt_min hκn hκa, lt_min hδn hδm, ?_⟩
  intro κ ρ e hκ hcap hρ hρΓ he hθe hUnary hConn
  have hSmall (t : ℝ) (ht : t ≤ θ) := (mul_le_mul_of_nonneg_right ht he).trans hθe
  have hRange (G : ℝ) (hG : G ≤ Γ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
  obtain ⟨C, B, hC, hB, hStep⟩ := hNeutralStep κ ρ e hκ (hcap.trans (min_le_left ..)) hρ
    (hRange Γn (le_max_left ..)) he (hSmall θn (le_max_left ..))
  refine ⟨C, B, hC, hB, ?_⟩
  intro i g w j D c R hg hz hz' L hL _ _ _ T hSide hRT hModes hπ window I ord U₀
    hDirs₀ hM₀ X hUV hVac hLog Q a hOrd hPaired hPhi x m hRep hx hChar transfer probe y hCharge hTurn
  obtain ⟨J, marked, U₁, hDirs₁, hAtom, hFin, hM₁, hRows₁⟩ := hRep
  let labels := nativeColumnLabels ord marked
  let U := nativeColumnWords ord marked U₀ U₁
  have hDirs (k : Fin 2) : ∀ v l, (labels.directions k v l).length ≤ 2 := by
    fin_cases k
    · exact hDirs₀
    · exact hDirs₁
  rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T)] at hFin hM₁
  have hQ₀ v := hasSum_maskedCoord_of_maskedReads c L j _ _ hOrd v
  have hY₀ v := hRows₁ 0 v
  simp_rw [hPaired] at hY₀
  have hRead₀ k v : HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord
      c L T a (labels.colors k l) (labels.directions k l) (U k l)))) (
      (basis _).coord v (Q (if k = 0 then X else x 0))) := by
    fin_cases k
    · exact hQ₀ v
    · exact hY₀ v
  have hNeutral z : nativeOrdinaryTranslate c L T z (x 0) = x 0 := by
    simpa [finiteWindowTransferCharacter] using hChar 0 z
  have hLocal : y 0 = nativeReceivingRemainder D g w L j (x 0) := by
    dsimp only [y, probe, transfer]
    rw [nativeSourceUnitAtTransfer_zero]
    rfl
  let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let raw := nativePositionShellRowsT_withContacts labels D g j L U
  let rows := nativePositionColumnRowsT labels D g w j L U (x 0)
  let M₁ := nativeJetFamilyMass (labels.degree 1) T κ ρ R R (labels.directions 1) (U 1)
  let M' := nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1)
  have hNcharge : nativeChargeMap c L (nativeReceivingRemainder D g w L j (x 0)) =
      nativeReceivingRemainder D g w L j (x 0) := by
    rw [← hLocal]
    exact hCharge
  have hNturn : packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL
      (nativeReceivingRemainder D g w L j (x 0)) =
      (Complex.I * ((w : ℤ) : ℂ)) • nativeReceivingRemainder D g w L j (x 0) := by
    rw [← hLocal]
    exact hTurn
  have hNumerical : M' ≤ C*M₁ ∧ ‖probe‖ₑ ≤ B*M₁ ∧
      (0 < j → 512*Γn/(((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 →
        64*nativePositionTorusTrimCost κ*θn*e ≤ 3/100 →
        M' ≤ ENNReal.ofReal (decay (3/4)) * M₁) := by
    as_aux_lemma =>
      obtain ⟨_, hCentered, hProbe, _, _, hSharp⟩ := @hStep i g w j (hg.trans_le (min_le_left ..))
        hz hz' L hL inferInstance inferInstance inferInstance hSide hRT hModes hπ _
        labels U (x 0) hDirs hAtom hM₀ hFin (hx 0) hNeutral hUV hVac hLog hRead₀ hNcharge hNturn
      exact ⟨hCentered, hProbe, hSharp⟩
  obtain ⟨hCentered, hProbe, hSharp⟩ := hNumerical
  let cap₁ := (if j = 0 then C else ENNReal.ofReal (decay (3/4))) * m
  have hRate :
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1)
        (nativePositionColumnRowsT labels D g w j L U (x 0) 1) ≤ cap₁ := by
    as_aux_lemma =>
      dsimp only [cap₁]
      split_ifs with hj
      · exact hCentered.trans (mul_le_mul' le_rfl hM₁)
      · have hCost : 0 ≤ nativePositionTorusTrimCost κ := by
          unfold nativePositionTorusTrimCost
          positivity
        have hΓle : Γn ≤ Γ := le_max_left ..
        have hθle : θn ≤ θ := le_max_left ..
        have hUn : 512*Γn/(((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 :=
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΓle (by norm_num)) (sq_nonneg _)) hCost).trans hUnary
        have hCo : 64*nativePositionTorusTrimCost κ*θn*e ≤ 3/100 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθle
            (mul_nonneg (by norm_num) hCost)) he).trans hConn
        exact (hSharp (Nat.pos_of_ne_zero hj) hUn hCo).trans (mul_le_mul' le_rfl hM₁)
  have hOut :
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (raw 1) < ⊤ :=
    (nativePositionShellRowsT_rawMass_le_centered_add_unit labels D g w j L κ ρ U (x 0)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hCentered.trans_lt (ENNReal.mul_lt_top hC hFin),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top⟩)
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hFinite k :
      nativeJetFamilyMass (labels.degree k) T κ ρ R R (labels.directions k) (U k) < ⊤ := by
    fin_cases k
    · exact hM₀.trans_lt ENNReal.ofReal_lt_top
    · exact hFin
  have hSpatial k v := lintegral_torusSteinerWeight_lt_top_of_familyMass (labels.degree k)
    T κ ρ R hρ hR (labels.directions k) (U k) (hFinite k) v
  let A₀ := (24/25 : ℝ)*ρ
  let a₀ := ρ/2
  let d (k : Fin 2) : ℂ := if k = 0 then 1 else (nativeDivisor D g j)⁻¹
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have ha₀ : 0 < a₀ := half_pos hρ
  have hReserve k : A₀ * Real.sqrt ‖d k‖ ≤ ρ :=
    movingStep_inputReserve D g j hz ρ hρ k
  have hInput k := nativePosition_scaledInputFamilyMass_le_of_degreeReserve (labels.degree k)
    (labels.even k) (labels.directions k) T κ R A₀ ρ hA₀.le (d k) (hReserve k) (U k)
  have hSpace : a₀ + A₀/4 ≤ A₀ := by dsimp [a₀, A₀]; linarith
  have hGa := hRange Γa (le_max_right ..)
  have hGram : Γa ≤ (A₀/4)^2 := by
    have h : Real.sqrt Γa ≤ A₀/4 := by dsimp [A₀]; linarith
    calc
      Γa = (Real.sqrt Γa)^2 := (Real.sq_sqrt (zero_le_one.trans hΓa)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hDegree : a₀ + 4*Real.sqrt Γa ≤ A₀ := by dsimp [a₀, A₀]; linarith
  have hAct : ENNReal.ofReal θa * ENNReal.ofReal e ≤ 1/2 := by
    rw [← ENNReal.ofReal_mul hθa.le]
    exact (ENNReal.ofReal_le_ofReal (hSmall θa (le_max_right ..))).trans_eq
      (by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; simp)
  have hCore (n : ℤ × ℤ) k v : HasSum (fun l => (basis _).coord v (Q (finiteWindowTransferWord
      window (labels.colors k l) (labels.directions k l) (fun _ => n) (U k l))))
      ((basis _).coord v (Q (if k = 0 then X else x n))) := by
    fin_cases k
    · have hzq : (fun _ : Fin 0 => n) = fun _ => (0 : ℤ × ℤ) := Subsingleton.elim _ _
      simp_rw [hzq, hPaired]
      exact hQ₀ v
    · exact hRows₁ n v
  let A := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j)
    (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j L)
  have hX : X = A := by simp only [X, A, c, nativePositionTorusTrackTarget, ite_true, Nat.zero_add]
  have hLogA : Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
      (substitute A) n)‖) := hX ▸ hLog
  have hCoreA (n : ℤ × ℤ) k v : HasSum (fun l => (basis _).coord v (Q (finiteWindowTransferWord
      window (labels.colors k l) (labels.directions k l) (fun _ => n) (U k l))))
      ((basis _).coord v (Q (if k = 0 then A else x n))) := hX ▸ hCore n k v
  let Q' := nativeReceivingLowModeProjection c L (j+1)
  have hRaw (n : ℤ × ℤ) (v : Finset (Fin (4*irDim c L))) :
      HasSum (fun l => (basis _).coord v (Q' (finiteWindowTransferWord window
        (new.colors 1 l) (new.directions 1 l) (fun _ => n) (raw 1 l))))
        ((basis _).coord v (Q' (transfer (x n)))) := by
    exact hActivity i g j (hg.trans_le (min_le_right ..)) (hz.trans (by norm_num))
      L hL κ ρ a₀ A₀ hκ (hcap.trans (min_le_right ..)) hρ ha₀ hA₀ hSpace hGram hDegree
      labels U hDirs n (x n) (hx n) hSide (hChar n) (fun l v hv => hPhi _ _ _ _ _ hv)
      (hCoreA n) hUV hVac hLogA hOut hSpatial (fun k => (hInput k).trans_lt (hFinite k))
      ((mul_le_mul' le_rfl ((hInput 0).trans hM₀)).trans hAct) v
  have hOutFin :
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1)
        (nativePositionColumnRowsT labels D g w j L U (x 0) 1) < ⊤ :=
    hCentered.trans_lt (ENNReal.mul_lt_top hC hFin)
  obtain ⟨I', labels', U', hDirs', hAtom', hFinite', hMass', hReads'⟩ :=
    nativeMovingMarkedReceivingRep_succ_of_transferReads labels window g w j κ ρ
      U hDirs x _ hOutFin le_rfl hRaw
  exact ⟨⟨I', labels', U', hDirs', hAtom', hFinite', hMass'.trans hRate, hReads'⟩,
    hProbe.trans (mul_le_mul' le_rfl hM₁)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
