-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeBirthContactActivity
import TiltedIsing.Impl.Reference.NativeColumnUniformReadout
import TiltedIsing.Impl.Reference.NativeColumnPrice
import TiltedIsing.Impl.Reference.NativeSeedProbeMass
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # The local birth and its first centered remainder -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Given the signed transfer rows of the local unit, both its centered
successor and the zero-lag readout after subtraction of the direct carry
are bounded linearly by the ordinary activity. -/
theorem selectedNativeUnitBirth_mass_and_readout_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      ∃ C : ℝ, 0 ≤ C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ {L : ℝ}, ∀ hL : 0 < L,
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
      let T := c/2*L
      1 < R*T →
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
      Real.pi/T ≤ (1/1000)*(R/2) →
      ∀ {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
        (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l k, (ord.directions 0 l k).length ≤ 2) →
      let A := (24/25 : ℝ)*ρ
      let E := nativeJetFamilyMass (ord.degree 0) T κ A R R (ord.directions 0) U₀
      E < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 →
      let labels := nativeSeedLabels ord (decide (w = 1))
      let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
      let x := nativeSourceUnit D g w L j
      let Y := nativeReceivingRemainder D g w L j x
      nativeChargeMap c L Y = Y →
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y →
      let Q := nativeReceivingLowModeProjection c L (j+1)
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
          (new.directions 1 l) (nativePositionShellRowsT_withContacts labels D g j L U 1 l)))
          (read (Q (nativeReceivingTransfer D g L j x)))) →
      let rows := nativePositionColumnRowsT labels D g w j L U x
      let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
        nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
      let N := ∑' l : {l // ∀ b : NativePositionLocalLabel 1, l ≠ .contact b}, mass l.val
      (∑' l, mass l) ≤ (1 + ENNReal.ofReal (12 * (Real.pi / (T*(R/2))))) * N →
      ((∑' l, mass l) ≤ ENNReal.ofReal C * E) ∧
      ‖nativeBirthColumn D g w L j j‖ₑ ≤ ENNReal.ofReal C * E := by
  obtain ⟨θm, Γm, κm, hθm, hΓm, hκm, hBirth⟩ := selectedPositionTorusColumnBirth_mass_le_of_transferReads P
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hContact⟩ := selectedNativeUnitBirth_contact_enorm_le_of_activity P
  let θ := max θm θc
  let Γ := max Γm Γc
  refine ⟨θ, Γ, min κm κc, hθm.trans_le (le_max_left ..),
    le_trans hΓm (le_max_left ..), lt_min hκm hκc, ?_⟩
  intro κ ρ hκ hcap hρ hρΓ
  have hΓρ (G : ℝ) (hG : G ≤ Γ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
  obtain ⟨K, hK, hC⟩ := hContact κ ρ hκ (hcap.trans (min_le_right ..)) hρ (hΓρ Γc (le_max_right ..))
  let A := (24/25 : ℝ)*ρ
  let B := (1 + ENNReal.ofReal (12 * (1/1000))) *
    (64 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θm *
      ENNReal.ofReal (A^2 / (s.val/2)))
  let H := ENNReal.ofReal ((201/200) * (s.val/2)) *
    (K + ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (12*(1/1000)) * B))
  have hB : B < ⊤ := by dsimp only [B]; finiteness
  have hH : H < ⊤ := by
    dsimp only [H]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨hK, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)⟩)
  let C := (max B H).toReal
  have hCB : B ≤ ENNReal.ofReal C := by
    dsimp only [C]
    rw [ENNReal.ofReal_toReal (max_lt hB hH).ne]
    exact le_max_left ..
  have hCH : H ≤ ENNReal.ofReal C := by
    dsimp only [C]
    rw [ENNReal.ofReal_toReal (max_lt hB hH).ne]
    exact le_max_right ..
  refine ⟨C, ENNReal.toReal_nonneg, ?_⟩
  intro i g w j D c R hz hz' L hL _ _ _ T hRT hModes hπ I ord U₀ hDirs _ E hE hAct
    labels U x Y hCharge hTurn Q a new hRaw rows mass N hCorner
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hA : 0 < A := by dsimp [A]; positivity
  have hWin := lintegral_torusSteinerWeight_lt_top_of_familyMass (ord.degree 0) T κ A R hA hR
    (ord.directions 0) U₀ hE
  have hReserve := (nativeColumn_workingWeight_reserves hρ.le (zero_le_one.trans hΓm)
    (hΓρ Γm (le_max_left ..))).2.1
  have hM := @hBirth i g w j hz hz' L hL inferInstance inferInstance inferInstance κ ρ A
    hκ (hcap.trans (min_le_left ..)) hρ hReserve hRT hModes hπ I ord U₀ hDirs hWin hE
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θm θc)) le_rfl).trans hAct) hCharge hTurn hRaw
  have hM' : (∑' l, mass l) ≤ B*E := hM.trans_eq (by
    change (1 + ENNReal.ofReal (12*(1/1000))) *
      (64 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θm *
        ENNReal.ofReal (A^2 / (c/2*(packet7C3Parameters D).sqrtDisc)) * E) = B*E
    rw [show c/2*(packet7C3Parameters D).sqrtDisc = s.val/2 from nativeColumn_selected_scale P i,
      ← mul_assoc])
  have hN : N ≤ B*E := by
    apply le_trans ?_ hM'
    exact ENNReal.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => zero_le) (fun _ => le_rfl) ENNReal.summable
  have hMesh : Real.pi / (T*(R/2)) ≤ 1/1000 := by
    rw [div_mul_eq_div_div, div_le_iff₀ (half_pos hR)]
    exact hπ
  let u := nativeSourceUnitAtomAmplitude D g (j+1)
  let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
    (nativePositionTrimGeometryT T R hR) (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1
      (nativePositionLocalPairColors (decide (w = 1))) - nativeCarry D j g * u
  have hα : ‖α‖ₑ ≤ K*E := @hC i g w j hz hz' L hL inferInstance inferInstance inferInstance hRT
    I ord U₀ hDirs hE ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θm θc)) le_rfl).trans hAct)
  have hErr := nativeBirthColumn_self_contactError_enorm_le labels D g w j L κ ρ
    (Real.pi / (T*(R/2))) hρ U (hN.trans_lt (ENNReal.mul_lt_top hB hE)) hCorner
  have hProd : ‖nativeBirthColumn D g w L j j * u‖ₑ ≤
      (K + ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (12*(1/1000)) * B)) * E := by
    let p := nativeBirthColumn D g w L j j * u
    have he : p = α - (α-p) := by ring
    change ‖p‖ₑ ≤ _
    calc
      _ = ‖α - (α-p)‖ₑ := congrArg enorm he
      _ ≤ ‖α‖ₑ + ‖α-p‖ₑ := enorm_sub_le
      _ ≤ K*E + ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (12*(1/1000)) * (B*E)) :=
        add_le_add hα (hErr.trans (mul_le_mul' le_rfl (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMesh (by norm_num))) hN)))
      _ = _ := by simp only [mul_assoc, add_mul]
  have hne : u ≠ 0 := nativeSourceUnitAtomAmplitude_ne_zero D g (j+1)
    (nativeDivisor_ne_zero_of_stepRatio_le D g (j+1) (hz'.trans (by norm_num)))
  have hinv := nativeSourceUnitAtomAmplitude_inv_norm_le_of_smallStepRatio D g (j+1) hz'
  have hinv' := hinv.trans_eq (congrArg ((201/200 : ℝ) * ·) (nativeColumn_selected_scale P i))
  refine ⟨hM'.trans (mul_le_mul' hCB le_rfl), ?_⟩
  calc
    _ = ‖u⁻¹‖ₑ * ‖nativeBirthColumn D g w L j j * u‖ₑ := by
      rw [← enorm_mul, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
    _ ≤ H * E := by
      dsimp only [H]
      rw [mul_assoc]
      rw [← ofReal_norm, norm_inv]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hinv') hProd
    _ ≤ _ := mul_le_mul' hCH le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
