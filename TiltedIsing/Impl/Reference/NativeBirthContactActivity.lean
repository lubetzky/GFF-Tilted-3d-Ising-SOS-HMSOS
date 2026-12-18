-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnBirthReadout
import TiltedIsing.Impl.Reference.NativeColumnConnectedRead
import TiltedIsing.Impl.Reference.NativeColumnUniformReadout
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # The interacting contact of the actual local birth -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At the local birth, the direct carry cancels exactly. The remaining
signed contact is bounded linearly by the finite ordinary activity. -/
theorem selectedNativeUnitBirth_contact_enorm_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
      let T := c/2*L
      1 < R*T →
      ∀ {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
        (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l k, (ord.directions 0 l k).length ≤ 2) →
      let A := (24/25 : ℝ)*ρ
      let E := nativeJetFamilyMass (ord.degree 0) T κ A R R (ord.directions 0) U₀
      E < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 →
      let labels := nativeSeedLabels ord (decide (w = 1))
      let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
      let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
        (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1
          (nativePositionLocalPairColors (decide (w = 1)))
      ‖α - nativeCarry D j g * nativeSourceUnitAtomAmplitude D g (j+1)‖ₑ ≤ C * E := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hContact⟩ :=
    selectedPositionTorusMarkedConnectedContact_enorm_le_of_activity P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hcapκ hρ hρΓ
  let A := (24/25 : ℝ)*ρ
  let C := ENNReal.ofReal (((A/2)^2)⁻¹) *
    (8 * ENNReal.ofReal θ * ENNReal.ofReal (A^2 / (s.val/2)))
  refine ⟨C, by dsimp [C]; finiteness, ?_⟩
  intro i g w j D c R hz hz' L hL _ _ _ T hRT I ord U₀ hDirs _ E hE hActivity labels U α
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRes : A/2 + 4*Real.sqrt Γ ≤ A := by dsimp [A]; linarith only [hρΓ, hρ]
  have hd := nativeDivisor_ne_zero_of_stepRatio_le D g j (hz.trans (by norm_num))
  have hd' := nativeDivisor_ne_zero_of_stepRatio_le D g (j+1) (hz'.trans (by norm_num))
  let u := nativeSourceUnitAtomAmplitude D g j
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let e (m : Fin 2) (l : nativeSeedIndex (I 0) m) :=
    nativeJetMass T κ A R R (labels.directions m l) (d m ^ (labels.degree m l/2) • U m l)
  have hE₀ : (∑' l, e 0 l) = E := by
    simp only [e, d, ite_true, one_pow, one_smul] <;> rfl
  have hUnit : (∑' l, e 1 l) = ENNReal.ofReal (A^2 / (s.val/2)) := by
    rw [show (∑' l, e 1 l) = e 1 PUnit.unit from (hasSum_unique (fun l : PUnit => e 1 l)).tsum_eq,
      ← nativeColumn_selected_scale P i]
    exact nativeSourceUnitAtom_activity D g j hd T κ A R hR
  have hWin (m : Fin 2) l :
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U m l).variation) < ⊤ := by
    fin_cases m
    · exact lintegral_torusSteinerWeight_lt_top_of_familyMass (ord.degree 0) T κ A R hA hR
        (ord.directions 0) U₀ hE l
    · change (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y)
        ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) u).variation) < ⊤
      rw [show (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y)
        ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) u).variation) = ‖u‖ₑ from
        lintegral_torusSteinerWeight_dirac_zero ⟨.inr 0⟩ T κ R u]
      exact enorm_lt_top
  let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
  let row (r : ℕ) (p : NativePositionShellTuple (nativeSeedIndex (I 0)) 1 r) :=
    nativePositionConnectedContactRowT labels D g j L b U p
  have hConn := @hContact i g j (hz.trans (by norm_num)) L hL inferInstance inferInstance inferInstance
    κ hκ hcapκ _ labels U (nativeSeedLabels_directions_length_le ord _ hDirs) (A/2) A
    (half_pos hA) hRes hWin (by change ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2; rwa [hE₀]) b
  change (∑' n : ℕ, ∑' h : nativeSeedIndex (I 0) 1, ∑' p : Fin (n+1) → nativeSeedIndex (I 0) 0,
    ∑' K, ‖row (n+1) (nativePositionRootedTuple h p) K‖ₑ) ≤
      ENNReal.ofReal (((A/2)^2)⁻¹) * (8 * ENNReal.ofReal θ * (∑' l, e 1 l) * ∑' l, e 0 l)
    at hConn
  rw [hUnit, hE₀, ← mul_assoc] at hConn
  let term (n : ℕ) := ∑' p : NativePositionShellTuple (nativeSeedIndex (I 0)) 1 (n+1), ∑' K, row (n+1) p K
  have hTerms : (∑' n, ‖term n‖ₑ) ≤ C * E := by
    refine le_trans ?_ hConn
    apply ENNReal.tsum_le_tsum
    intro n
    refine enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum fun _ =>
      enorm_tsum_le_tsum_enorm).trans_eq ?_)
    rw [← (nativePositionRootedTupleEquiv (I := nativeSeedIndex (I 0)) 1 (n+1)).tsum_eq,
      ENNReal.tsum_prod']
    rfl
  have hSum : Summable term := Summable.of_norm (tsum_enorm_ne_top_iff_summable_norm.mp
    (hTerms.trans_lt (ENNReal.mul_lt_top (by dsimp [C]; finiteness) hE)).ne)
  rw [nativePositionUnitBirth_contact_sub_carry ord D g w j L hRT hd hd' U₀ hSum]
  exact enorm_tsum_le_tsum_enorm.trans hTerms

end TiltedIsing.Impl.Reference.Packet7R1
