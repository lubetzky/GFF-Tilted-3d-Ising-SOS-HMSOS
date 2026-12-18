-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnEvolution
public import TiltedIsing.Impl.Reference.NativeColumnPrice
public import TiltedIsing.Impl.Reference.PositionTorusTrack
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.PositionShellCarrier
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import Mathlib.Tactic

/-! # Masked reads and corner mass for one actual marked transfer -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Finite noncontact mass suffices for the signed transfer rows.
The centred rows then give the actual successor reads and satisfy
the corner bound at the period's own mesh fraction. -/
theorem selectedPositionColumn_centeredReads_and_cornerMass_of_noncontact
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := c/2*L
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ (L : ℝ) (hL : 0 < L),
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ ρ : ℝ),
      0 < κ → κ ≤ κ₀ → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ → 1 ≤ T L →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
        (x : Alg (irDim c L)),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      let M (m : Fin 2) := nativeJetFamilyMass (labels.degree m) (T L) κ ρ R R (labels.directions m) (U m)
      (∀ m, M m < ⊤) → ENNReal.ofReal θ * M 0 ≤ 1/2 →
      parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L (T L) z x = x) →
      let X := nativePositionTorusTrackTarget D g 1 0 j L 0
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let Q := nativeReceivingLowModeProjection c L j
      (∀ (m : Fin 2) v, HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors m l) (labels.directions m l) (U m l))))
        ((basis _).coord v (Q (if m = 0 then X else x)))) →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionColumnRowsT labels D g w j L U x
      let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
        nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
      let N := ∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
        ∀ b : NativePositionLocalLabel 1, l ≠ .contact b}, mass l.val
      N < ⊤ →
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
      Real.pi / (T L * (R/2)) ≤ 1 →
      let y := nativeReceivingRemainder D g w L j x
      nativeChargeMap c L y = y →
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL y = (Complex.I * ((w : ℤ) : ℂ)) • y →
      let Q' := nativeReceivingLowModeProjection c L (j+1)
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q' z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
          (new.colors 1 l) (new.directions 1 l)
          (nativePositionShellRowsT_withContacts labels D g j L U 1 l)))
          (read (Q' (nativeReceivingTransfer D g L j x)))) ∧
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q' z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
          (new.colors 1 l) (new.directions 1 l) (rows 1 l))) (read (Q' y))) ∧
      (∑' l, mass l) ≤ (1 + ENNReal.ofReal (12 * (Real.pi / (T L * (R/2))))) * N := by
  obtain ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, hTransfer⟩ :=
    selectedPositionTorusShellRows_succ_transferReads P
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g w j D c R T hg hz hz' L hL _ _ _ κ ρ hκ hcap hρ hρΓ hSide I labels U x
    hDirs M hM hSmall hx hTranslate X hUV hVac hLog a Q hReads new rows mass N hN hCorners hMesh
    y hCharge hTurn Q'
  let A := (24/25 : ℝ)*ρ
  have hA : 0 < A := by dsimp only [A]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hWin (m l) := lintegral_torusSteinerWeight_lt_top_of_familyMass (labels.degree m)
    (T L) κ ρ R hρ hR (labels.directions m) (U m) (hM m) l
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let price (m : Fin 2) := nativeJetFamilyMass (labels.degree m) (T L) κ A R R (labels.directions m)
    (fun l => d m^(labels.degree m l/2) • U m l)
  have hPrice (m : Fin 2) : price m ≤ M m := by
    have hd : A * Real.sqrt ‖d m‖ ≤ ρ := by
      by_cases hm : m = 0
      · simp only [d, if_pos hm, norm_one, Real.sqrt_one, mul_one]
        dsimp only [A]
        linarith only [hρ]
      · rw [show d m = (nativeDivisor D g j)⁻¹ from if_neg hm]
        exact nativeColumn_workingWeight_mul_sqrt_divisor_le hρ.le
          (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz)
    exact nativePosition_scaledInputFamilyMass_le_of_degreeReserve (labels.degree m) (labels.even m)
      (labels.directions m) (T L) κ R A ρ hA.le (d m) hd (U m)
  let raw := nativePositionShellRowsT_withContacts labels D g j L U
  let α (m) (l : NativePositionLocalLabel m) := nativePositionShellTaylorContacts labels
    (nativePositionShellGeometryT D g j L) (nativePositionTrimGeometryT (T L) R hR)
    (nativeDivisor D g j) (nativeDivisor D g (j+1)) U m l -
    nativePositionKineticContacts D g (j+1) m l
  let rawMass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
    nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l) (raw 1 l)
  have hRawNon : (∑' l : {l // ∀ b : NativePositionLocalLabel 1, l ≠ .contact b},
      rawMass l.val) = N := by
    apply tsum_congr
    intro l
    dsimp only [rawMass, mass, raw, rows]
    rw [nativePositionColumnRowsT_eq_of_ne_active labels D g w j L U x l.val (l.property _)]
  have hRaw : nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2) (new.directions 1)
      (raw 1) < ⊤ := by
    as_aux_lemma =>
      change (∑' l, rawMass l) < ⊤
      rw [nativePositionShellLabel_tsum_noncontact labels 1 rawMass] at hRawNon
      rw [nativePositionShellLabel_tsum labels 1 rawMass, ← add_assoc, hRawNon]
      apply ENNReal.add_lt_top.mpr
      refine ⟨hN, ?_⟩
      have h := nativePositionContactAtoms_torus_mass_lt_top nativePositionLocalWordLabels α 1
        (T L) κ ρ (R/2)
      refine lt_of_eq_of_lt (tsum_congr fun l => ?_) h
      change nativeJetMass (T L) κ ρ (R/2) (R/2)
        (nativePositionLocalWordLabels.directions 1 l) (VectorMeasure.dirac 0 (α 1 l)) = _
      rfl
  have hAbs m v := summable_maskedCoord_of_mass (labels.degree m) (labels.positive m)
    c L (T L) κ ρ R j hκ.le hρ hR a (labels.colors m) (labels.directions m)
    (hDirs m) (U m) (hM m) v
  have hGram := (nativeColumn_workingWeight_reserves hρ.le (zero_le_one.trans hΓ) hρΓ).2.2
  have hRes : A/2 + 4*Real.sqrt Γ ≤ A := by dsimp only [A]; linarith only [hρΓ, hρ]
  have hLog' : Summable (fun n => ‖scalarPart (stepLogCoefficient
      (nativeReceivingCovariance D g L j) (substitute (gmt20NativeShellInput (packet7C3Parameters D)
        c L (nativeStepRatio D g j) (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
          c packet7Gaussian g j L))) n)‖) := by
    simpa only [X, nativePositionTorusTrackTarget, ite_true, Nat.zero_add] using hLog
  have hRes₀ : A/2 + A/4 ≤ A := by linarith only [hA]
  have hActivity : ENNReal.ofReal θ * price 0 ≤ 1/2 :=
    ((mul_le_mul' le_rfl (hPrice 0)).trans hSmall)
  have hTransfer' := @hTransfer i g j hg (hz.trans (by norm_num)) L hL
    inferInstance inferInstance inferInstance κ hκ hcap I labels U (A/2) A
    (half_pos hA) hA hRes₀ hGram hRes hDirs hWin
  have hFinite (m : Fin 2) : price m < ⊤ := (hPrice m).trans_lt (hM m)
  have hTransfer'' := hTransfer' hFinite hActivity ρ hρ hRaw x hx hTranslate hSide hUV hVac hLog'
  have hRep := hTransfer'' (hAbs 0)
    (fun v => by simpa only [X, nativePositionTorusTrackTarget, ite_true, Nat.zero_add] using hReads 0 v)
    (hAbs 1) (fun v => by simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false] using hReads 1 v)
  have hMesh' : Real.pi / T L ≤ (Real.pi / (T L * (R/2))) * (R/2) := by
    have heq := congrArg (fun u : ℝ => u * (R/2)) (div_mul_eq_div_div Real.pi (T L) (R/2))
    rw [div_mul_cancel₀ _ (half_pos hR).ne'] at heq
    exact heq.symm.le
  refine ⟨hRep, fun read hread => nativePositionColumnRowsT_hasSum_of_transferReads
    labels D g w j L hL U x read hread (hRep read hread), ?_⟩
  exact nativePositionColumnRowsT_mass_le_of_noncontactBudget labels D g w j L hL κ ρ
    _ hκ.le hρ hMesh U x hCorners hMesh' hz' hCharge hTurn hRep hN le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
