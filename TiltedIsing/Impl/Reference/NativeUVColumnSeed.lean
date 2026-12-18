-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVWordReconstruction
public import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.Reference.NativeContactProbeGain
import Mathlib.Tactic

/-! # Centering the initial marked words on the native probe -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Centring a representing UV family appends one signed density atom.
Its mass is at most twice the original family's mass, with the same
normalization and no volume-dependent factor. -/
theorem nativeUVColumnSeed_centered_of_signedWords
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g 0 ≠ 0)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < (1 : ℝ)*((packet7InitialRadius D/2)*L))]
    (hπ : Real.pi / ((packet7InitialRadius D/2)*L) ≤ 1)
    (H : Alg (irDim (packet7InitialRadius D) L))
    (μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let T := (c/2)*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)
    let M := nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1 (fun _ _ => []) μ
    M < ⊤ →
    (∀ u, HasSum (fun l => (basis _).coord u (Y l)) ((basis _).coord u H)) →
    let p := nativeOutgoingProbe D g w L 0 H
    let γ := -(p * nativeSourceUnitAtomAmplitude D g 0)
    let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ
    let Y₀ := nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
      (fun _ => []) atom
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      HasSum (Sum.elim (fun l => read (Y l)) (fun _ : Unit => read Y₀))
        (read (H - p • nativeSourceUnit D g w L 0))) ∧
    M + nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => []) atom ≤ 3*M := by
  classical
  intro c T a Y M hM hcoords p γ atom Y₀
  let finite (l : NativeUVMarkedIndex) : IsFiniteMeasure (μ l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ 1 1 hκ hρ zero_lt_one
      (by have := l.1.property.1; omega) (fun _ => []) (μ l) ((ENNReal.le_tsum l).trans_lt hM)
  have hRead (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
      HasSum (fun l => read (Y l)) (read H) := by
    have he (Z : Alg (irDim c L)) :
        read Z = ∑ u, (basis _).coord u Z * read (basis _ u) := by
      conv_lhs => rw [← (basis (irDim c L)).sum_repr Z]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    have hs := hasSum_sum (s := Finset.univ) fun u _ => (hcoords u).mul_right (read (basis _ u))
    simpa only [← he] using hs
  have hY₀ : Y₀ = -(p • nativeSourceUnit D g w L 0) := by
    rw [← nativeSourceUnitAtomWord_eq D g w hL 0]
    simp only [Y₀, atom]
    rw [nativeSuccessorPairedJetWord_markedPairAtom c L T hL.ne' a w,
      nativeSuccessorPairedJetWord_markedPairAtom c L T hL.ne' a w, smul_smul, ← neg_smul]
    congr 1
    dsimp only [γ]
    ring
  refine ⟨fun read => ?_, ?_⟩
  · let F := Sum.elim (fun l => read (Y l)) (fun _ : Unit => read Y₀)
    have hLeft : HasSum (F ∘ Sum.inl) (read H) := hRead read
    have hRight : HasSum (F ∘ Sum.inr) (read Y₀) := by
      change HasSum (fun _ : Unit => read Y₀) (read Y₀)
      exact hasSum_single () fun _ h => absurd (Subsingleton.elim _ _) h
    have hTarget : read (H - p • nativeSourceUnit D g w L 0) = read H + read Y₀ := by
      rw [hY₀, map_sub, map_neg, sub_eq_add_neg]
    rw [hTarget]
    exact hLeft.sum hRight
  · have hProbe := nativeOutgoingProbe_hasSum_enorm_le_familyMass D g w L T hn 0 a
      (fun l : NativeUVMarkedIndex => l.1.val) (fun l => l.2.2) (fun _ _ => []) μ T κ ρ 1 1
      hκ hρ zero_lt_one hπ (hRead (nativeOutgoingProbe D g w L 0))
    have hγ : ‖γ‖ₑ ≤ ENNReal.ofReal (2 / ρ^2) * M := by
      have he := nativeSourceUnitAtomAmplitude_enorm_mul_probeConstant D g hL 0 hdiv ρ
      dsimp only [γ]
      rw [enorm_neg, enorm_mul, mul_comm ‖p‖ₑ]
      refine (mul_le_mul' le_rfl hProbe).trans_eq ?_
      rw [← mul_assoc, he]
    have hc : ENNReal.ofReal (ρ^2) * ENNReal.ofReal (2 / ρ^2) = 2 := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), show ρ^2 * (2/ρ^2) = 2 by field_simp]
      simp
    rw [nativeJetMass_markedPairAtom T κ ρ 1 1 zero_lt_one γ]
    calc
      _ ≤ M + ENNReal.ofReal (ρ^2) * (ENNReal.ofReal (2 / ρ^2) * M) := by gcongr
      _ = 3 * M := by rw [← mul_assoc, hc]; ring

/-- The centred interaction at the base of the initial column has a
native marked representation of mass at most a common constant times
the coupling. The period guard is eventual on each selected chart. -/
theorem selectedNativeUVColumnSeed_eventually
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ Metric.ball (0 : ℂ) d →
      let D := packet7C3SelectedChart P i
      nativeDivisor D g 0 ≠ 0 → ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop,
      let c := packet7InitialRadius D
      let T := (c/2)*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ (H : Alg (irDim c L)) (μ : ∀ l : NativeUVMarkedIndex,
          VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ),
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g c L w H ∧
        let p := nativeOutgoingProbe D g w L 0 H
        let γ := -(p * nativeSourceUnitAtomAmplitude D g 0)
        let X := H - p • nativeSourceUnit D g w L 0
        let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)
        let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ
        let Y₀ := nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
          (fun _ => []) atom
        (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, HasSum
          (Sum.elim (fun l => read (Y l)) (fun _ : Unit => read Y₀)) (read X)) ∧
        nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1 (fun _ _ => []) μ +
          nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => []) atom ≤ ENNReal.ofReal (C*‖g‖) ∧
        ∀ j, nativeInitialColumn D g w L j =
          (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
            nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j
              (sourceRemainderEvolution (nativeReceivingRemainder D g w L) 0 j X)) := by
  obtain ⟨κ, d, C, hκ, hd, hC, hWords⟩ :=
    selectedNativeUVInteraction_signedWords_eventually P ρ hρ
  refine ⟨κ, d, 3*C, hκ, hd, by positivity, ?_⟩
  intro i g hg D hdiv w
  have hσ : 0 < packet7InitialRadius D / 2 := (packet7C3_selectedTopCarrier D).1
  filter_upwards [hWords i g hg w, eventually_zeroMode_mem D,
    eventually_cornerMomentum_le hσ zero_lt_one zero_lt_one] with L hLWords hn hLπ
  intro c T a _ _
  obtain ⟨H, μ, hUV, hM, _, hReads⟩ := hLWords
  obtain ⟨hCenter, hMass⟩ := nativeUVColumnSeed_centered_of_signedWords D g w hLπ.1
    hn hdiv κ ρ hκ.le hρ (by simpa using hLπ.2) H μ (hM.trans_lt ENNReal.ofReal_lt_top) hReads
  refine ⟨H, μ, hUV, hCenter, hMass.trans ?_, fun j =>
    nativeInitialColumn_eq_interaction_of_uvInteractionLimit D g w hLπ.1 hn hdiv hUV j⟩
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl hM

end TiltedIsing.Impl.Reference.Packet7R1
