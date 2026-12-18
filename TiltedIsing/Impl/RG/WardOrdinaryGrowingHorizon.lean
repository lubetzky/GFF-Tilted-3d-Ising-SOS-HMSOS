-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryForcedWindingStep
public import TiltedIsing.Impl.RG.WardHorizonOrdinaryActivity
import TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The signed plane reference iterate uses the native divisor and the
Taylor contacts of its own signed rows at each depth. -/
@[expose] noncomputable def wardOrdinarySignedPlaneTrack
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (seed : NativePositionWords base.2) :
    ∀ j, NativePositionWords (nativePositionTrackLabels base j).2
  | 0 => seed
  | j+1 => wardOrdinaryPlaneShellWithContacts (nativePositionTrackLabels base j).2 D g j
      (wardOrdinarySignedPlaneTrack base D g seed j)

/-- The signed ordinary comparison can be summed up to the moving
volume scale from a common seed. The plane activity bound is the only
mass input through the prefix. -/
theorem selectedWardOrdinaryTracks_winding_le_through_volume
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ ρ₀ η κ₀ : ℝ, 0 < ρ₀ ∧ 0 < η ∧ 0 < κ₀ ∧
    ∀ (κ ρ B : ℝ), 0 < κ → κ ≤ κ₀ → ρ₀ ≤ ρ → 0 ≤ B →
    ∃ K c d : ℝ, 0 ≤ K ∧ 0 < c ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (L : ℝ) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let a := packet7InitialRadius D
      let T := (a/2)*L
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      Real.pi/(4*a) ≤ L/(2 : ℝ)^N →
      (∀ j < N, 1 ≤ R j*L) → ‖g‖ < d →
      (∀ j ≤ N, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      ∀ (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2),
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U j := nativePositionTorusTrack base D g 0 (fun _ => seed) j L
      let V := wardOrdinarySignedPlaneTrack base D g seed
      let M j := nativeJetFamilyMassAt ((labels j).degree 0) T κ ρ (R j) (R j) ((labels j).directions 0)
      (∀ j ≤ N, nativeJetPlaneFamilyMass ((labels j).degree 0) (κ+η) ρ (R j) (R j)
        ((labels j).directions 0) (V j 0) ≤ ENNReal.ofReal (B*‖g‖)) →
      ∀ j ≤ N, M j (U j 0-V j 0) ≤ ENNReal.ofReal (K*‖g‖*Real.exp (-c*Real.sqrt (R j*L))) ∧
        M j (U j 0) ≤ ENNReal.ofReal ((B+K)*‖g‖) := by
  obtain ⟨θ, Γ, η, κ₀, hθ, hΓ, hη, hκ₀, hStep⟩ := selectedWardOrdinaryShell_forcedWindingStep P
  let ρ₀ := 16*Real.sqrt Γ
  have hρ₀ : 0 < ρ₀ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))
  refine ⟨ρ₀, η, κ₀, hρ₀, hη, hκ₀, ?_⟩
  intro κ ρ B hκ hCap hρ hB
  obtain ⟨β, A, w, hβ, hA, hw, hShell⟩ := hStep κ hκ hCap
  obtain ⟨E, hE, hMem⟩ := wardHorizon_ordinaryActivity_of_windingComparison β w hβ hw
  let K := A*B*E
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let d := (2*(1+θ)*(1+(B+K+B)))⁻¹
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨K, w/2, d, hK, half_pos hw, hd, ?_⟩
  intro i g L N D a T R hVolume hActive hg hRatio base seed hBase labels U V M hPlane
  have hScale := packet7C3SelectedChart_gaussianWidth_mem_compact P i
  have ha : 0 < a := by dsimp only [a]; linarith [hScale.1, hScale.2.1]
  have ha₁ : a ≤ 1 := by dsimp only [a]; linarith [hScale.2.2]
  have hL : 0 < L := by
    have h := (div_pos Real.pi_pos (by positivity : 0 < 4*a)).trans_le hVolume
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^N)).mp h
  have hT : 0 < T := mul_pos (div_pos ha (by norm_num)) hL
  have hR j : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two _)
  let F j := nativeJetPlaneFamilyMass ((labels j).degree 0) (κ+η) ρ (R j) (R j)
    ((labels j).directions 0) (V j 0)
  have hPlane' j (hj : j ≤ N) : nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
      ((labels j).directions 0) (V j 0) ≤ ENNReal.ofReal (B*‖g‖) := by
    refine (show _ ≤ F j from ?_).trans (hPlane j hj)
    unfold F nativeJetPlaneFamilyMass
    refine ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl ?_
    letI : Nonempty (Fin ((labels j).degree 0 l) ⊕ Fin (0 : Fin 2).val) := ⟨.inl ⟨0,(labels j).positive 0 l⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter _ _ (by linarith) _
  have hBudget : ENNReal.ofReal θ * (ENNReal.ofReal ((B+K)*‖g‖)+ENNReal.ofReal (B*‖g‖)) ≤ 1/2 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hθ.le,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    have hden : 0 < 2*(1+θ)*(1+(B+K+B)) := by positivity
    have h := (lt_div_iff₀ hden).mp (show ‖g‖ < 1/(2*(1+θ)*(1+(B+K+B))) by
      rw [one_div]; exact hg)
    have hMono : θ*(B+K+B) ≤ (1+θ)*(1+(B+K+B)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hLe := mul_le_mul_of_nonneg_right hMono (norm_nonneg g)
    nlinarith only [h, hLe]
  have hSize j : R j*L = L/(2 : ℝ)^j := by dsimp only [R]; rw [div_eq_mul_inv, mul_comm]
  have hRec j (hj : j < N)
      (hU : M j (U j 0) ≤ ENNReal.ofReal (B*‖g‖)+ENNReal.ofReal (((A*B*‖g‖)+0)*E)) :
      M (j+1) (U (j+1) 0 - V (j+1) 0) ≤ ENNReal.ofReal β * M j (U j 0 - V j 0) +
        ENNReal.ofReal ((A*B*‖g‖)*Real.exp (-w*Real.sqrt (L/(2 : ℝ)^(j+1)))) := by
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R j*T) := ⟨mul_pos (hR j) hT⟩
    letI : Fact (0 < (R j/2)*T) := ⟨mul_pos (half_pos (hR j)) hT⟩
    let m := nativeJetFamilyMass (m := 0) ((labels j).degree 0) T κ ρ (R j) (R j) ((labels j).directions 0)
    have hm (Y : NativePositionWords (labels j)) : M j (Y 0) = m (Y 0) := by
      simp only [M, m, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*T)]
    have hSum : ENNReal.ofReal (B*‖g‖)+ENNReal.ofReal (((A*B*‖g‖)+0)*E) =
        ENNReal.ofReal ((B+K)*‖g‖) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      dsimp only [K]
      congr 1
      ring
    have hM : m (U j 0) ≤ ENNReal.ofReal ((B+K)*‖g‖) := by rwa [← hm, ← hSum]
    have hFinite (l : (nativePositionTrackLabels base j).1 0) : IsFiniteMeasure (U j 0 l).variation := by
      exact isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R j) (R j) hκ.le
        (hρ₀.trans_le hρ) (hR j) ((labels j).positive 0 l) ((labels j).directions 0 l) (U j 0 l)
        ((ENNReal.le_tsum l).trans_lt (hM.trans_lt ENNReal.ofReal_lt_top))
    have hζ : nativeDivisor D g (j+1) ≠ 0 := by
      apply ne_zero_of_norm_sub_one_lt_one
      rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
      exact (hRatio (j+1) (Nat.succ_le_of_lt hj)).trans_lt (by norm_num)
    have hInv : ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 9/8 := by
      rw [nativeDivisor_eq_one_add_stepRatio]
      exact (norm_inv_one_add_le_of_small ((hRatio (j+1) (Nat.succ_le_of_lt hj)).trans (by norm_num))).trans (by norm_num)
    have h := hShell i g j ((hRatio j hj.le).trans (by norm_num)) L (hActive j hj) (labels j)
      (U j) (V j) ρ (hρ₀.trans_le hρ) hρ hζ hInv
      (nativePositionTrackLabels_directions_length_le_two base hBase j 0) hFinite
      ((mul_le_mul' le_rfl (add_le_add hM (hPlane j hj.le))).trans hBudget)
    have hNext : R (j+1) = R j/2 := by dsimp only [R]; rw [pow_succ, mul_inv, div_eq_mul_inv]
    have hTU : U (j+1) = nativePositionShellRowsT_withContacts (labels j) D g j L (U j) := by
      let shell (k : ℕ) :=
        haveI : Fact (0 < ((2 : ℝ)^k)⁻¹*T) := ⟨mul_pos (hR k) hT⟩
        nativePositionShellRowsT_withContacts (labels j) D g k L (U j)
      have h0 : U (j+1) = shell (0+j) := by
        change nativePositionTorusTrackShell base D g 0 j L (U j) = _
        unfold nativePositionTorusTrackShell
        exact dite_eq_left hT
      simpa only [Nat.zero_add] using h0
    have hPV : V (j+1) = wardOrdinaryPlaneShellWithContacts (labels j) D g j (V j) := rfl
    have hX : M (j+1) (U (j+1) 0-V (j+1) 0) ≤
        ENNReal.ofReal β * M j (U j 0-V j 0) + ENNReal.ofReal (A*Real.exp (-w*Real.sqrt (R j*L)))*F j := by
      simp only [M, hNext, hTU, hPV, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*T),
        dite_eq_left (Fact.out : 0 < (R j/2)*T)]
      exact h
    refine hX.trans (add_le_add le_rfl ?_)
    have hx : L/(2 : ℝ)^(j+1) ≤ R j*L := by rw [hSize]; gcongr <;> linarith
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hx) (neg_nonpos.mpr hw.le))
    calc
      _ ≤ ENNReal.ofReal (A*Real.exp (-w*Real.sqrt (R j*L)))*ENNReal.ofReal (B*‖g‖) :=
        mul_le_mul' le_rfl (hPlane j hj.le)
      _ = ENNReal.ofReal ((A*B*‖g‖)*Real.exp (-w*Real.sqrt (R j*L))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp (by positivity))
  have hSeed : M 0 (U 0 0 - V 0 0) ≤ ENNReal.ofReal (0*Real.exp (-w*Real.sqrt L)) := by
    letI : Fact (0 < R 0*T) := ⟨mul_pos (hR 0) hT⟩
    change M 0 (seed 0-seed 0) ≤ _
    simp only [sub_self, M, nativeJetFamilyMassAt, dite_eq_left (mul_pos (hR 0) hT), nativeJetFamilyMass,
      nativeJetMass, zero_mul, ENNReal.ofReal_zero]
    rw [← tsum_zero (β := (nativePositionTrackLabels base 0).1 0) (α := ℝ≥0∞)]
    apply ENNReal.tsum_le_tsum
    intro l
    change _ * (∫⁻ x, referenceUV_torusSteinerWeight (R 0*T) κ (fun v => R 0 • x v)
      ∂(0 : VectorMeasure ((Fin ((labels 0).degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ).variation) ≤ 0
    rw [VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero]
  have h := hMem a L κ ρ (A*B*‖g‖) 0 (B*‖g‖) ha ha₁ hκ.le (by positivity) le_rfl N hVolume
    labels U V hPlane' hSeed hRec
  intro j hj
  obtain ⟨hDelta, hTrack⟩ := h j hj
  have he : ((A*B*‖g‖)+0)*E = K*‖g‖ := by dsimp only [K]; ring
  rw [he] at hDelta hTrack
  rw [hSize]
  exact ⟨hDelta, hTrack.trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul])⟩

end TiltedIsing.Impl.RG.Weak51.WardMerger
