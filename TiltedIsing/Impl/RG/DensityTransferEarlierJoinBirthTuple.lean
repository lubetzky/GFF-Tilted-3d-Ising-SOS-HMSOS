-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinNativeStepMass
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import all TiltedIsing.Impl.Reference.PositionTorusConnectedTrim
import all TiltedIsing.Impl.Reference.PositionTorusSmallDiscCarry
import TiltedIsing.Impl.RG.DensityTransferNativeTuple
import TiltedIsing.Impl.RG.DensityTransferWordRescale
import TiltedIsing.Impl.Reference.PositionTorusSubsetMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The positive retained birth coefficient with the specified incoming
field rescalings. The factor converts the rooted
factorial for all non-root vertices to the ordinary-order factorial. -/
@[expose] noncomputable def earlierJoinBirthCoefficient
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    {r : ℕ} {f src : Fin (r+2) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
    (root : Fin (r+2)) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (keep : Fin 2 ≃ Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k))
    (d : Fin (r+2) → ℂ) (K : NativePositionRetainedSubset f β) : VM K.degree 2 :=
  K.coefficient (nativePositionShellGeometryT D g j L) root dirs keep
    (fun k => d k^(f k/2) • U k) (fun _ => 1) ((r + 1 : ℕ) : ℂ)

/-- Uniform next-scale mass for a birth tuple with two marked slots and
any ordinary order. The degree reserve pays for the specified rescalings. -/
theorem selectedEarlierJoinBirthTuple_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (by positivity) Fact.out⟩
      ‖nativeStepRatio D g j‖ ≤ 1/201 → 1 ≤ R*L →
      ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
      ∀ {r : ℕ} {f src : Fin (r+2) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool),
        ∀ (root : Fin (r+2)) (dirs : ∀ k, Fin (f k) → List (Fin 2))
          (keep : Fin 2 ≃ Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k))
          (d : Fin (r+2) → ℂ), (∀ k, ‖d k‖ ≤ 201/200) →
          (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) →
          (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
            ∂(U k).variation) < ⊤) →
          let ν (K : NativePositionRetainedSubset f β) :=
            earlierJoinBirthCoefficient D g L j root dirs keep U d K
          nativeJetFamilyMass (fun K : NativePositionRetainedSubset f β => K.degree)
            T κ ρ (R/2) (R/2) (fun K => K.directions dirs) ν ≤
              128 * ‖((r + 1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ ^ (r+1) * ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hPretrim⟩ :=
    selectedFiniteWindowConnectedTuple_pretrimMass_of_inputMass_atRatio P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j L hL D R T hz hSide κ ρ hκ hCap hρΓ r f src β root dirs keep U d hD hDirs hf hU ν
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hρ : 0 ≤ ρ := (by positivity : 0 ≤ 100 * Real.sqrt Γ).trans hρΓ
  let b : ℝ := 201/200
  let A := ρ / Real.sqrt b
  let a := ρ * Real.sqrt (1/2)
  have hb : 1 ≤ b := by norm_num [b]
  have hA : (20/21 : ℝ)*ρ ≤ A := by
    have hSqrt : Real.sqrt b ≤ 21/20 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num [b])
    rw [le_div_iff₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le hb))]
    nlinarith [mul_le_mul_of_nonneg_left hSqrt hρ]
  have hReserve : a + 4*Real.sqrt Γ ≤ A := by
    have hSqrt : Real.sqrt (1/2 : ℝ) ≤ 3/4 :=
      (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    dsimp [a]
    linarith [mul_le_mul_of_nonneg_left hSqrt hρ]
  let V (k : Fin (r+2)) := d k^(f k/2) • U k
  have hV (k : Fin (r+2)) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V k).variation) < ⊤ := by
    simp only [V, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top (hU k)
  have hIncoming (k : Fin (r+2)) :
      nativeJetMass T κ A R R (dirs k) (V k) ≤ nativeJetMass T κ ρ R R (dirs k) (U k) :=
    nativeSquareSource_inputDegreeReserve T κ ρ R R b hR.le hρ hb (d k) (hD k) (dirs k) (U k)
  let dOut (K : NativePositionRetainedSubset f β) := K.directions dirs
  refine (twoSourceFamily_nextScale_mass_le (fun K => K.degree_even)
    T κ ρ R hR hκ hρ dOut ν).trans ?_
  have hFull := hPretrim i (nativeStepRatio D g j) κ a A j L hL hκ hCap (by positivity)
    hReserve (hz.trans (by norm_num)) hSide β (Nat.succ_pos r) root dirs keep V ((r + 1 : ℕ) : ℂ) hDirs hf hV
  rw [selectedTorusGeometryAtRatio_native] at hFull
  change (∑' K, nativeJetMass T κ a R R (dOut K) (ν K)) ≤ _ at hFull
  change 4 * (∑' K, nativeJetMass T κ a R R (dOut K) (ν K)) ≤ _
  calc
    _ ≤ 4 * (32 * ‖((r + 1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ ^ (r+1) * ∏ k, nativeJetMass T κ A R R (dirs k) (V k)) :=
      mul_le_mul' le_rfl hFull
    _ ≤ 4 * (32 * ‖((r + 1 : ℕ) : ℂ)‖ₑ * ENNReal.ofReal θ ^ (r+1) * ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hIncoming k))
    _ = _ := by ring

/-- The birth coefficient reads the signed connected cumulant at every
nonempty coordinate that conserves the two transfers. -/
theorem selectedEarlierJoinBirthTuple_coord_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r : ℕ} {f src : Fin (r+2) → ℕ} (hf : ∀ k, Even (f k))
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (hDirs : ∀ k l, (dirs k l).length ≤ 2)
    (keep : Fin 2 ≃ Σ k, Fin (src k)) (q : Fin 2 → ℤ × ℤ)
    (U : ∀ k, VM (f k) (src k)) [∀ k, IsFiniteMeasure (U k).variation]
    (d : Fin (r+2) → ℂ) (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let X k := finiteWindowTransferWord w (β k) (dirs k)
      (fun l => q (keep.symm ⟨k,l⟩)) (U k)
    (∀ y, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T y l) =
      ∏ l, finiteWindowTransferCharacter T y (q l)) →
    (∑ K : NativePositionRetainedSubset f β, (basis _).coord u
      (finiteWindowTransferWord w K.colors (K.directions dirs) q
        (earlierJoinBirthCoefficient D g L j 0 dirs keep U d K))) =
      (r.factorial : ℂ)⁻¹ * (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun k => splitAlg (substitute (rescaleEven (d k) (X k)))))) := by
  classical
  intro D c T w X hConserve
  let V (k : Fin (r+2)) := d k^(f k/2) • U k
  letI (k : Fin (r+2)) : IsFiniteMeasure (V k).variation := by
    dsimp [V]
    infer_instance
  let G := nativePositionShellGeometryT D g j L
  let read := (basis (irDim c L)).coord u
  let branch (K : NativePositionRetainedSubset f β) :=
    read (finiteWindowTransferWord w K.colors (K.directions dirs) q
      (K.coefficient G 0 dirs keep V (fun _ => 1) 1))
  obtain ⟨_, κ₀, _, hκ₀, hMass⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  have hBranch (K : NativePositionRetainedSubset f β) :
      read (finiteWindowTransferWord w K.colors (K.directions dirs) q
        (earlierJoinBirthCoefficient D g L j 0 dirs keep U d K)) = ((r+1 : ℕ) : ℂ) * branch K := by
    change read (finiteWindowTransferWord w K.colors (K.directions dirs) q
      (K.coefficient G 0 dirs keep V (fun _ => 1) ((r+1 : ℕ) : ℂ))) = _
    rw [K.coefficient_eq_smul_unit, show (∏ k : Fin (r+2), (1 : ℂ)^(f k/2)) = 1 by simp, mul_one]
    letI : IsFiniteMeasure (K.coefficient G 0 dirs keep V (fun _ => 1) 1).variation :=
      ((hMass i g j hz hL 0 le_rfl hκ₀.le K 0 dirs hDirs hf keep (fun _ => 1) 1).1 V).1
    exact finiteWindowTransferWord_coord_smul w K.colors (K.directions dirs) q _ _ u
  have hWord (k : Fin (r+2)) :
      finiteWindowTransferWord w (β k) (dirs k) (fun l => q (keep.symm ⟨k,l⟩)) (V k) =
        rescaleEven (d k) (X k) :=
    finiteWindowTransferWord_rescale w (β k) (dirs k) (fun l => q (keep.symm ⟨k,l⟩)) (U k) (d k)
  have h := selectedNativeTransferTuple_coord_eq_cumulant P i g j hz hL
    hf β dirs hDirs keep q V u hu hConserve
  change (∑ K : NativePositionRetainedSubset f β, read
    (finiteWindowTransferWord w K.colors (K.directions dirs) q
      (earlierJoinBirthCoefficient D g L j 0 dirs keep U d K))) = _
  simp_rw [hBranch]
  rw [← Finset.mul_sum, ← (nativePositionRetainedSubsetSlotsEquiv hf β).sum_comp branch]
  change (∑ S, branch ((nativePositionRetainedSubsetSlotsEquiv hf β) S)) =
    ((r+1).factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal (nativeReceivingCovariance D g L j))
      (fun k => splitAlg (substitute (finiteWindowTransferWord w (β k) (dirs k)
        (fun l => q (keep.symm ⟨k,l⟩)) (V k)))))) at h
  rw [h]
  have hInput := funext fun k => congrArg (fun z => splitAlg (substitute z)) (hWord k)
  rw [hInput]
  have hFactor : ((r+1 : ℕ) : ℂ) * ((r+1).factorial : ℂ)⁻¹ = (r.factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.factorial_ne_zero]
  rw [← mul_assoc, hFactor]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
