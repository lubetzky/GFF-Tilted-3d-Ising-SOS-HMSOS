-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingMeasures
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryTuplePeriod
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite

/-! # Auxiliary-period limit of compensated kinetic tuples -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open TwoRun

private theorem selectedAuxiliaryOrdinaryTuple_kinetic_tendsto_of_spatialReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (hz : ‖z‖ < 1/4)
    (j : ℕ) {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k)) (hPos : ∀ k, 0 < f k)
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (hDirs : ∀ k a, (dirs k a).length ≤ 2)
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation]
    (κ₁ : ℝ) (hκ₁ : 0 < κ₁)
    (hWin : ∀ k,
      (∫⁻ y, referencePlanar_steinerWeight κ₁ (((2 : ℝ)^j)⁻¹ • y) ∂(U k).variation) < ⊤) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
    let Side := {L : ℝ // 0 < L}
    let Good := {S : ∀ k, Finset (Fin (f k)) // 0 < ∑ k, (S k).card ∧ NativePositionSlotsBalanced β S}
    let plane (S : Good) :=
      let K := nativePositionRetainedSubsetOfSlots hf β S
      let V := K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 dirs
        (Fin.elim0 : Fin 0 → Σ k, Fin 0) U (fun _ => 1) (r.factorial : ℂ)
      (Q.sqrtDisc : ℂ) * (Complex.I * nativePositionContactAmplitude
        (K.trim dirs (nativePositionSourceDegree_le 0)) nativePositionTrimGeometryP K.colors 1 V
        (nativePositionKineticLabel true 1))
    Tendsto (fun L : Side =>
      let T := c/2 * L.val
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let X k := nativeSuccessorPairedJetWord c L.val T a (β k) (dirs k) (U k)
      ((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c L.val (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal (Q.shellCovariance c L.val j z))
          (fun k => splitAlg (substitute (X k)))))) (comap Subtype.val atTop)
      (𝓝 (((r+1).factorial : ℂ)⁻¹ * ∑ S : Good, plane S)) := by
  classical
  intro D c Q a Side Good plane
  obtain ⟨κ₀, hκ₀, H⟩ := selectedAuxiliaryRetainedSubset_pretrimMass_of_planeInput P
  let κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  have hSlots (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin 0) := ⟨.inl ⟨0,hPos k⟩⟩
  have hWin' k : (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
      ∂(U k).variation) < ⊤ := by
    letI := hSlots k
    exact (lintegral_mono (fun _ => referencePlanar_steinerWeight_mono_parameter κ₁ κ (min_le_right _ _) _)).trans_lt
      (hWin k)
  have hz' : ‖z‖ ≤ 1/2 := by linarith
  let K (S : Good) := nativePositionRetainedSubsetOfSlots hf β S
  let keep : Fin 0 → Σ k : Fin (r+1), Fin 0 := Fin.elim0
  let read (L : Side) (S : Good) :=
    let T := c/2 * L.val
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let V := (K S).coefficient (selectedTorusGeometryAtRatio D z j L.val) 0 dirs keep
      U (fun _ => 1) (r.factorial : ℂ)
    nativeKineticTestTwo c L.val (nativeSuccessorPairedJetWord c L.val T a
      (K S).colors ((K S).directions dirs) V)
  have hRead (S : Good) : Tendsto (fun L => read L S) (comap Subtype.val atTop) (𝓝 (plane S)) := by
    obtain ⟨M, hM, hMass⟩ := H i z j hz' κ hκ.le (min_le_left _ _) (K S) 0 dirs hDirs U
      (r.factorial : ℂ) hPos hWin'
    have h := selectedPositionRetainedSubset_kineticTest_tendsto_of_pretrimMass
      P i z j hz (K S) 0 dirs hDirs hSlots U (r.factorial : ℂ) κ hκ hWin' M hM hMass
    simpa only [read, plane, K, keep, a, Complex.ofReal_inv] using h
  have hSum := (tendsto_finsetSum Finset.univ fun S _ => hRead S).const_mul
    (((r+1).factorial : ℂ)⁻¹)
  apply hSum.congr'
  filter_upwards with L
  let : Fact (0 < c/2 * L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  exact congrArg (((r+1).factorial : ℂ)⁻¹ * ·)
    (auxiliaryOrdinaryTuple_kinetic_eq_retainedSubsets_atRatio D L.val L.property z j hf β dirs U).symm

/-- After the cutoff limit the compensated tuple has a signed auxiliary
period limit. Each pinned subtraction is replaced by the inverse Fourier
plane measure of the same kinetic symbol. -/
theorem selectedAuxiliaryCompensatedTuple_period_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
    (z : ℂ) (hz : ‖z‖ < 1/4)
    (V : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0)
    (hV : ∀ k p β κ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V k p β).variation) < ⊤)
    (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let Side := {L : ℝ // 0 < L}
    ∃ v : ℂ, Tendsto (fun L : Side => selectedAuxiliaryBareWordKineticRead D L z
      (fun k => auxiliaryCompensatedColors (p k))
      (fun k => auxiliaryCompensatedLimitMeasure D g (c/2*L.val) z V (p k)))
      (comap Subtype.val atTop) (𝓝 v) := by
  classical
  intro D c Side
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
  let f (k : Fin (r+1)) := auxiliaryCompensatedDegree (p k)
  let β (k : Fin (r+1)) := auxiliaryCompensatedColors (p k)
  let T (L : Side) := c/2*L.val
  let l : Filter Side := comap Subtype.val atTop
  let U (L : Side) (k : Fin (r+1)) := auxiliaryCompensatedLimitMeasure D g (T L) z V (p k)
  let F (v : ℤˣ) (q : ℝ × ℝ) :=
    a^2 * ((c/2 : ℝ) : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q
  let ν (v : ℤˣ) :=
    (volume.withDensityᵥ (shellInverseFourierInterpolation (F v))).map nativeCenteredKineticPositions
  let plane (q : AuxiliaryCompensatedWord) : VM (auxiliaryCompensatedDegree q) 0 :=
    match q with
    | .inl q => auxiliaryPositiveBareWordFactor D g z q.1 q.2.1 q.2.2 • V q.1 q.2.1 q.2.2
    | .inr v => (-(1+z)⁻¹) • ν v
  let Z (k : Fin (r+1)) := plane (p k)
  obtain ⟨κ,hκ,H⟩ := nativeCenteredC3KineticCoefficient_auxiliaryWeightedLimit Q
    (c/2) (packet7InitialRadius_half_pos D)
  have hp (q : AuxiliaryCompensatedWord) : 0 < auxiliaryCompensatedDegree q := by
    cases q <;> simp [auxiliaryCompensatedDegree]
  have he (q : AuxiliaryCompensatedWord) : Even (auxiliaryCompensatedDegree q) := by
    cases q
    · exact even_two_mul _
    · exact even_two
  have hPlane (q : AuxiliaryCompensatedWord) :
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(plane q).variation) < ⊤ := by
    cases q with
    | inl q =>
      change (∫⁻ x : Pos (2*(q.1+1)) 0, referencePlanar_steinerWeight κ x
        ∂(auxiliaryPositiveBareWordFactor D g z q.1 q.2.1 q.2.2 • V q.1 q.2.1 q.2.2).variation) < ⊤
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hV q.1 q.2.1 q.2.2 κ)
    | inr v =>
      change (∫⁻ x : Pos 2 0, referencePlanar_steinerWeight κ x ∂((-(1+z)⁻¹) • ν v).variation) < ⊤
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (H z v).2.1
  letI : ∀ k, IsFiniteMeasure (Z k).variation := fun k => ⟨by
    let : Nonempty (Slots (f k) 0) := ⟨.inl ⟨0,hp (p k)⟩⟩
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le x).trans_lt
      (hPlane (p k))⟩
  have hT : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  have hDiff (q : AuxiliaryCompensatedWord) : Tendsto (fun L : Side =>
      ∫⁻ x, referencePlanar_steinerWeight 0 x
        ∂(auxiliaryCompensatedLimitMeasure D g (T L) z V q - plane q).variation) l (𝓝 0) := by
    cases q with
    | inl q =>
      have hEq (L : Side) : auxiliaryCompensatedLimitMeasure D g (T L) z V (.inl q) - plane (.inl q) = 0 :=
        sub_self _
      simp only [hEq, VectorMeasure.variation_zero, lintegral_zero_measure]
      exact tendsto_const_nhds
    | inr v =>
      have h := (H z v).2.2.comp hT
      have h' := ENNReal.Tendsto.const_mul (a := ‖(-(1+z)⁻¹ : ℂ)‖ₑ) h
        (Or.inr enorm_ne_top)
      change Tendsto (fun L : Side => ∫⁻ x : Pos 2 0, referencePlanar_steinerWeight 0 x
        ∂((-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient Q (c/2) (T L) 0 z a v -
          (-(1+z)⁻¹) • ν v).variation) l (𝓝 0)
      simp only [← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul]
      simpa only [enorm_eq_nnnorm,mul_zero,Function.comp_apply,ν,F,a,Q] using h'
  let M (L : Side) {d : ℕ} (μ : VM d 0) :=
    letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    ∫⁻ y, referenceUV_torusSteinerWeight (T L) 0 y ∂μ.variation
  have hErr (k : Fin (r+1)) : Tendsto (fun L => M L (U L k - Z k)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hDiff (p k)) (fun _ => zero_le) (fun L => ?_)
    letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let : Nonempty (Slots (f k) 0) := ⟨.inl ⟨0,hp (p k)⟩⟩
    exact lintegral_mono (referencePlanar_torusSteinerWeight_le_planar (T L) 0 le_rfl)
  let Ck (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ y ∂(Z k).variation
  let C := ∑ k, Ck k
  have hC : C < ⊤ := ENNReal.sum_lt_top.mpr fun k _ => hPlane (p k)
  have hM (L : Side) (k : Fin (r+1)) : M L (Z k) ≤ C := by
    letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let : Nonempty (Slots (f k) 0) := ⟨.inl ⟨0,hp (p k)⟩⟩
    exact ((lintegral_mono (referencePlanar_torusSteinerWeight_le_planar (T L) 0 le_rfl)).trans
      (lintegral_mono (referencePlanar_steinerWeight_mono_parameter κ 0 hκ.le))).trans
      (Finset.single_le_sum (f := Ck) (fun _ _ => zero_le) (Finset.mem_univ k))
  have hPair : ∀ᶠ L : Side in l, ∀ k, M L (U L k) ≤ 1+C ∧ M L (Z k) ≤ 1+C := by
    have hSmall := eventually_all.mpr fun k => (hErr k).eventually_lt_const
      (show 0 < (1 : ℝ≥0∞) by norm_num)
    filter_upwards [hSmall] with L hL k
    refine ⟨?_, (hM L k).trans (le_add_of_nonneg_left zero_le)⟩
    have hsplit : U L k = (U L k - Z k) + Z k := by abel
    conv_lhs => rw [hsplit]
    exact ((lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
       (lintegral_add_measure _ _ _)).trans (add_le_add (hL k).le (hM L k))
  have hSide : Tendsto (fun L : Side => L.val) l atTop := tendsto_comap
  have hGuard : ∀ᶠ L : Side in l, ‖z‖ ≤ 1/2 ∧ 1 ≤ L.val ∧ 2*Real.pi/c ≤ L.val := by
    filter_upwards [hSide.eventually_ge_atTop 1,hSide.eventually_ge_atTop (2*Real.pi/c)]
      with _ h₁ h₂
    exact ⟨by linarith,h₁,h₂⟩
  have hChange := selectedAuxiliaryKineticTuple_sub_tendsto_of_weightedVariation P i
    (fun k => he (p k)) (fun k => hp (p k)) β id (fun _ => z) U (fun _ => Z) (1+C)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hC⟩) hGuard hPair hErr
  have hFixed := selectedAuxiliaryOrdinaryTuple_kinetic_tendsto_of_spatialReserve P i z hz 0
    (fun k => he (p k)) (fun k => hp (p k)) β (fun _ _ => []) (by simp) Z κ hκ
    (fun k => by simpa only [pow_zero,inv_one,one_smul] using hPlane (p k))
  have hFixed' : ∃ v : ℂ, Tendsto (fun L : Side => selectedAuxiliaryBareWordKineticRead D L z β Z)
      l (𝓝 v) := ⟨_,hFixed⟩
  obtain ⟨v,hv⟩ := hFixed'
  refine ⟨v,?_⟩
  change Tendsto (fun L : Side => selectedAuxiliaryBareWordKineticRead D L z β (U L) -
    selectedAuxiliaryBareWordKineticRead D L z β Z) l (𝓝 0) at hChange
  simpa only [zero_add, sub_add_cancel] using hChange.add hv

/-- The cutoff-limiting compensated tuple has the signed auxiliary
period limit on the same physical window and incoming ratio. -/
theorem selectedAuxiliaryCompensatedTuple_cutoff_then_period
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) {L : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ (packet7InitialRadius (packet7C3SelectedChart P i)/2)*L)
    (g : ℝ) (z : ℂ) (hz : ‖z‖ < 1/4)
    (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    let Z (N : ℕ) := zAt (w N) g 0
    let β k := auxiliaryCompensatedColors (p k)
    Tendsto Z atTop (𝓝 z) →
    ∃ v : {B : ℝ // 0 < B} → ℂ, ∃ V : ℂ,
      (∀ B, Tendsto (fun N => selectedAuxiliaryBareWordKineticRead D B (Z N) β
        (fun k => auxiliaryCompensatedMeasure (w N) g (c/2*B.val) (Z N) (p k)))
        atTop (𝓝 (v B))) ∧ Tendsto v (comap Subtype.val atTop) (𝓝 V) := by
  intro D c w Z β hZ
  obtain ⟨V,hV,hCut⟩ := finiteWindow_auxiliaryCompensatedTuple_cutoff_tendsto D hL hSize
    g z (by linarith) hZ
  obtain ⟨v,hPeriod⟩ := selectedAuxiliaryCompensatedTuple_period_tendsto P i g z hz V hV r p
  exact ⟨_,v,fun B => hCut B r p,hPeriod⟩

/-- At a finite physical window the actual compensated word tuple has a
signed auxiliary period limit whenever its incoming ratio is guarded. -/
theorem selectedAuxiliaryCompensatedWindowTuple_period_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    {L : ℝ} (hL : 1 ≤ L) (N : ℕ) (g : ℝ)
    (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let w : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    let z := zAt w g 0
    ‖z‖ < 1/4 →
    ∃ v : ℂ, Tendsto (fun B : {B : ℝ // 0 < B} =>
      selectedAuxiliaryBareWordKineticRead D B z (fun k => auxiliaryCompensatedColors (p k))
        (fun k => auxiliaryCompensatedMeasure w g (c/2*B.val) z (p k)))
      (comap Subtype.val atTop) (𝓝 v) := by
  intro D c w z hz
  let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  let V (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
    (lift w (n+1) Fin.elim0 β (o k)).plane.map (fun x => (c/2) • x)
  have hV k n β κ : (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V k n β).variation) < ⊤ := by
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) (measurable_const_smul _)]
    exact finiteWindowLift_planarSteinerMass_lt_top w (n+1) hL (even_two_mul _)
      κ (c/2) Fin.elim0 β (o k)
  obtain ⟨v,h⟩ := selectedAuxiliaryCompensatedTuple_period_tendsto P i g z hz V hV r p
  refine ⟨v,h.congr fun B => ?_⟩
  congr 1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
