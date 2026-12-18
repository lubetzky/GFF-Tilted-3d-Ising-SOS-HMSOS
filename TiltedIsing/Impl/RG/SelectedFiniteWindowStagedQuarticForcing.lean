-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedGroupedQuarticRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContactDifference
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactSummability
import TiltedIsing.Impl.Reference.QuarticCommonDivisorReadout
import TiltedIsing.Impl.Reference.FreeRun

/-! # The guarded quartic forcing pair on the aligned grouped rows -/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1

/-- The signed auxiliary kinetic limit allows any positive ratio ceiling
through the ordinary pretrim mass bound. The discriminant cancels in
the readout, so this price also applies to the first outgoing ratio. -/
theorem finiteWindowStagedRatio_enorm_le_of_pretrimMass_and_kineticLimit
    (w : Window) (g : ℝ) (j : ℕ) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (U : SelectedPlaneWords) :
    let z := zAt w g j
    let R := stagedScale j
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio w.D j z) U p.2
    let mass := nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs Y
    mass < ⊤ →
    Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g (j+1) B))
      atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D z j U p)) →
    ‖zAt w g (j+1)‖ₑ ≤
      (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) * mass := by
  intro z R I K dirs Y mass hMass hLimit
  rw [finiteWindowStagedRatio_eq_undividedGroupedContact_of_kineticLimit w g j U hLimit,
    enorm_neg, enorm_mul,
    show ‖Complex.I‖ₑ = 1 by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one], one_mul]
  exact enorm_tsum_le_tsum_enorm.trans
    (finiteWindowGroupedPlaneOrdinaryContact_enorm_tsum_le_of_pretrimMass
      w.D z j κ a hκ ha U hMass (nativePositionKineticLabel true 1))

/-- The kinetic and quartic forcing terms use the same incoming difference
mass. The comparison is made on undivided signed cuts and the quartic
receives its actual divisor once. -/
theorem selectedStagedQuartic_forcing_le_of_groupedDifference
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ r : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < r ∧
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
        ∃ C ≥ (0 : ℝ),
        ∀ (i : W.weights × DressedSourceParameter s.val b) (L : ℝ) (hL : 0 < L) (M : ℕ)
          (g : ℝ) (j : ℕ) (q : ℕ → ℂ) (U V : SelectedPlaneWords),
          let D := packet7C3SelectedChart P i
          let w : Window := ⟨D,L,hL,M⟩
          let z := zAt w g
          let R := stagedScale j
          let word (Y : SelectedPlaneWords) (p : SelectedScalarInputWord) := Y p.1.val 0 p.2 Fin.elim0
          let mass (p : SelectedScalarInputWord) := nativePositionPlaneLabelMass κ ρ R
            (selectedPlaneDirections ∘ p.2)
          let E := ∑' p, max (mass p (word U p)) (mass p (word V p))
          let Δ := ∑' p, mass p (word U p - word V p)
          let Q : ℂ := (packet7C3Parameters D).sqrtDisc
          let p : Fin (j+1) → ℂ := fun k => q k
          let u : Fin (j+1) → ℂ := fun k => z k
          let lq : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
          let lz := nativePositionKineticLabel true 1
          let cut (Y : SelectedPlaneWords) (lab : NativePositionLocalLabel 0) :=
            finiteWindowGroupedPlaneOrdinaryContact D (z j) 1 j Y lab
          (∀ k ≤ j, ‖q k‖ ≤ r) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
          (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word U a).variation) < ⊤) →
          (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V a).variation) < ⊤) →
          (∀ a : SelectedScalarInputWord,
            ¬ 3 ≤ a.1.val/2 + ordinaryJetOrder (selectedPlaneDirections ∘ a.2) → word U a = word V a) →
          ENNReal.ofReal θ * E ≤ 1/2 → Δ < ⊤ →
          Summable (cut U lq) → Summable (cut U lz) →
          q (j+1) = Q^2 * ((∑' a, finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j U lq a)
            - finiteWindowKineticContacts (z (j+1)) 0 lq) →
          Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius D) B (ordinary w g (j+1) B))
            atTop (𝓝 (∑' a, finiteWindowGroupedKineticPlaneRead D (z j) j U a)) →
          HasSum (fun a => Q^2 * cut V lq a)
            (criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix p) (criticalExtendComplexPrefix u) j) →
          HasSum (cut V lz) (Complex.I * criticalComplexPrefixScalar D j (p,u)) →
          ‖z (j+1) - criticalComplexPrefixScalar D j (p,u)‖ ≤ C * Δ.toReal ∧
          ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j (p,u)‖ ≤ C * Δ.toReal := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,HC⟩ := selectedStagedPlaneContact_difference_le P
  obtain ⟨r,B,hr,hB,HB⟩ := selectedStagedQuartic_defect_of_groupedContactDifferences P
  refine ⟨θ,Γ,κ₀,r,hθ,hΓ,hκ₀,hr,?_⟩
  intro κ ρ hκ hCap hρΓ
  let K : ℝ := (24 * (((ρ/2)^4)⁻¹) + 72 * (((ρ/2)^2)⁻¹)) * (80*Γ/ρ^2 + 280)
  let Qmax := (2*(1+b*s.val))^2
  have hK : 0 ≤ K := by
    dsimp only [K]
    have := zero_le_one.trans hΓ
    positivity
  let C := max K (((201/200 : ℝ)^2 * Qmax + 12*B) * K)
  refine ⟨C,hK.trans (le_max_left ..),?_⟩
  intro i L hL M g j q U V D w z R word mass E Δ Q p u lq lz cut
    hq hz hU hV hSame hSmall hΔ hSumQ hSumZ hNext hLimit hPureQ hPureZ
  have hScale : Q^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
    (packet7C3Parameters D).sqrtDisc_pos.ne')
  have hSumV : Summable (cut V lq) := by
    have h := hPureQ.summable.mul_left (Q^2)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hScale, one_mul] using h
  have hNative : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    rw [h, norm_zero]
    norm_num
  have hRead := HC i 0 j (z j) hNative ((hz j (Nat.le_succ _)).trans (by norm_num))
    κ ρ hκ hCap hρΓ U V hU hV hSame hSmall hΔ
  obtain ⟨hZ,hQ⟩ := HB i L hL M g j q U V (K*Δ.toReal) (K*Δ.toReal)
    hq hz hNext hLimit hPureQ hPureZ (hRead lq (.inl rfl) hSumQ hSumV)
    (hRead lz (.inr rfl) hSumZ hPureZ.summable)
  have hQmax : ‖Q^2‖ ≤ Qmax := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (packet7C3Parameters D).sqrtDisc_pos.le]
    exact pow_le_pow_left₀ (packet7C3Parameters D).sqrtDisc_pos.le
      (packet7C3SelectedChart_sqrtDisc_le P i) 2
  refine ⟨hZ.trans (mul_le_mul_of_nonneg_right (le_max_left ..) ENNReal.toReal_nonneg),hQ.trans ?_⟩
  calc
    _ ≤ (201/200 : ℝ)^2 * (Qmax * (K*Δ.toReal)) + 12*B*(K*Δ.toReal) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hQmax (mul_nonneg hK ENNReal.toReal_nonneg)) (sq_nonneg _)) le_rfl
    _ = (((201/200 : ℝ)^2 * Qmax + 12*B) * K) * Δ.toReal := by ring
    _ ≤ C * Δ.toReal := mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg

/-- At the seed the common-relevant-word condition is replaced by the
absolute pretrim budgets of the two tracks. This supplies the depth-zero
case of the guarded forcing pair. -/
theorem selectedStagedQuartic_seed_forcing_le_of_pretrimMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r > (0 : ℝ), ∀ a : ℝ, 0 < a → ∃ C ≥ (0 : ℝ),
    ∀ (i : W.weights × DressedSourceParameter s.val b) (L : ℝ) (hL : 0 < L) (M : ℕ)
      (g κ : ℝ) (hκ : 0 < κ) (q : ℕ → ℂ) (U V : SelectedPlaneWords) (x : ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let z := zAt w g
      let Q : ℂ := (packet7C3Parameters D).sqrtDisc
      let p : Fin 1 → ℂ := fun k => q k
      let u : Fin 1 → ℂ := fun k => z k
      let lq : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
      let lz := nativePositionKineticLabel true 1
      let cut (Y : SelectedPlaneWords) (lab : NativePositionLocalLabel 0) :=
        finiteWindowGroupedPlaneOrdinaryContact D (z 0) 1 0 Y lab
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
      let dirs (k : I) := (K k).directions (fun l => selectedPlaneDirections ∘ (k.2.1 l).2)
      let row (Y : SelectedPlaneWords) (k : I) := finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D 0 (z 0)) Y k.2
      let mass (Y : SelectedPlaneWords) :=
        nativeJetPlaneFamilyMass (fun k => (K k).degree) κ a 1 1 dirs (row Y)
      ‖q 0‖ ≤ r → (∀ k ≤ 1, ‖z k‖ ≤ 1/201) → x < ⊤ → mass U + mass V ≤ x →
      q 1 = Q^2 * ((∑' k, finiteWindowGroupedPlaneOrdinaryContact D (z 0) (1+z 1) 0 U lq k)
        - finiteWindowKineticContacts (z 1) 0 lq) →
      Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius D) B (ordinary w g 1 B))
        atTop (𝓝 (∑' k, finiteWindowGroupedKineticPlaneRead D (z 0) 0 U k)) →
      HasSum (fun k => Q^2 * cut V lq k)
        (criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix p) (criticalExtendComplexPrefix u) 0) →
      HasSum (cut V lz) (Complex.I * criticalComplexPrefixScalar D 0 (p,u)) →
      ‖z 1 - criticalComplexPrefixScalar D 0 (p,u)‖ ≤ C * x.toReal ∧
      ‖(q 1 - q 0) - coefficientRgPrescribedReferencePrefixBeta D 0 (p,u)‖ ≤ C * x.toReal := by
  obtain ⟨r,B,hr,hB,HB⟩ := selectedStagedQuartic_defect_of_groupedContactDifferences P
  refine ⟨r,hr,?_⟩
  intro a ha
  let F : ℝ := 24 * (a^4)⁻¹ + 72 * (a^2)⁻¹
  let Qmax := (2*(1+b*s.val))^2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let C := max F (((201/200 : ℝ)^2 * Qmax + 12*B) * F)
  refine ⟨C,hF.trans (le_max_left ..),?_⟩
  intro i L hL M g κ hκ q U V x D w z Q p u lq lz cut I K dirs row mass
    hq hz hx hMass hNext hLimit hPureQ hPureZ
  have hU : mass U < ⊤ := (le_self_add.trans hMass).trans_lt hx
  have hV : mass V < ⊤ := (le_add_self.trans hMass).trans_lt hx
  have hContact (l : NativePositionLocalLabel 0) :
      ‖(∑' k, cut U l k) - (∑' k, cut V l k)‖ ≤ F*x.toReal := by
    have h : ‖(∑' k, cut U l k) - (∑' k, cut V l k)‖ₑ ≤
        (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) * (mass U+mass V) := by
      simpa only [pow_zero, inv_one] using
        finiteWindowGroupedPlaneContact_difference_le_of_pretrimMass D (z 0) 0 κ a hκ ha U V
          (by simpa only [pow_zero, inv_one] using hU) (by simpa only [pow_zero, inv_one] using hV) l
    have hC : 24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹) =
        ENNReal.ofReal F := by
      dsimp only [F]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (24 : ℝ)),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (72 : ℝ))]
      simp only [ENNReal.ofReal_ofNat]
    rw [hC] at h
    have h' := h.trans (mul_le_mul' (le_refl (ENNReal.ofReal F)) hMass)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx.ne) h'
  have hPrefix (k : ℕ) (hk : k ≤ 0) : ‖q k‖ ≤ r := by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact hq
  obtain ⟨hZ,hQ⟩ := HB i L hL M g 0 q U V (F*x.toReal) (F*x.toReal)
    hPrefix hz hNext hLimit hPureQ hPureZ (hContact lq) (hContact lz)
  have hQmax : ‖Q^2‖ ≤ Qmax := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (packet7C3Parameters D).sqrtDisc_pos.le]
    exact pow_le_pow_left₀ (packet7C3Parameters D).sqrtDisc_pos.le
      (packet7C3SelectedChart_sqrtDisc_le P i) 2
  refine ⟨hZ.trans (mul_le_mul_of_nonneg_right (le_max_left ..) ENNReal.toReal_nonneg),hQ.trans ?_⟩
  calc
    _ ≤ (201/200 : ℝ)^2 * (Qmax * (F*x.toReal)) + 12*B*(F*x.toReal) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hQmax (mul_nonneg hF ENNReal.toReal_nonneg)) (sq_nonneg _)) le_rfl
    _ = (((201/200 : ℝ)^2 * Qmax + 12*B) * F) * x.toReal := by ring
    _ ≤ C * x.toReal := mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
