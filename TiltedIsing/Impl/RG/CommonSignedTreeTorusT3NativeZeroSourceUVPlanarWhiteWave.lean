-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldReducedWave
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier

/-! # The white absorbed plane wave at cutoff zero -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Matrix Topology

/-- At cutoff zero the only unabsorbed zero-jet line is the native
correction. The full white reduced wave includes that line and has
the same single reciprocal as the black wave at the original grid point. -/
theorem physicalT3_nativeUVPlanarWhiteZeroJet_tendsto_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M₀ κ s Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    (gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Ci Cg) (i : Fin G.modes) :
    let w := (G.grid i).1
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    let P := sourceFastSetup S.family S.member
    let d := vacuumPlanarSectionDiagonal O 0 w
    let c (x : Pt) := shellInverseFourierInterpolation d (rgIntegerDisplacement x)
    let a (x : Pt) := shellInverseFourierInterpolation (fun k => d k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let b (x : Pt) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    let M (V : Finset Pt) : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let u (V : Finset Pt) := (1+M V)⁻¹ *ᵥ (fun y : V => b y.val)
    let t (V : Finset Pt) := (1+(M V).transpose)⁻¹ *ᵥ (fun y : V => b (-y.val))
    let v (V : Finset Pt) (x : V) := b (-x.val) -
      vacuumPlanarSectionJet P w q * ∑ y : V, c (y.val-x.val) * t V y
    let r := (physicalTorusUVJetFactor G S O 0 i)⁻¹
    ∃ B : ℝ, 0 ≤ B ∧ (∀ V x, ‖u V x‖ ≤ B) ∧ (∀ V x, ‖v V x‖ ≤ B) ∧
      (∀ x, Tendsto (fun V : Finset Pt => if hx : x ∈ V then u V ⟨x,hx⟩ else 0) atTop (𝓝 (r*b x))) ∧
      (∀ x, Tendsto (fun V : Finset Pt =>
        if hx : x ∈ V then v V ⟨x,hx⟩ else 0) atTop (𝓝 (r*b (-x)))) := by
  intro w q P d c a b M u t v r
  let j := vacuumPlanarSectionJet P w q
  have hc : Summable (fun x => ‖c x‖) := by
    change Summable (fun x : Pt => ‖shellInverseFourierInterpolation
      (vacuumPlanarSectionDiagonal O 0 w) (rgIntegerDisplacement x)‖)
    rw [vacuumPlanarSpatial_sectionDiagonal_zero]
    exact vacuumPlanarSpatial_zeroJetFourierRow_summable O (movingNativeCorrectionSymbol O) gc w
  have hseam (x : Fin 2 → ℝ) (hx : ∃ i, 1/2 ≤ |x i|) : infraredUnitChart d x = 0 := by
    obtain ⟨i, hi⟩ := hx
    let z := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hz : Real.pi ≤ ‖z‖ := by
      have hie : Real.pi ≤ 2 * Real.pi * |x i| := by nlinarith [Real.pi_pos]
      have hpi : |2 * Real.pi| = 2 * Real.pi := abs_of_nonneg (by positivity)
      fin_cases i
      · change Real.pi ≤ 2 * Real.pi * |x 0| at hie
        exact hie.trans (by simpa only [z, Real.norm_eq_abs, abs_mul, hpi] using norm_fst_le z)
      · change Real.pi ≤ 2 * Real.pi * |x 1| at hie
        exact hie.trans (by simpa only [z, Real.norm_eq_abs, abs_mul, hpi] using norm_snd_le z)
    change d z = 0
    by_contra h
    exact (not_lt_of_ge hz) (vacuumPlanarSpatial_sectionDiagonal_active P O hM 0 w z h)
  have hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi := infraredCharacterMomentum_mem _
  have hFourier : (∑' x : Pt, c x *
      Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))) = d q :=
    infraredSymbol_lattice_fourier d
      (vacuumPlanarSpatial_sectionDiagonal_continuous O 0 w) hseam hc.of_norm q hq
  let χ : AddChar Pt ℂ := finiteVolumeJetChargeCharacter (jetBlackLabel w) q
  have hχ (x : Pt) : χ x = b x := by
    have hsign (w' : Fin 2) : jetLabelSign (jetBlackLabel w') = 1 := by
      fin_cases w' <;> norm_num [jetLabelSign, jetBlackLabel]
    change Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
      momentumPairing q (rgIntegerDisplacement x) : ℝ) : ℂ)) = b x
    rw [hsign w, one_mul]
  have hphase (x : Pt) : b (-x) = Complex.exp (-Complex.I *
      (momentumPairing q (rgIntegerDisplacement x) : ℂ)) := by
    unfold b
    congr 1
    simp only [momentumPairing, rgIntegerDisplacement, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    push_cast
    ring
  have hFourier' : (∑' x, c x * χ (-x)) = d q := by
    simpa only [hχ, hphase] using hFourier
  have hf : 1+d q*j = physicalTorusUVJetFactor G S O 0 i :=
    vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor G S O hO 0 i
  obtain ⟨_, hu, ht⟩ := vacuumPlanarSpatial_fieldGridWave_tendsto_of_memberReserves G S O hO hM 0 i
  have hb (x : Pt) : ‖b x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hBound (V : Finset Pt) (x : V) : ‖u V x‖ ≤ 2 ∧ ‖t V x‖ ≤ 2 :=
    vacuumPlanarSpatial_reducedGridWave_norm_le a b (hM 0 w).2.2.1
      (hM 0 w).2.2.2.1 hb V x
  have ht' (x : Pt) : Tendsto (fun V : Finset Pt => if hx : x ∈ V then t V ⟨x,hx⟩ else 0)
      atTop (𝓝 ((1+d q*j)⁻¹ * χ (-x))) := by
    simpa only [hf, hχ] using ht x
  let B := max (2 : ℝ) (1 + ‖j‖ * (∑' y, ‖c y‖ * 2))
  have hVBound (V : Finset Pt) (x : V) : ‖v V x‖ ≤ B := by
    have hSum : Summable (fun y : Pt => ‖c (y-x.val)‖ * 2) := by
      refine ((Equiv.addRight (-x.val)).summable_iff.mpr (hc.mul_right (2 : ℝ))).congr ?_
      intro y
      exact congrArg (fun z => ‖c z‖ * (2 : ℝ)) (sub_eq_add_neg y x.val).symm
    have hShift : (∑' y : Pt, ‖c (y-x.val)‖ * 2) = ∑' y, ‖c y‖ * 2 := by
      simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
        (Equiv.addRight (-x.val)).tsum_eq (fun y => ‖c y‖ * 2)
    have hLine : ‖∑ y : V, c (y.val-x.val) * t V y‖ ≤ ∑' y, ‖c y‖ * 2 := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      calc
        _ ≤ ∑ y : V, ‖c (y.val-x.val)‖ * 2 := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hBound V y).2 (norm_nonneg _)
        _ ≤ _ := by
          rw [Finset.sum_coe_sort V (fun y => ‖c (y-x.val)‖ * 2), ← hShift]
          exact hSum.sum_le_tsum V (fun _ _ => by positivity)
    dsimp only [v]
    apply (norm_sub_le _ _).trans (le_trans ?_ (le_max_right _ _))
    rw [hb, norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hLine (norm_nonneg j))
  refine ⟨B, (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _),
    fun V x => (hBound V x).1.trans (le_max_left _ _), hVBound, hu, fun x => ?_⟩
  have hv := vacuumPlanarSpatial_whiteZeroJet_tendsto c χ (d q) j
    ((hM 0 w).1 q) hc hFourier' t 2 (by norm_num) (fun V y => (hBound V y).2) ht' x
  simp only [hχ, hf, ← show r = (physicalTorusUVJetFactor G S O 0 i)⁻¹ from rfl] at hv
  refine hv.congr' (Eventually.of_forall fun V => ?_)
  by_cases h : x ∈ V
  · simp only [ite_eq_left h, dite_eq_left h, v, j]
  · simp only [ite_eq_right h, dite_eq_right h]

end TiltedIsing.Impl.RG.Packet3
