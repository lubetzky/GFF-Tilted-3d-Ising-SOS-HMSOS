-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCovarianceExit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionModeWave
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNativeForestTaylor
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import TiltedIsing.Impl.RG.JetKernelLatticeConvolution
import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
import TiltedIsing.Impl.RG.InfraredTorusRemainderFourier
import Mathlib.Tactic

/-! # Fourier coefficients of the internal plane correction paths -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Matrix

private theorem uvConvolution_hasSum_fourier
    (B A : Pt → ℂ) (χ : AddChar Pt ℂ) (hχ : ∀ x, ‖χ x‖ = 1)
    (hB : Summable (fun x => ‖B x‖)) (hA : Summable (fun x => ‖A x‖))
    {b a : ℂ} (hb : HasSum (fun x => B x * χ (-x)) b)
    (ha : HasSum (fun x => A x * χ (-x)) a) :
    let F (x : Pt) := ∑' y : Pt, B (x - y) * A y
    Summable (fun x => ‖F x‖) ∧ HasSum (fun x => F x * χ (-x)) (b * a) := by
  intro F
  let e := jetConvolutionPositionEquiv
  let f (p : Pt × Pt) := B (p.1 - p.2) * A p.2
  have habs : Summable (fun p => ‖f p‖) := by
    apply e.summable_iff.mp
    refine (hB.mul_norm hA).congr (fun p => ?_)
    change ‖B p.1 * A p.2‖ = ‖B ((p.1 + p.2) - p.2) * A p.2‖
    rw [add_sub_cancel_right]
  have hparts := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp habs
  refine ⟨hparts.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_), ?_⟩
  · exact norm_tsum_le_tsum_norm (hparts.1 x)
  · have hs : HasSum (fun p => f p * χ (-p.1)) (b * a) := by
      have hprod : Summable (fun p : Pt × Pt => (B p.1 * χ (-p.1)) * (A p.2 * χ (-p.2))) :=
        ((hB.mul_norm hA).congr (fun p => by simp [hχ])).of_norm
      apply e.hasSum_iff.mp
      refine (hb.mul ha hprod).congr_fun (fun p => ?_)
      symm
      change (B p.1 * χ (-p.1)) * (A p.2 * χ (-p.2)) =
        (B ((p.1 + p.2) - p.2) * A p.2) * χ (-(p.1 + p.2))
      rw [add_sub_cancel_right, neg_add, AddChar.map_add_eq_mul]
      ring
    have hr (x : Pt) :
        HasSum (fun y => f (x,y) * χ (-x)) (F x * χ (-x)) :=
      ((hparts.1 x).of_norm.hasSum).mul_right _
    exact hs.prod_fiberwise hr

private theorem uvPlaneInsertionAt_hasSum_fourier
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) (b j : JetLeg) :
    let f := physicalT3UVPlaneInsertionAt P O true b j
    let χ := finiteVolumeJetChargeCharacter (jetBlackLabel 0) q
    Summable (fun x => ‖f x‖) ∧ HasSum (fun x => f x * χ (-x))
      (-(∑ h, physicalT3UVPairSymbol O q b h * physicalT3UVLocalMatrix P j h)) := by
  intro f χ
  let J := physicalT3UVLocalMatrix P
  have h (v : JetLeg) := physicalT3_uvCorrectionPair_hasSum_fourier P O hM hC q hq b v
  constructor
  · apply summable_norm_iff.mpr
    exact (summable_sum (fun v (_ : v ∈ Finset.univ) => (h v).1.of_norm.mul_right (J j v))).neg
  · have hh := (hasSum_sum (s := Finset.univ)
        (fun v (_ : v ∈ Finset.univ) => ((h v).2.mul_right (J j v)))).neg
    refine hh.congr_fun (fun x => ?_)
    simp only [f, physicalT3UVPlaneInsertionAt, ite_true, χ, J, neg_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => by ring)

private theorem uvCovarianceSymbol_eq_modeJet
    (O : AdaptedInfraredCutoffData) (q : ℝ × ℝ) (u v : JetLeg) :
    physicalT3UVPairSymbol O q u v =
      if v.1.val % 2 = 1 then
        physicalT3UVModeJet true (infraredLabelFlavor v.1) q u *
          (jetLegMultiplier v.1 v.2 q * vacuumPlanarSectionDiagonal O 0 (infraredLabelFlavor v.1) q)
      else 0 := by
  have h : (u.1.val % 2 = 0 ∧ infraredLabelFlavor u.1 = infraredLabelFlavor v.1) ↔
      u.1 = jetBlackLabel (infraredLabelFlavor v.1) := by
    constructor
    · rintro ⟨hc, hf⟩
      apply Fin.ext
      rw [← hf]
      change u.1.val = 2 * (u.1.val / 2)
      omega
    · intro he
      rw [he]
      generalize infraredLabelFlavor v.1 = ω
      fin_cases ω <;> decide
  by_cases hv : v.1.val % 2 = 1
  · simp only [physicalT3UVPairSymbol, physicalT3UVModeJet, hv, ite_true]
    simp only [true_and, h]
    split_ifs with hu
    · have hf := (h.mpr hu).2
      rw [hf, mul_assoc]
    · simp
  · simp [physicalT3UVPairSymbol, hv]

/-- The actual whole-plane order-(n) internal contraction, rooted at its
white endpoint, is absolutely summable in its relative coordinate. Its
Fourier series has the bare pairing symbol and exactly (n) signed
compensator insertions. Both derivative labels remain in the pairing. -/
theorem physicalT3_uvPlaneCovariancePower_hasSum_fourier
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) (n : ℕ) (u v : JetLeg) :
    let C := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let F (u : JetLeg) (x : Pt) := physicalT3PlanePowers (physicalT3UVPlaneInsertion P O true)
      (fun y => C.value y (v,0)) n (u,x)
    let χ := finiteVolumeJetChargeCharacter (jetBlackLabel 0) q
    let w := infraredLabelFlavor v.1
    let a := -(vacuumPlanarSectionDiagonal O 0 w q * vacuumPlanarSectionJet P w q)
    Summable (fun x => ‖F u x‖) ∧
      HasSum (fun x => F u x * χ (-x)) (a ^ n * physicalT3UVPairSymbol O q u v) := by
  intro C F χ w a
  induction n generalizing u with
  | zero =>
    simpa only [F, physicalT3PlanePowers, pow_zero, one_mul, C, χ] using
      physicalT3_uvCorrectionPair_hasSum_fourier P O hM hC q hq u v
  | succ n ih =>
    let F₀ (u : JetLeg) (x : Pt) := physicalT3PlanePowers (physicalT3UVPlaneInsertion P O true)
      (fun y => C.value y (v,0)) n (u,x)
    let B (j : JetLeg) := physicalT3UVPlaneInsertionAt P O true u j
    let b (j : JetLeg) := -(∑ h, physicalT3UVPairSymbol O q u h * physicalT3UVLocalMatrix P j h)
    let U (j : JetLeg) (x : Pt) := ∑' y : Pt, B j (x-y) * F₀ j y
    have hχ (x : Pt) : ‖χ x‖ = 1 := by
      change ‖Complex.exp (Complex.I * ((_ : ℝ) : ℂ))‖ = 1
      exact Complex.norm_exp_I_mul_ofReal _
    have hB (j : JetLeg) := uvPlaneInsertionAt_hasSum_fourier P O hM hC q hq u j
    have hU (j : JetLeg) : Summable (fun x => ‖U j x‖) ∧
        HasSum (fun x => U j x * χ (-x)) (b j * (a ^ n * physicalT3UVPairSymbol O q j v)) :=
      uvConvolution_hasSum_fourier (B j) (F₀ j) χ hχ (hB j).1 (ih j).1 (hB j).2 (ih j).2
    have hsplit (x : Pt) : F u x = ∑ j, U j x := by
      have hs : Summable (fun d : JetLeg × Pt => B d.1 (x-d.2) * F₀ d.1 d.2) := by
        apply Summable.of_norm
        apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        refine ⟨fun j => ?_, Summable.of_finite⟩
        have hb : Summable (fun y => ‖B j (x-y)‖) := by
          let e := (Equiv.neg Pt).trans (Equiv.addLeft x)
          change Summable ((fun y => ‖B j y‖) ∘ e)
          exact e.summable_iff.mpr (hB j).1
        let K : ℝ := ∑' y, ‖F₀ j y‖
        refine (hb.mul_right K).of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((ih j).1.le_tsum y (fun _ _ => norm_nonneg _))
          (norm_nonneg _)
      change (∑' d : JetLeg × Pt, physicalT3UVPlaneInsertion P O true (u,x) d * F₀ d.1 d.2) = _
      simp only [physicalT3_uvPlaneInsertion_eq_displacement, ite_true, B, U]
      rw [hs.tsum_prod, tsum_fintype]
    simp only [hsplit]
    refine ⟨summable_norm_iff.mpr (summable_sum fun j (_ : j ∈ Finset.univ) => (hU j).1.of_norm), ?_⟩
    simp only [Finset.sum_mul]
    have hsum := hasSum_sum (s := Finset.univ)
      (fun j (_ : j ∈ Finset.univ) => (hU j).2)
    convert hsum using 1
    by_cases hv : v.1.val % 2 = 1
    · let c := jetLegMultiplier v.1 v.2 q * vacuumPlanarSectionDiagonal O 0 w q
      have he (j : JetLeg) : physicalT3UVPairSymbol O q j v = physicalT3UVModeJet true w q j * c := by
        rw [uvCovarianceSymbol_eq_modeJet, ite_eq_left hv]
      simp only [he]
      rw [show (∑ j, b j * (a ^ n * (physicalT3UVModeJet true w q j * c))) =
        (a ^ n * c) * ∑ j, b j * physicalT3UVModeJet true w q j by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)]
      rw [show (∑ j, b j * physicalT3UVModeJet true w q j) =
        a * physicalT3UVModeJet true w q u from
        physicalT3_uvInsertionSymbol_mul_modeJet P O true w q u]
      rw [pow_succ]
      ring
    · simp [uvCovarianceSymbol_eq_modeJet, hv]

/-- On the actual shifted flavour grid the internal correction of each
compensator order is the signed image sum of the rooted plane power.
The zero image uses the given plane lifts. The local gauge multiplies
each image by the character at its actual displacement. -/
theorem physicalT3_uvPlaneCovariancePower_hasSum_gridImages
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (n : ℕ) (w : Fin 2) (b c : JetMultiIndex) (x y : Pt) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := G.flavorTwist O
    let P := sourceFastSetup S.family S.member
    let C := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let f (z : Pt) := physicalT3PlanePowers (physicalT3UVPlaneInsertion P O true)
      (fun a => C.value a ((jetWhiteLabel w,c),0)) n ((jetBlackLabel w,b),z)
    let image (γ : Γ) := τ w ((x-y) + γ.val) * f ((x-y) + γ.val)
    let g (a : Fin 2) (q : ℝ × ℝ) := vacuumPlanarSectionDiagonal O 0 a q *
      (-(vacuumPlanarSectionDiagonal O 0 a q * vacuumPlanarSectionJet P a q)) ^ n
    Summable (fun γ => ‖image γ‖) ∧
      HasSum image (finiteVolumeBBFGridPairing Γ τ g (w,b,(x : Pt ⧸ Γ)) (w,c,(y : Pt ⧸ Γ))) := by
  intro Γ τ P C f image g
  have hτ : ∀ a z, ‖τ a z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  have hn : Summable (fun z => ‖f z‖) :=
    (physicalT3_uvPlaneCovariancePower_hasSum_fourier P O hR hC 0 (by simp [Real.pi_nonneg])
      n (jetBlackLabel w,b) (jetWhiteLabel w,c)).1
  have hFourier (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) :
      (∑' z : Pt, f z * Complex.exp (-Complex.I * (momentumPairing q (z.1,z.2) : ℂ))) =
        jetShellJetSymbol w (g w) b c q := by
    have hf := (physicalT3_uvPlaneCovariancePower_hasSum_fourier P O hR hC q hq
      n (jetBlackLabel w,b) (jetWhiteLabel w,c)).2.tsum_eq
    dsimp only at hf
    have hphase (z : Pt) : finiteVolumeJetChargeCharacter (jetBlackLabel 0) q (-z) =
        Complex.exp (-Complex.I * (momentumPairing q (z.1,z.2) : ℂ)) := by
      change Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel 0) *
        momentumPairing q (rgIntegerDisplacement (-z)) : ℝ) : ℂ)) = _
      have hsign : jetLabelSign (jetBlackLabel 0) = 1 := by
        norm_num [jetLabelSign, jetBlackLabel]
      rw [hsign, one_mul]
      congr 1
      simp only [momentumPairing, rgIntegerDisplacement, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
      push_cast
      ring
    simp_rw [hphase] at hf
    rw [hf]
    have hflB : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
    have hflW : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
    have hB : (jetBlackLabel w).val % 2 = 0 := by fin_cases w <;> decide
    have hW : (jetWhiteLabel w).val % 2 = 1 := by fin_cases w <;> decide
    simp only [physicalT3UVPairSymbol, hflB, hflW, hB, hW, eq_self, and_self, ite_true,
      jetShellJetSymbol, g]
    ring
  have hAbs : Summable (fun γ => ‖image γ‖) := by
    simp only [image, norm_mul, hτ, one_mul]
    exact hn.comp_injective (i := fun γ : Γ => x-y+γ.val)
      (fun _ _ h => Subtype.ext (add_left_cancel h))
  refine ⟨hAbs, hAbs.of_norm.hasSum_iff.mpr ?_⟩
  have himages : (∑' γ, image γ) = τ w (x-y) * infraredTorusImageCovariance Γ (τ w) f (x-y) := by
    rw [infraredTorusImageCovariance_eq_image_sum, ← tsum_mul_left]
    exact tsum_congr fun γ => by simp only [image, AddChar.map_add_eq_mul, mul_assoc]
  rw [himages, infraredTorusImageCovariance_fourier_of_lattice_fourier Γ (τ w) (hτ w) f hn
    (jetShellJetSymbol w (g w) b c) hFourier]
  simp only [finiteVolumeBBFGridPairing, ite_true, finiteVolumeJetGaugeShell,
    jetFiniteVolumeShellJet, ← QuotientAddGroup.mk_sub]
  simp only [infraredShiftedCharacter_planeWave Γ (τ w) (hτ w),
    infraredTorusImageEquiv_quotient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  let p := τ w (x-y)
  let l := τ w (infraredTorusImageEquiv Γ ((↑(x-y) : Pt ⧸ Γ), 0))
  let N : ℂ := (Fintype.card (Pt ⧸ Γ) : ℂ)⁻¹
  let K := jetShellJetSymbol w (g w) b c
    (infraredCharacterMomentum (infraredShiftedCharacter Γ (τ w) χ))
  let d := χ ((x-y : Pt) : Pt ⧸ Γ)
  have hp : p ≠ 0 := ((τ w).val_isUnit _).ne_zero
  have hl : l ≠ 0 := ((τ w).val_isUnit _).ne_zero
  change p * (N * (K * (p⁻¹ * d))) = l * (N * (K * (l⁻¹ * d)))
  calc
    _ = (p * p⁻¹) * (N * K * d) := by ring
    _ = (l * l⁻¹) * (N * K * d) := by rw [mul_inv_cancel₀ hp, mul_inv_cancel₀ hl]
    _ = _ := by ring

/-- The coefficient on the native sampled grid can use the very same
relative-link power as the selected and residual entries of a tagged forest.
The plane image series retains both jets and the original quotient gauge. -/
theorem physicalT3_uvPlaneCovariancePower_hasSum_nativeSamples
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (n : ℕ) (w : Fin 2) (b c : JetMultiIndex) (x y : Pt) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := G.flavorTwist O
    let P := sourceFastSetup S.family S.member
    let C := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let f (z : Pt) := physicalT3PlanePowers (physicalT3UVPlaneInsertion P O true)
      (fun a => C.value a ((jetWhiteLabel w,c),0)) n ((jetBlackLabel w,b),z)
    let image (γ : Γ) := τ w ((x-y) + γ.val) * f ((x-y) + γ.val)
    Summable (fun γ => ‖image γ‖) ∧
      HasSum image (∑ i : Fin G.modes,
        finiteVolumeBBFGridBlack Γ τ (w,b,(x : Pt ⧸ Γ)) (G.grid i) *
          (physicalTorusUVIntegratedDiagonal G O 0 i * uvTaggedLinkPower G S O n i) *
          finiteVolumeBBFGridWhite Γ τ (w,c,(y : Pt ⧸ Γ)) (G.grid i)) := by
  intro Γ τ P C f image
  have hτ : ∀ a z, ‖τ a z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  obtain ⟨habs, hsum⟩ := physicalT3_uvPlaneCovariancePower_hasSum_gridImages G S O hR hC n w b c x y
  refine ⟨habs, ?_⟩
  let g (a : Fin 2) (q : ℝ × ℝ) := vacuumPlanarSectionDiagonal O 0 a q *
    (-(vacuumPlanarSectionDiagonal O 0 a q * vacuumPlanarSectionJet P a q)) ^ n
  have hspectral : finiteVolumeBBFGridPairing Γ τ g (w,b,(x : Pt ⧸ Γ)) (w,c,(y : Pt ⧸ Γ)) =
      ∑ i : Fin G.modes, finiteVolumeBBFGridBlack Γ τ (w,b,(x : Pt ⧸ Γ)) (G.grid i) *
        (physicalTorusUVIntegratedDiagonal G O 0 i * uvTaggedLinkPower G S O n i) *
        finiteVolumeBBFGridWhite Γ τ (w,c,(y : Pt ⧸ Γ)) (G.grid i) := by
    rw [finiteVolumeBBFGridPairing_eq_sum Γ τ hτ, ← G.grid.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    let q := finiteVolumeBBFGridMomentum Γ τ (G.grid i)
    let a := (G.grid i).1
    have hdiag : vacuumPlanarSectionDiagonal O 0 a q = physicalTorusUVIntegratedDiagonal G O 0 i := rfl
    have hfactor := vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor G S O hO 0 i
    change 1 + vacuumPlanarSectionDiagonal O 0 a q * vacuumPlanarSectionJet P a q = _ at hfactor
    have hp : uvTaggedLinkPower G S O n i =
        (-(vacuumPlanarSectionDiagonal O 0 a q * vacuumPlanarSectionJet P a q)) ^ n := by
      have h := (uvTaggedImagePower_hasSum_planeLinks_of_memberReserves G S O hO hR i n).2.tsum_eq
      change uvTaggedLinkPower G S O n i =
        (-(physicalTorusUVIntegratedDiagonal G O 0 i *
          witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹))) ^ n at h
      have hf : vacuumPlanarSectionDiagonal O 0 a q * vacuumPlanarSectionJet P a q =
          physicalTorusUVIntegratedDiagonal G O 0 i *
            witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) :=
        add_left_cancel (show (1 : ℂ) + _ = 1 + _ from hfactor)
      rw [hf]
      exact h
    change _ * (vacuumPlanarSectionDiagonal O 0 a q *
      (-(vacuumPlanarSectionDiagonal O 0 a q * vacuumPlanarSectionJet P a q)) ^ n) * _ = _
    rw [← hp, hdiag]
  exact hspectral ▸ hsum

private theorem uvPlaneCovariancePower_translate
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (n : ℕ) (u v : JetLeg) (x y : Pt) :
    let C := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let A := physicalT3UVPlaneInsertion P O true
    physicalT3PlanePowers A (fun a => C.value a (v,y)) n (u,x) =
      physicalT3PlanePowers A (fun a => C.value a (v,0)) n (u,x-y) := by
  intro C A
  induction n generalizing u x with
  | zero =>
    simpa only [physicalT3PlanePowers, sub_add_cancel, zero_add] using
      C.translate y (u,x-y) (v,0)
  | succ n ih =>
    let e := Equiv.prodCongr (Equiv.refl JetLeg) (Equiv.addRight y)
    simp only [physicalT3PlanePowers]
    rw [← e.tsum_eq]
    apply tsum_congr
    intro j
    have he : (e j).1 = j.1 ∧ (e j).2 = j.2 + y := ⟨rfl, rfl⟩
    rw [ih (e j).1 (e j).2, he.1, he.2, add_sub_cancel_right]
    simp only [A, physicalT3_uvPlaneInsertion_eq_displacement, ite_true, he.1, he.2,
      sub_sub, add_comm y j.2]

/-- At a pair of lifted sites in the fixed section, the original sampled
covariance coefficient minus the finite plane contraction is the sum of
the nonprincipal torus images and the signed plane first exits. The
identity can be applied to either an original selected or residual pair. -/
theorem physicalT3_uvNativeCovariancePower_sub_section_eq_images_add_exits
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (n : ℕ) (w : Fin 2) (b c : JetMultiIndex) (x y : V) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := G.flavorTwist O
    let P := sourceFastSetup S.family S.member
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let M := physicalT3NeumannInsertion C J true
    let A := physicalT3UVPlaneInsertion P O true
    let i := ix.symm ((jetBlackLabel w,b),x)
    let j := ix.symm ((jetWhiteLabel w,c),y)
    let loc := physicalT3CorrectionSectionCoord ix
    let f (z : Pt) := physicalT3PlanePowers A
      (fun a => g.value a ((jetWhiteLabel w,c),0)) n ((jetBlackLabel w,b),z)
    let native := ∑ k : Fin G.modes,
      finiteVolumeBBFGridBlack Γ τ (w,b,(x.val : Pt ⧸ Γ)) (G.grid k) *
        (physicalTorusUVIntegratedDiagonal G O 0 k * uvTaggedLinkPower G S O n k) *
        finiteVolumeBBFGridWhite Γ τ (w,c,(y.val : Pt ⧸ Γ)) (G.grid k)
    let exit r := physicalT3UVSectionExit P O ix true
      (physicalT3PlanePowers A (fun a => g.value a (loc j)) r)
    (τ w (x.val-y.val))⁻¹ * native - (C * (-(J.transpose * C)) ^ n) i j =
      firstStepImageRemainder Γ ((τ w).compAddMonoidHom Γ.subtype) f (x.val-y.val) +
        ∑ k : Fin n, (((M ^ k.val) *ᵥ exit (n-(k.val+1))) i) := by
  intro Γ τ P g C J M A i j loc f native exit
  obtain ⟨_, hsum⟩ := physicalT3_uvPlaneCovariancePower_hasSum_nativeSamples
    G S O hO hR hC n w b c x.val y.val
  let d := x.val-y.val
  have hu : τ w d ≠ 0 := ((τ w).val_isUnit _).ne_zero
  have hperiod : HasSum (fun γ : Γ => τ w γ.val * f (d+γ.val)) ((τ w d)⁻¹ * native) := by
    refine (hsum.mul_left (τ w d)⁻¹).congr_fun (fun γ => ?_)
    change _ = (τ w d)⁻¹ * (τ w (d+γ.val) * f (d+γ.val))
    rw [AddChar.map_add_eq_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  have hnonprincipal := infraredTorusImageCovariance_sub_eq_firstStepImageRemainder
    Γ (τ w) f d hperiod.summable
  rw [infraredTorusImageCovariance_eq_image_sum, hperiod.tsum_eq] at hnonprincipal
  have hlocal (a : JetLeg) (z : V) : loc (ix.symm (a,z)) = (a,z.val) := by
    simp only [loc, physicalT3CorrectionSectionCoord, Equiv.apply_symm_apply]
  have hplane := (physicalT3_uvSectionCovariance_add_firstExits_eq_planePower
    P O hC ix n i j).2
  change (C * (-(J.transpose * C)) ^ n) i j +
     (∑ k : Fin n, (((M ^ k.val) *ᵥ exit (n-(k.val+1))) i)) =
      physicalT3PlanePowers A (fun a => g.value a (loc j)) n (loc i) at hplane
  rw [hlocal (jetBlackLabel w,b) x, hlocal (jetWhiteLabel w,c) y,
    uvPlaneCovariancePower_translate] at hplane
  change _ = f d at hplane
  linear_combination hnonprincipal - hplane

end TiltedIsing.Impl.RG.Packet3
