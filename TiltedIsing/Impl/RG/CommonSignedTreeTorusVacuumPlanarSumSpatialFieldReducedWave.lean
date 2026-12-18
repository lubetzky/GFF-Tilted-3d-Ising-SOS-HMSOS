-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWhiteWave
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldExteriorWave
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
import Mathlib.Tactic

/-! # Fourier evaluation and uniform bounds for the reduced emitted waves -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Topology Matrix

/-- The unabsorbed zero-jet line tests the opposite plane wave at the
original cutoff-one symbol. The selected inverse reserve places this
symbol inside the Fourier chart. -/
theorem vacuumPlanarSpatial_cutoffOneZeroJetFourier
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (w : Fin 2)
    (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) :
    let C := vacuumPlanarSectionDiagonal O 1 w
    let c (x : Pt) := shellInverseFourierInterpolation C (rgIntegerDisplacement x)
    Summable (fun x => ‖c x‖) →
    (∑' x : Pt, c x *
      Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))) = C q := by
  intro C c hc
  have hseam (x : Fin 2 → ℝ) (hx : ∃ i, 1/2 ≤ |x i|) : infraredUnitChart C x = 0 := by
    obtain ⟨i,hi⟩ := hx
    let z := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hz : Real.pi ≤ ‖z‖ := by
      have hpi : |2 * Real.pi| = 2 * Real.pi := abs_of_nonneg (by positivity)
      have h : Real.pi ≤ 2 * Real.pi * |x i| := by nlinarith [Real.pi_pos]
      fin_cases i
      · change Real.pi ≤ 2 * Real.pi * |x 0| at h
        exact h.trans (by simpa only [z,Real.norm_eq_abs,abs_mul,hpi] using norm_fst_le z)
      · change Real.pi ≤ 2 * Real.pi * |x 1| at h
        exact h.trans (by simpa only [z,Real.norm_eq_abs,abs_mul,hpi] using norm_snd_le z)
    change C z = 0
    by_contra h
    exact (not_lt_of_ge hz) (vacuumPlanarSpatial_sectionDiagonal_active P O hM 1 w z h)
  exact infraredSymbol_lattice_fourier C
    (vacuumPlanarSpatial_sectionDiagonal_continuous O 1 w) hseam hc.of_norm q hq

/-- Both section inverses send a unit-modulus plane wave to a wave of
uniform norm at most two, using the same strict half-row reserve. -/
theorem vacuumPlanarSpatial_reducedGridWave_norm_le
    (a b : Pt → ℂ) (ha : Summable (fun x => ‖a x‖))
    (hm : (∑' x, ‖a x‖) ≤ 1/2) (hb : ∀ x, ‖b x‖ = 1)
    (V : Finset Pt) (x : V) :
    let A : Matrix V V ℂ := fun u v => a (u.val-v.val)
    ‖((1+A)⁻¹ *ᵥ (fun y : V => b y.val)) x‖ ≤ 2 ∧
      ‖((1+A.transpose)⁻¹ *ᵥ (fun y : V => b (-y.val))) x‖ ≤ 2 := by
  intro A
  let e (x : Pt) := (Equiv.neg Pt).trans (Equiv.addLeft x)
  let f (x : Pt) := Equiv.addRight (-x)
  have he (x y : Pt) : e x y = x-y := by
    simp only [e,Equiv.trans_apply,Equiv.neg_apply,Equiv.coe_addLeft,sub_eq_add_neg]
  have hf (x y : Pt) : f x y = y-x := by
    simp only [f,Equiv.coe_addRight,sub_eq_add_neg]
  have hnorm (E : Pt → Pt ≃ Pt) (g : Pt → ℂ) (hg : ∀ x, ‖g x‖ = 1) :=
    vacuumPlanarSpatial_inverseWave_norm_le (fun u v => a (E u v)) g
      (r := 1/2) (M := 1) (by norm_num) (by norm_num) zero_le_one
      (fun u => (E u).summable_iff.mpr ha)
      (fun u => ((E u).tsum_eq (fun y => ‖a y‖)).trans_le hm)
      (fun u => (hg u).le) V x.val
  have hTwo : (1-(2:ℝ)⁻¹)⁻¹ = 2 := by norm_num
  refine ⟨?_,?_⟩
  · simpa only [he,A,dite_eq_left x.property,one_div,hTwo]
      using hnorm e b hb
  · have hT : A.transpose = (fun u v : V => a (v.val-u.val)) := by
      ext u v
      rfl
    rw [hT]
    simpa only [hf,dite_eq_left x.property,one_div,hTwo]
      using hnorm f (fun y => b (-y)) (fun y => hb (-y))

/-- The reduced emitted waves are uniformly bounded through spatial
exhaustion and converge on either charge with the cutoff-one inverse
jet factor. The white wave includes the unabsorbed zero-jet row. -/
theorem vacuumPlanarSpatial_cutoffOneReducedEmittedWaves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M₀ : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    {κ Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (hShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp') (i : Fin G.modes) :
    let w := (G.grid i).1
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    let P := sourceFastSetup S.family S.member
    let d := vacuumPlanarSectionDiagonal O 1 w
    let c (x : Pt) := shellInverseFourierInterpolation d (rgIntegerDisplacement x)
    let a (x : Pt) := shellInverseFourierInterpolation (fun k => d k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let b (x : Pt) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    let M (V : Finset Pt) : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let u (V : Finset Pt) := (1+M V)⁻¹ *ᵥ (fun y : V => b y.val)
    let t (V : Finset Pt) := (1+(M V).transpose)⁻¹ *ᵥ (fun y : V => b (-y.val))
    let v (V : Finset Pt) (x : V) := b (-x.val) -
      vacuumPlanarSectionJet P w q * ∑ y : V, c (y.val-x.val) * t V y
    let r := (physicalTorusUVJetFactor G S O 1 i)⁻¹
    ∃ B : ℝ, 0 ≤ B ∧ (∀ V x, ‖u V x‖ ≤ B) ∧ (∀ V x, ‖v V x‖ ≤ B) ∧
      (∀ x, Tendsto (fun V : Finset Pt => if hx : x ∈ V then u V ⟨x,hx⟩ else 0) atTop (𝓝 (r*b x))) ∧
      (∀ x, Tendsto (fun V : Finset Pt => if hx : x ∈ V then v V ⟨x,hx⟩ else 0) atTop (𝓝 (r*b (-x)))) := by
  intro w q P d c a b M u t v r
  let j := vacuumPlanarSectionJet P w q
  obtain ⟨⟨hc₀⟩,⟨hn⟩,_,_⟩ := hShell
  have hc : Summable (fun x => ‖c x‖) :=
    vacuumPlanarSpatial_cutoffOneZeroJetRow_summable P O hM hc₀ hn w
  have hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi := infraredCharacterMomentum_mem _
  have hFourier := vacuumPlanarSpatial_cutoffOneZeroJetFourier P O hM w q hq hc
  let χ : AddChar Pt ℂ := finiteVolumeJetChargeCharacter (jetBlackLabel w) q
  have hχ (x : Pt) : χ x = b x := by
    have hsign (f : Fin 2) : jetLabelSign (jetBlackLabel f) = 1 := by
      fin_cases f <;> norm_num [jetLabelSign,jetBlackLabel]
    change Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
      momentumPairing q (rgIntegerDisplacement x) : ℝ) : ℂ)) = b x
    rw [hsign w,one_mul]
  have hphase (x : Pt) : b (-x) = Complex.exp (-Complex.I *
      (momentumPairing q (rgIntegerDisplacement x) : ℂ)) := by
    unfold b
    congr 1
    simp only [momentumPairing,rgIntegerDisplacement,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
    push_cast
    ring
  have hFourier' : (∑' x, c x * χ (-x)) = d q := by
    simpa only [hχ,hphase] using hFourier
  have hf : 1+d q*j = physicalTorusUVJetFactor G S O 1 i :=
    vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor G S O hO 1 i
  obtain ⟨_,hu,ht⟩ := vacuumPlanarSpatial_fieldGridWave_tendsto_of_memberReserves G S O hO hM 1 i
  have hb (x : Pt) : ‖b x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hB (V : Finset Pt) (x : V) : ‖u V x‖ ≤ 2 ∧ ‖t V x‖ ≤ 2 :=
    vacuumPlanarSpatial_reducedGridWave_norm_le a b (hM 1 w).2.2.1 (hM 1 w).2.2.2.1 hb V x
  have ht' (x : Pt) : Tendsto (fun V : Finset Pt => if hx : x ∈ V then t V ⟨x,hx⟩ else 0)
      atTop (𝓝 ((1+d q*j)⁻¹ * χ (-x))) := by
    simpa only [hf,hχ] using ht x
  have hv (x : Pt) := vacuumPlanarSpatial_whiteZeroJet_tendsto c χ (d q) j
    ((hM 1 w).1 q) hc hFourier' t 2 (by norm_num) (fun V y => (hB V y).2) ht' x
  let B := max (2:ℝ) (1 + ‖j‖ * (∑' y, ‖c y‖*2))
  refine ⟨B,(by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _),
    fun V x => (hB V x).1.trans (le_max_left _ _),?_,hu,?_⟩
  · intro V x
    have ha : Summable (fun y : Pt => ‖c (y-x.val)‖*2) := by
      refine ((Equiv.addRight (-x.val)).summable_iff.mpr (hc.mul_right (2:ℝ))).congr ?_
      intro y
      exact congrArg (fun z => ‖c z‖ * (2:ℝ)) (sub_eq_add_neg y x.val).symm
    have hs : (∑' y : Pt, ‖c (y-x.val)‖*2) = ∑' y, ‖c y‖*2 := by
      simpa only [Equiv.coe_addRight,sub_eq_add_neg] using
        (Equiv.addRight (-x.val)).tsum_eq (fun y => ‖c y‖*2)
    have he : ‖∑ y : V, c (y.val-x.val) * t V y‖ ≤ ∑' y, ‖c y‖*2 := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      calc
        _ ≤ ∑ y : V, ‖c (y.val-x.val)‖*2 := Finset.sum_le_sum
          (fun y _ => mul_le_mul_of_nonneg_left (hB V y).2 (norm_nonneg _))
        _ ≤ _ := by
          rw [Finset.sum_coe_sort V (fun y => ‖c (y-x.val)‖*2), ← hs]
          exact ha.sum_le_tsum V (fun y _ => mul_nonneg (norm_nonneg _) (by norm_num))
    refine le_trans (norm_sub_le _ _) (le_trans ?_ (le_max_right _ _))
    rw [hb,norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (norm_nonneg j))
  · intro x
    have hl : Tendsto (fun V : Finset Pt =>
        if x ∈ V then b (-x) - j * ∑ y : V, c (y.val-x) * t V y else 0)
        atTop (𝓝 (r*b (-x))) := by
      simpa only [hχ,hf,r] using hv x
    refine hl.congr' (Eventually.of_forall fun V => ?_)
    by_cases h : x ∈ V
    · simp only [ite_eq_left h,dite_eq_left h,v,j]
    · simp only [ite_eq_right h,dite_eq_right h]

/-- The actual exterior lift of the two reduced waves converges on
each retained native mode. The black and white limits have the same
jet factor before the signed physical colour normalizations. -/
theorem vacuumPlanarSpatial_cutoffOneEmittedConvolution_tendsto
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hF : S.family.source.chart = kasteleynFamilyChart D.weights)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ C.scale)
    (hboundary : 2*C.scale < firstIntegrationBoundaryScale D.weights)
    (hsep : 6*C.scale < ‖liquidRootPlus D.weights - liquidRootMinus D.weights‖)
    (hprofile : ∀ k, D.externalMultiplier S.member k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2*C.scale) k)
    {M₀ κ Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    (hShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (i : Fin G.modes) (s : Pt) :
    let Γ := torusFirstStepModePeriodLattice T
    let A := physicalNativeShellChart (movingNativeChart O)
    let q (D : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
    let w := (G.grid i).1
    let P := sourceFastSetup S.family S.member
    let d := vacuumPlanarSectionDiagonal O 1 w
    let j := vacuumPlanarSectionJet P w (q O i)
    let c (x : Pt) := shellInverseFourierInterpolation d (rgIntegerDisplacement x)
    let a (x : Pt) := shellInverseFourierInterpolation (fun k => d k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let b (p : ℝ × ℝ) (x : Pt) :=
      Complex.exp (Complex.I * (momentumPairing p (rgIntegerDisplacement x) : ℂ))
    let M (V : Finset Pt) : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let u (V : Finset Pt) := (1+M V)⁻¹ *ᵥ (fun y : V => b (q O i) y.val)
    let t (V : Finset Pt) := (1+(M V).transpose)⁻¹ *ᵥ (fun y : V => b (q O i) (-y.val))
    let v (V : Finset Pt) (x : V) := b (q O i) (-x.val) - j * ∑ y : V, c (y.val-x.val) * t V y
    let p := O.shell.p w
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    let r := (physicalTorusUVJetFactor G S O 1 i)⁻¹
    i ∈ coefficientRgRetainedCutoffModes A 1 (q A) →
      Tendsto (fun V : Finset Pt =>
        ∑ x : V, D.externalKernel S.member (s-x.val) * (b p x.val * u V x)) atTop (𝓝 (r*b k s)) ∧
      Tendsto (fun V : Finset Pt =>
        ∑ x : V, D.externalKernel S.member (x.val-s) * (b p (-x.val) * v V x)) atTop (𝓝 (r*b k (-s))) := by
  intro Γ A q w P d j c a b M u t v p k r hi
  obtain ⟨B,hB,hu,hv,hu₀,hv₀⟩ :=
    vacuumPlanarSpatial_cutoffOneReducedEmittedWaves G S O hO hM hShell i
  exact vacuumPlanarSpatial_fieldExteriorWave_tendsto G S O hO D hF hscale hboundary hsep hprofile
    i u v B hB hu hv s hi hu₀ hv₀

end TiltedIsing.Impl.RG.Packet3

