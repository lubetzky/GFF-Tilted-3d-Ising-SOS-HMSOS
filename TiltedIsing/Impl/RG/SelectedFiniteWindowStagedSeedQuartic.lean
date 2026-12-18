-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedContactRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedShellContact
import TiltedIsing.Impl.Reference.QuarticCommonDivisorReadout
import TiltedIsing.Impl.Reference.PlanePureQuarticSymbol
import TiltedIsing.Impl.Reference.PlaneLabelMassPlane

/-! # Absolute price of the actual staged quartic seed read -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3 Packet7R1

private theorem stagedSeedQuarticRawMass_le
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (v : ∀ p : SectorWord 0, VM p.1 0) (x : ℝ≥0∞) (hx : x < ⊤)
    (hMass : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ x) :
    let read (p : SelectedScalarInputWord) :=
      nativePositionContactAmplitude
        (nativePositionTrimOfPositive (selectedPlaneDirections ∘ p.2) p.1.property.1 p.1.property.2
          (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP (Prod.fst ∘ p.2) 1 (v ⟨p.1.val,p.2,Fin.elim0⟩)
        (.inr nativePositionLocalQuarticColors)
    (∑' p, ‖read p‖ₑ) ≤ (24 * ENNReal.ofReal ((ρ^4)⁻¹)) * x := by
  intro read
  let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  have he : Function.Injective e := by
    rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
    have : n = m := congrArg Sigma.fst h
    subst m
    have : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
    subst q
    rfl
  let mass (p : SectorWord 0) :=
    nativePositionPlaneLabelMass κ ρ 1 (selectedPlaneDirections ∘ p.2.1) (v p)
  have hPrice : (∑' p, mass (e p)) ≤ x :=
    (ENNReal.tsum_comp_le_tsum_of_injective he mass).trans hMass
  obtain ⟨hWord,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρ 0 v x hx (by simpa [stagedScale] using hMass)
  have hRead (p : SelectedScalarInputWord) : ‖read p‖ₑ ≤ 24 * ENNReal.ofReal ((ρ^4)⁻¹) * mass (e p) := by
    let dirs := selectedPlaneDirections ∘ p.2
    let tr := nativePositionTrimOfPositive dirs p.1.property.1 p.1.property.2 (nativePositionSourceDegree_le 0)
    let μ := v (e p)
    let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    have hμ : (∫⁻ y, referencePlanar_steinerWeight κ ((1 : ℝ) • y) ∂μ.variation) < ⊤ := by
      simpa only [ordinaryPlaneWordMass, finiteWindowOrdinaryAsPlaneWords, stagedScale, pow_zero, inv_one, e, μ] using
        hWord ⟨p.1.val,0,p.2,Fin.elim0⟩
    let _ : Nonempty (Slots p.1.val 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    let _ : IsFiniteMeasure μ.variation := ⟨by
      rw [← lintegral_one]
      exact (lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ.le ((1 : ℝ) • y))).trans_lt hμ⟩
    let _ : IsFiniteMeasure (0 : VM p.1.val 0).variation := by
      rw [VectorMeasure.variation_zero]
      infer_instance
    have h := nativePositionOrdinaryContactAmplitudeP_sub_enorm_le_engineeringMass tr 1 κ ρ
      one_pos le_rfl hκ hρ p.1.property.2 (Prod.fst ∘ p.2) μ 0 hμ (by simp)
    have hZero : nativePositionContactAmplitude tr nativePositionTrimGeometryP
        (Prod.fst ∘ p.2) 1 (0 : VM p.1.val 0) lab = 0 :=
      planeContactAmplitude_zero tr (Prod.fst ∘ p.2) lab
    simpa only [read, mass, tr, dirs, μ, lab, nativePositionPlaneLabelMass, hZero, sub_zero,
      Real.sqrt_one, mul_one, one_pow, div_one, add_zero] using h.1
  have hSum : (∑' p, ‖read p‖ₑ) ≤ (24 * ENNReal.ofReal ((ρ^4)⁻¹)) * x := by
    refine (ENNReal.tsum_le_tsum hRead).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hPrice
  exact hSum

/-- The actual lifted seed has an absolutely summable signed quartic
read, bounded by its ordinary weighted mass with constants uniform in
the selected chart. -/
theorem finiteWindowStagedSeedQuartic_summable_and_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (v : ∀ p : SectorWord 0, VM p.1 0) (x : ℝ≥0∞) (hx : x < ⊤)
    (hMass : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ x) :
    let D := packet7C3SelectedChart P i
    let read (p : SelectedScalarInputWord) :=
      nativePositionContactAmplitude
        (nativePositionTrimOfPositive (selectedPlaneDirections ∘ p.2) p.1.property.1 p.1.property.2
          (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP (Prod.fst ∘ p.2) 1 (v ⟨p.1.val,p.2,Fin.elim0⟩)
        (.inr nativePositionLocalQuarticColors)
    Summable read ∧
      ‖((packet7C3Parameters D).sqrtDisc : ℂ)^2 * ∑' p, read p‖ₑ ≤
        ENNReal.ofReal ((2*(1+b*s.val))^2) * (24 * ENNReal.ofReal ((ρ^4)⁻¹)) * x := by
  intro D read
  have hSum := stagedSeedQuarticRawMass_le κ ρ hκ hρ v x hx hMass
  have hFin : (∑' p, ‖read p‖ₑ) < ⊤ := hSum.trans_lt (by finiteness)
  refine ⟨(tsum_enorm_ne_top_iff_summable_norm.mp hFin.ne).of_norm,?_⟩
  let Δ := (packet7C3Parameters D).sqrtDisc
  have hΔ : Δ ≤ 2*(1+b*s.val) := packet7C3SelectedChart_sqrtDisc_le P i
  have hΔ₀ : 0 ≤ Δ := (packet7C3Parameters D).sqrtDisc_pos.le
  have hFactor : ‖(Δ : ℂ)^2‖ₑ ≤ ENNReal.ofReal ((2*(1+b*s.val))^2) := by
    rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hΔ₀]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hΔ₀ hΔ 2)
  rw [enorm_mul, mul_assoc]
  exact mul_le_mul' hFactor (enorm_tsum_le_tsum_enorm.trans hSum)

/-- The initial pure grouped table inserts precisely the prescribed local
quartic and keeps the derivative labels of its four legs at zero. -/
@[expose] noncomputable def stagedOrdinaryPrescribedSeed
    (D : AdaptedInfraredCutoffData) (q : ℂ) (p : SectorWord 0) : VM p.1 0 := by
  classical
  exact if h : p.1 = 4 then
    if (Prod.fst ∘ p.2.1 ∘ Fin.cast h.symm = nativePositionLocalQuarticColors) ∧
        (∀ k, selectedPlaneDirections (p.2.1 k) = []) then
      VectorMeasure.dirac 0 (q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2)
    else 0
  else 0

private theorem selectedPlaneDirections_eq_nil_jet_zero (a : SelectedPlaneLeg)
    (h : selectedPlaneDirections a = []) : a.2 = JetMultiIndex.zero := by
  apply Subtype.ext
  have hLength := congrArg List.length h
  simp only [selectedPlaneDirections, List.length_append, List.length_replicate, List.length_nil] at hLength
  have h₀ : a.2.val 0 = 0 := by omega
  have h₁ : a.2.val 1 = 0 := by omega
  funext k
  fin_cases k <;> assumption

/-- The pure seed has exactly one weighted quartic atom. -/
theorem stagedOrdinaryPrescribedSeed_planeMass_eq
    (D : AdaptedInfraredCutoffData) (q : ℂ) (κ ρ : ℝ) :
    nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) (stagedOrdinaryPrescribedSeed D q) =
      ENNReal.ofReal (ρ^4) * ‖q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ₑ := by
  classical
  let p₀ : SectorWord 0 := ⟨4, (fun k => (nativePositionLocalQuarticColors k, JetMultiIndex.zero)),
    Fin.elim0⟩
  let c := q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2
  have hSupport (p : SectorWord 0) (hp : p ≠ p₀) : stagedOrdinaryPrescribedSeed D q p = 0 := by
    unfold stagedOrdinaryPrescribedSeed
    split_ifs with h hLocal
    · exfalso
      apply hp
      obtain ⟨n, a, b⟩ := p
      dsimp only at h
      subst n
      have ha : a = fun k => (nativePositionLocalQuarticColors k, JetMultiIndex.zero) := by
        funext k
        apply Prod.ext
        · exact congrFun hLocal.1 k
        · exact selectedPlaneDirections_eq_nil_jet_zero _ (hLocal.2 k)
      subst a
      rw [Subsingleton.elim b Fin.elim0]
    all_goals rfl
  have hAtom : stagedOrdinaryPrescribedSeed D q p₀ = VectorMeasure.dirac 0 c := by
    simp [stagedOrdinaryPrescribedSeed, p₀, c, selectedPlaneDirections, JetMultiIndex.zero,
      Function.comp_def]
  have hDirs : ordinaryJetOrder (selectedPlaneDirections ∘ p₀.2.1) = 0 := by
    simp [ordinaryJetOrder, p₀, selectedPlaneDirections, JetMultiIndex.zero, Function.comp_def]
  rw [nativeJetPlaneFamilyMass, tsum_eq_single p₀ (fun p hp => by simp [hSupport p hp])]
  simp only [hAtom, hDirs, Real.sqrt_one, one_pow, mul_one, div_one]
  let X := Pos 4 0
  let : Nonempty (Slots 4 0) := ⟨.inl 0⟩
  let F (x : X) := referencePlanar_steinerWeight κ x
  have hF : Measurable F := referencePlanar_steinerWeight_measurable κ
  have hOrigin : F 0 = 1 := by
    change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
      (fun _ : Slots 4 0 => (0 : ℝ × ℝ)))) = 1
    simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton, Finset.image_const]
  change ENNReal.ofReal (ρ^4) *
    (∫⁻ x : X, referencePlanar_steinerWeight κ ((1 : ℝ) • x) ∂(VectorMeasure.dirac 0 c).variation) = _
  simp only [one_smul]
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hF, hOrigin]
  simp [c, enorm_eq_nnnorm]

/-- The pure seed formed with the actual signed quartic read has a
linear mass budget in the same weight as the compensated seed. The
two discriminant factors cancel in the atom. -/
theorem stagedOrdinaryPrescribedSeed_planeMass_le_of_seedRead
    (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (v : ∀ p : SectorWord 0, VM p.1 0) (x : ℝ≥0∞) (hx : x < ⊤)
    (hMass : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ x) :
    let read (p : SelectedScalarInputWord) :=
      nativePositionContactAmplitude
        (nativePositionTrimOfPositive (selectedPlaneDirections ∘ p.2) p.1.property.1 p.1.property.2
          (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP (Prod.fst ∘ p.2) 1 (v ⟨p.1.val,p.2,Fin.elim0⟩)
        (.inr nativePositionLocalQuarticColors)
    let q := ((packet7C3Parameters D).sqrtDisc : ℂ)^2 * ∑' p, read p
    nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) (stagedOrdinaryPrescribedSeed D q) ≤ 24*x := by
  intro read q
  let Δ : ℂ := (packet7C3Parameters D).sqrtDisc
  have hΔ : Δ^2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (packet7C3Parameters D).sqrtDisc_pos.ne')
  have hq : q / Δ^2 = ∑' p, read p := by
    dsimp only [q, Δ]
    exact mul_div_cancel_left₀ _ hΔ
  rw [stagedOrdinaryPrescribedSeed_planeMass_eq D q κ ρ, show
    (((packet7C3Parameters D).sqrtDisc : ℂ)^2) = Δ^2 from rfl, hq]
  have hS : (∑' p, ‖read p‖ₑ) ≤ (24 * ENNReal.ofReal ((ρ^4)⁻¹)) * x :=
    stagedSeedQuarticRawMass_le κ ρ hκ hρ v x hx hMass
  have hCancel : ENNReal.ofReal (ρ^4) * ENNReal.ofReal ((ρ^4)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_ne_zero 4 hρ.ne'),
      ENNReal.ofReal_one]
  calc
    _ ≤ ENNReal.ofReal (ρ^4) * ((24 * ENNReal.ofReal ((ρ^4)⁻¹)) * x) :=
      mul_le_mul' le_rfl (enorm_tsum_le_tsum_enorm.trans hS)
    _ = 24 * (ENNReal.ofReal (ρ^4) * ENNReal.ofReal ((ρ^4)⁻¹)) * x := by ac_rfl
    _ = 24*x := by rw [hCancel, mul_one]

/-- The prescribed grouped seed has the required conserving symbol at
depth zero. Its size data use the ordinary weighted mass of this atom. -/
theorem stagedOrdinaryPrescribedSeed_pureData
    (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hρc : (max 1 (planeSlotConst D * (2 * D.shell.dStar.val)))^2 ≤ ρ) :
    let v := stagedOrdinaryPrescribedSeed D (q 0)
    (nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) v < ⊤) →
    StagedOrdinaryPurePlaneData D q z 0 v := by
  classical
  intro v hMass
  let f (p : SelectedScalarInputWord) := p.1.val
  let col (p : SelectedScalarInputWord) := Prod.fst ∘ p.2
  let dirs (p : SelectedScalarInputWord) := selectedPlaneDirections ∘ p.2
  let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  let U (p : SelectedScalarInputWord) := v (e p)
  let p₀ : SelectedScalarInputWord := ⟨⟨4,by decide,by decide⟩,
    fun k => (nativePositionLocalQuarticColors k, JetMultiIndex.zero)⟩
  have hTag (p : SelectedScalarInputWord) (hf : f p = 4)
      (hc : Prod.fst ∘ p.2 ∘ Fin.cast hf.symm = nativePositionLocalQuarticColors)
      (hd : ∀ k, dirs p k = []) : p = p₀ := by
    obtain ⟨⟨n,hn⟩,p⟩ := p
    change n = 4 at hf
    subst n
    congr 1
    funext k
    apply Prod.ext
    · exact congrFun hc k
    · exact selectedPlaneDirections_eq_nil_jet_zero _ (hd k)
  have hU₀ : U p₀ = VectorMeasure.dirac 0 (q 0 / ((packet7C3Parameters D).sqrtDisc : ℂ)^2) := by
    simp [U, e, v, p₀, stagedOrdinaryPrescribedSeed, selectedPlaneDirections, JetMultiIndex.zero, Function.comp_def]
  have hZero (p : SelectedScalarInputWord) (hp : p ≠ p₀) : U p = 0 := by
    change stagedOrdinaryPrescribedSeed D (q 0) (e p) = 0
    unfold stagedOrdinaryPrescribedSeed
    split_ifs with hf h
    · exact (hp (hTag p hf h.1 h.2)).elim
    all_goals rfl
  let G := sourceRGIntegration D (criticalComplexShells D z true)
  let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0,0,q k⟩, fun k => 1+z (k+1)⟩
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hz : (JetKernel.zero D.shell.p).IsIrrelevant := by
    simp [JetKernel.IsIrrelevant, JetKernel.IsReduced, JetKernel.zero]
  have hK : G.flowInput D.shell H (JetKernel.zero D.shell.p) 0 =
      jetLocalQuartic D.shell.p (q 0) := by
    rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, hz.trim_eq]
    apply JetKernel.ext_value
    funext n a x
    simp [H, JetKernel.localize, JetKernel.finSum, JetKernel.add, JetKernel.zero,
      jetLocalQuadratic, JetKernel.onsite]
  refine ⟨?_, ?_, ?_⟩
  · change PlaneLeafSymbolInv D f col dirs U 0 (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
      (G.flowInput D.shell H (JetKernel.zero D.shell.p) 0)
    rw [hK]
    intro n β p _ _
    let F (l : SelectedScalarInputWord) := (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
      planeLabelTerm D f col dirs U (n+2) l β p
    change HasSum F ((jetLocalQuartic D.shell.p (q 0)).symbol (n+1) β p)
    have hF : F p₀ = (jetLocalQuartic D.shell.p (q 0)).symbol (n+1) β p := by
      by_cases hn : n = 2
      · subst n
        unfold F planeLabelTerm
        simp only [dite_eq_left (show f p₀ = 4 from rfl), hU₀]
        exact planeLocalQuarticAtom_weighted_symbol D (q 0) β p
      · have hd : f p₀ ≠ n+2 := by change 4 ≠ n+2; omega
        have h' : (jetLocalQuartic D.shell.p (q 0)).symbol (n+1) β p = 0 := by
          apply JetKernel.onsite_symbol_of_degree_ne
          omega
        simp [F, planeLabelTerm, hd, h']
    rw [← hF]
    exact hasSum_single p₀ fun l hl => by
      unfold F
      exact (congrArg (_ * ·) (planeLabelTerm_of_zero D f col dirs U (n+2) l (hZero l hl) β p)).trans
        (mul_zero _)
  · refine planeLabelSizeData_of_inputMass D f dirs U 0 hκ hρ (fun p => p.1.property.2)
      (fun p k => selectedPlaneDirections_length_le_two (p.2 k)) ?_ hρc
    have he : Function.Injective e := by
      rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
      have : n = m := congrArg Sigma.fst h
      subst m
      have : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
      subst q
      rfl
    have hh := ((ENNReal.tsum_comp_le_tsum_of_injective he (fun p =>
      nativePositionPlaneLabelMass κ ρ 1 (selectedPlaneDirections ∘ p.2.1) (v p))).trans_lt hMass).ne
    simpa only [pow_zero, inv_one, nativeJetPlaneFamilyMass, nativePositionPlaneLabelMass,
      e, f, dirs, U] using hh
  · intro p
    by_cases hp : p = p₀
    · subst p
      exact Or.inl (planeFlavourNeutral_localQuarticColors D)
    · exact Or.inr (hZero p hp)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
