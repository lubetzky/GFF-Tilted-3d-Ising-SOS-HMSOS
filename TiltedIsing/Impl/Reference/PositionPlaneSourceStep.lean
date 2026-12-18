-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import Mathlib.Tactic

/-! # One plane shell step on the one-source remainder

In the one-source sector the incoming field conversion is the inverse
divisor `d = (nativeDivisor j)⁻¹`, applied to the incoming row. The
proper unary and connected bounds are therefore taken at the effective
incoming weight `A = 24/25·ρ`, which absorbs `‖d‖ ≤ 17/16` through the
degree reserve. The carry contracts the irrelevant remainder by `3/5`;
when every relevant incoming label is a contact atom (which holds after
the first shell), the relevant labels cost nothing in the carry. The
marked contact has plane mass `ρ²·‖amplitude‖` at every radius. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The degree-weighted label mass of a field-converted row at the
weight `A` is at most the label mass at `ρ` when `A·√‖d‖ ≤ ρ`. -/
theorem nativePositionPlane_smul_labelMass_le {Y : Type*} [MeasurableSpace Y]
    {f : ℕ} (hf : Even f) (k : ℕ) (A ρ R : ℝ) (hA : 0 ≤ A) (hR : 0 < R) (d : ℂ)
    (hAd : A * Real.sqrt ‖d‖ ≤ ρ) (F : Y → ℝ≥0∞) (U : VectorMeasure Y ℂ) :
    ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^k / R^2) *
        ∫⁻ y, F y ∂((d^(f/2)) • U).variation ≤
      ENNReal.ofReal (ρ^f * (Real.sqrt R)^f * R^k / R^2) * ∫⁻ y, F y ∂U.variation := by
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have hc : ((‖d^(f/2)‖₊ : NNReal) : ℝ≥0∞) = ENNReal.ofReal ‖d^(f/2)‖ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
  rw [hc, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨n, rfl⟩ := hf
  have hn : (n + n) / 2 = n := by omega
  rw [hn, norm_pow]
  have hP : 0 ≤ (Real.sqrt R)^(n+n) * R^k / R^2 := by positivity
  have hpow : A^(n+n) * ‖d‖^n ≤ ρ^(n+n) := by
    have hs : (Real.sqrt ‖d‖)^2 = ‖d‖ := Real.sq_sqrt (norm_nonneg _)
    have hAd' : A^2 * ‖d‖ ≤ ρ^2 := by
      rw [← hs, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hAd 2
    calc A^(n+n) * ‖d‖^n = (A^2 * ‖d‖)^n := by rw [mul_pow, ← pow_mul, two_mul]
      _ ≤ (ρ^2)^n := pow_le_pow_left₀ (by positivity) hAd' n
      _ = ρ^(n+n) := by rw [← pow_mul, two_mul]
  calc A ^ (n + n) * Real.sqrt R ^ (n + n) * R ^ k / R ^ 2 * ‖d‖ ^ n
      = (A^(n+n) * ‖d‖^n) * ((Real.sqrt R)^(n+n) * R^k / R^2) := by ring
    _ ≤ ρ^(n+n) * ((Real.sqrt R)^(n+n) * R^k / R^2) := mul_le_mul_of_nonneg_right hpow hP
    _ = _ := by ring

/-- Summed form of `nativePositionPlane_smul_labelMass_le` over a sector. -/
theorem nativePositionPlane_smul_familyMass_le {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (m : Fin 2) (κ A ρ R : ℝ) (hA : 0 ≤ A) (hR : 0 < R)
    (d : ℂ) (hAd : A * Real.sqrt ‖d‖ ≤ ρ) (U : NativePositionWords labels) :
    (∑' l, ENNReal.ofReal (A^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
        R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂((d ^ (labels.degree m l/2)) • U m l).variation) ≤
      nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (U m) :=
  ENNReal.tsum_le_tsum fun l =>
    nativePositionPlane_smul_labelMass_le (labels.even m l) _ A ρ R hA hR d hAd _ _

/-- The prescribed marked contact amplitude at a depth. -/
@[expose] noncomputable def nativePositionMarkedContactAmplitude
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) : ℂ :=
  nativeDivisor D g j * packet7C3ComplexOutgoingDensity D g j w /
    (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)

/-- The prescribed marked contact block has plane mass `ρ²·‖amplitude‖`
at every receiving radius. -/
theorem nativePositionPrescribedMarkedContacts_planeMass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (κ ρ R : ℝ) (hR : 0 < R) :
    let labels := nativePositionLocalWordLabels
    nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1)
      (nativePositionContactAtoms labels (nativePositionPrescribedContacts D g w j) 1) =
      ENNReal.ofReal (ρ^2) * ‖nativePositionMarkedContactAmplitude D g w j‖ₑ := by
  classical
  intro labels
  let l₀ : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
  let c := nativePositionMarkedContactAmplitude D g w j
  have hContact (l : NativePositionLocalLabel 1) :
      nativePositionPrescribedContacts D g w j 1 l = if l = l₀ then c else 0 := by
    change nativePositionPrescribedMarkedContacts D g w j l = _
    unfold nativePositionPrescribedMarkedContacts
    rfl
  unfold nativeJetPlaneFamilyMass
  rw [tsum_eq_single l₀]
  · rw [nativePositionContactAtoms, hContact, ite_eq_left rfl]
    have hMeas : Measurable (fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
        referencePlanar_steinerWeight κ (R • x)) :=
      (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
    change ENNReal.ofReal (ρ^2 * (Real.sqrt R)^2 * R^(ordinaryJetOrder
      (fun _ : Fin 2 => []) + 1) / R^2) *
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) c).variation) = _
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hMeas, smul_eq_mul]
    have hWeight : referencePlanar_steinerWeight κ (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) = 1 := by
      unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
        (fun _ : Fin 2 ⊕ Fin 1 => (0 : ℝ × ℝ)))) = 1
      rw [Finset.image_const Finset.univ_nonempty]
      simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
    rw [smul_zero, hWeight, mul_one]
    congr 1
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, zero_add, pow_one]
    rw [Real.sq_sqrt hR.le]
    congr 1
    field_simp
  · intro l hl
    simp [nativePositionContactAtoms, hContact, hl]

/-- The proper unary plane rows of a sector at an effective incoming
weight `A`, which absorbs the incoming field conversion. -/
theorem nativePositionShellRowsP_unary_mass_le_at
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (m : Fin 2)
        (U : NativePositionWords labels) (a : ∀ n, C n → ℂ) (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ)
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ l k, (labels.directions m l k).length ≤ 2) →
      (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
      let new := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsP labels contacts D g j U a
      let mass (l : NativePositionShellLabel labels (C := C) m) :=
        nativePositionPlaneLabelMass κ ρ (R/2) (new.directions m l) (rows m l)
      (∑' p : NativePositionShellTuple I m 0,
        ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)) ≤
        ENNReal.ofReal (512*Γ/A^2 * nativePositionPlaneTrimConstant κ) *
          ∑' l, ENNReal.ofReal (A^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
            R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
            ∂((d^(labels.degree m l/2)) • U m l).variation := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hUnary⟩ :=
    selectedPositionPlaneProperUnary_trimmedMass_at_degreeReserve_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I C labels contacts m U a ρ A hρ hA d ζ hReserve hGram hDirs hU
    new rows mass
  let rooted := nativePositionRootedTupleEquiv (I := I) m 0
  rw [← rooted.tsum_eq
    (fun p => ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)),
    ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let tail : Fin 0 → I 0 := Fin.elim0
  rw [tsum_eq_single tail (fun q hq => (hq (funext fun k => k.elim0)).elim)]
  let p : NativePositionShellTuple I m 0 := rooted (l, tail)
  have hSlot (k : Fin 1) : k = 0 := Subsingleton.elim _ _
  have hRow := hUnary i g j hz κ hκ hcap (labels.even m l) (labels.positive m l)
    (nativePositionSourceDegree_le m) (labels.colors m l) (labels.directions m l)
    (hDirs l) (U m l) d ζ ρ A hρ hA hReserve hGram (hU l)
  let Input := Σ f : ℕ, Σ src : ℕ,
    (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
  let packed (k : Fin 1) : Input :=
    let n := nativePositionTupleSector m k
    ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k),
      U n (p k), if n = 0 then 1 else (nativeDivisor D g j)⁻¹⟩
  let single : Input :=
    ⟨labels.degree m l, m.val, labels.colors m l, labels.directions m l, U m l, d⟩
  have hPacked : packed = fun _ => single := by
    funext k
    rw [hSlot k]
    rfl
  let geom := nativePositionShellGeometryP D g j
  let trimGeom := nativePositionTrimGeometryP
  let priced (w : Fin 1 → Input) : ℝ≥0∞ :=
    let f k := (w k).1
    let src k := (w k).2.1
    let β k := (w k).2.2.1
    let dirs k := (w k).2.2.2.1
    let X k := (w k).2.2.2.2.1
    let scale k := (w k).2.2.2.2.2
    if h : src 0 ≤ 1 then
      let keep (k : Fin (src 0)) : Σ i, Fin (src i) := ⟨0,k⟩
      let trim (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) := K.val.trim dirs h
      nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (fun l => l.1.val.trimmedCoefficient geom trimGeom 0 dirs keep h X scale 1 ζ l.2)
    else 0
  have hOne : priced (fun _ => single) ≤
      ENNReal.ofReal (512*Γ/A^2 * nativePositionPlaneTrimConstant κ) *
        (ENNReal.ofReal (A^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
          R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(labels.degree m l/2)) • U m l).variation) := by
    simpa only [priced, single, dite_eq_left (nativePositionSourceDegree_le m),
      nativePositionPlaneTrimConstant] using hRow
  have hUntrimmed : priced packed = ∑' k : NativePositionWickBranch labels m p,
      mass (.wick 0 p k.1.val k.1.property k.2) := by
    have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
    have hRoot : (nativePositionTupleSector (r := 0) m 0).val ≤ 1 :=
      nativePositionSourceDegree_le m
    simp only [priced, packed, dite_eq_left hRoot, nativeJetPlaneFamilyMass,
      mass, new, rows, nativePositionPlaneLabelMass, nativePositionShellRowsP,
      nativePositionShellCoefficients, nativePositionShellWordLabels, hFactor]
    rfl
  exact hUntrimmed.symm.le.trans ((congrArg priced hPacked).le.trans hOne)

/-- **One plane shell step on the one-source remainder.** At the
effective incoming weight `A = 24/25·ρ`, with `ρ ≥ 16√Γ` and the inverse
divisor at most `17/16`, the outgoing irrelevant source mass is at most
`3/5·X + 32C·Y + u·(X+Y) + 64Cθ·(X+Y)·E`, where `X`, `Y` are the incoming
irrelevant and relevant source masses, `E` the incoming ordinary mass and
`u = 512Γ/A²·C` the unary factor. If every relevant incoming source label
is a contact atom, the term `32C·Y` is absent. The outgoing relevant source
mass is the prescribed marked contact mass. -/
theorem selectedPositionPlaneShell_sourceRemainder_step
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
        (a : ∀ n, NativePositionLocalLabel n → ℂ),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U n l).variation) < ⊤) →
      let X := nativePositionPlaneIrrelevantMass labels κ ρ R 1 U
      let Y := nativePositionPlaneRelevantMass labels κ ρ R 1 U
      let E := nativePositionPlaneIrrelevantMass labels κ ρ R 0 U +
        nativePositionPlaneRelevantMass labels κ ρ R 0 U
      ENNReal.ofReal θ * E ≤ 1/2 →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U a
      let Cr := nativePositionPlaneTrimConstant κ
      let u := ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * Cr)
      (nativePositionPlaneIrrelevantMass new κ ρ (R/2) 1 rows ≤
          (3/5 : ℝ≥0∞) * X + 32 * ENNReal.ofReal Cr * Y + u * (X + Y) +
            64 * ENNReal.ofReal Cr * ENNReal.ofReal θ * (X + Y) * E) ∧
      ((∀ l, ¬ NativePositionIrrelevantLabel labels 1 l → ∃ c, U 1 l = VectorMeasure.dirac 0 c) →
        nativePositionPlaneIrrelevantMass new κ ρ (R/2) 1 rows ≤
          (3/5 : ℝ≥0∞) * X + u * (X + Y) +
            64 * ENNReal.ofReal Cr * ENNReal.ofReal θ * (X + Y) * E) ∧
      nativePositionPlaneRelevantMass new κ ρ (R/2) 1 rows ≤
        nativeJetPlaneFamilyMass (nativePositionLocalWordLabels.degree 1) κ ρ (R/2) (R/2)
          (nativePositionLocalWordLabels.directions 1)
          (nativePositionContactAtoms nativePositionLocalWordLabels a 1) := by
  obtain ⟨Γu, κu, hΓu, hκu, hUn⟩ := nativePositionShellRowsP_unary_mass_le_at P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hCon⟩ := selectedPositionPlaneConnectedSeries_mass_of_activity P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓu.trans (le_max_left _ _), lt_min hκu hκc, ?_⟩
  intro i g j D R hz hd κ hκ hcap ρ hρ hρΓ I labels U a hDirs hWin X Y E hSmall new rows Cr u
  have hR : 0 < R := by positivity
  set A := 24/25 * ρ with hA_def
  have hA : 0 < A := by positivity
  have hAρ : A ≤ ρ := by linarith
  have hsqΓu : Real.sqrt Γu ≤ ρ/16 := by
    have := Real.sqrt_le_sqrt (le_max_left Γu Γc); linarith
  have hsqΓc : Real.sqrt Γc ≤ ρ/16 := by
    have := Real.sqrt_le_sqrt (le_max_right Γu Γc); linarith
  have hHalf : Real.sqrt (‖((1 : ℂ))⁻¹‖/2) ≤ 17/24 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 17/24)]
    norm_num
  have hdA : A * Real.sqrt ‖(nativeDivisor D g j)⁻¹‖ ≤ ρ := by
    have h1 : Real.sqrt ‖(nativeDivisor D g j)⁻¹‖ ≤ 25/24 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 25/24)]
      nlinarith
    calc A * Real.sqrt ‖(nativeDivisor D g j)⁻¹‖ ≤ A * (25/24) :=
          mul_le_mul_of_nonneg_left h1 hA.le
      _ = ρ := by rw [hA_def]; ring
  have hFin (l : I 1) : IsFiniteMeasure (U 1 l).variation := by
    have : Nonempty (Fin (labels.degree 1 l) ⊕ Fin (1 : Fin 2).val) :=
      ⟨.inl ⟨0, labels.positive 1 l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le _).trans_lt
      (hWin 1 l)
  have hDiv : ‖(if (1 : Fin 2) = 0 then (packet7C3NativeOrdinaryHistory D g).normalization j
      else (1 : ℂ))⁻¹ * (if (1 : Fin 2) = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹)‖ ≤ 17/16 := by
    simpa using hd
  -- unary rows
  have hReserveU : ρ * Real.sqrt (‖(if (1 : Fin 2) = 0 then
      (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ))⁻¹‖/2) + A/4 ≤ A := by
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    nlinarith
  have hGramU : Γu ≤ (A/4)^2 := by
    have h1 : Real.sqrt Γu ^ 2 = Γu := Real.sq_sqrt (zero_le_one.trans hΓu)
    have h2 : 0 ≤ Real.sqrt Γu := Real.sqrt_nonneg _
    nlinarith
  have hUnary := hUn i g j hz κ hκ (hcap.trans (min_le_left _ _)) labels nativePositionLocalWordLabels
    1 U a ρ A hρ.le hA hReserveU hGramU (hDirs 1) (hWin 1)
  have hM1 := nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant labels κ ρ R 1 U
  have hM0 := nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant labels κ ρ R 0 U
  have hS1 := nativePositionPlane_smul_familyMass_le labels 1 κ A ρ R hA.le hR
    (if (1 : Fin 2) = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) (by simpa using hdA) U
  have hS0 := nativePositionPlane_smul_familyMass_le labels 0 κ A ρ R hA.le hR
    (if (0 : Fin 2) = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) (by simpa using hAρ) U
  have hFactor : ENNReal.ofReal (512*Γu/A^2 * nativePositionPlaneTrimConstant κ) ≤ u := by
    apply ENNReal.ofReal_le_ofReal
    have := nativePositionPlaneTrimConstant_nonneg κ
    gcongr
    exact le_max_left _ _
  have hUnary' := hUnary.trans (mul_le_mul' hFactor (hS1.trans_eq hM1))
  -- connected rows
  have hTree : ρ * Real.sqrt (‖(if (1 : Fin 2) = 0 then
      (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ))⁻¹‖/2) +
      4 * Real.sqrt Γc ≤ A := by
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    nlinarith
  have hSmall' := (mul_le_mul' le_rfl (hS0.trans_eq hM0)).trans hSmall
  have hSeries := hCon i g j hz κ hκ (hcap.trans (min_le_right _ _)) labels U hDirs 1 ρ A hρ.le
    hTree hWin hSmall'
  have hSeries' := hSeries.trans
    (mul_le_mul' (mul_le_mul' le_rfl (hS1.trans_eq hM1)) (hS0.trans_eq hM0))
  have hRows := nativePositionShellRowsP_connected_mass_le labels nativePositionLocalWordLabels
    D g j κ ρ U a 1
  have hIrr := nativePositionShellRowsP_irrelevantMass_le labels nativePositionLocalWordLabels
    nativePositionLocalWordLabels_not_irrelevant D g j κ ρ U a 1
  refine ⟨?_, ?_, nativePositionShellRowsP_relevantMass_le labels nativePositionLocalWordLabels
    D g j κ ρ U a 1⟩
  · have hCarry := nativePositionShellRowsP_carry_mass_le labels nativePositionLocalWordLabels
      D g j κ ρ hκ hρ.le U a 1 hDiv hFin
    exact hIrr.trans (add_le_add (add_le_add hCarry hUnary') (hRows.trans hSeries'))
  · intro hAtom
    have hCarry := nativePositionShellRowsP_carry_mass_le_of_atoms labels
      nativePositionLocalWordLabels D g j κ ρ hκ hρ.le U a 1 hAtom hDiv hFin
    exact hIrr.trans (add_le_add (add_le_add hCarry hUnary') (hRows.trans hSeries'))

end TiltedIsing.Impl.Reference.Packet7R1
