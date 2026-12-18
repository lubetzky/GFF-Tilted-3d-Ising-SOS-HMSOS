-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCarryBranchPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneTrim
import TiltedIsing.Impl.Reference.PositionPlaneCarryCoefficient
import TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import TiltedIsing.Impl.Reference.SmallDiscCarry

/-! # Uncontracted carry in the staged ordinary plane table -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 TiltedIsing.Impl.Grassmann

private theorem planeSingleton_coefficient_eq_native
    {f : Fin 1 → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (U : ∀ i, VM (f i) 0) :
    K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 dirs Fin.elim0 U
      (fun _ => 1) 1 =
    K.coefficient (nativePositionShellGeometryP D 0 j) 0 dirs Fin.elim0 U (fun _ => 1) 1 := by
  classical
  have heach {q t : ℕ} (hq : q = 0)
      (A : GaussianOccurrenceFamily (Fin 1) (q+q+t))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (χ ψ : Fin q → Bool) (pin : Slots t 0) (factor : ℂ) :
      nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z)
          A pick H 0 χ ψ dirs Fin.elim0 pin U factor =
        nativePositionPlacedHistoryRow (nativePositionShellGeometryP D 0 j)
          A pick H 0 χ ψ dirs Fin.elim0 pin U factor := by
    subst q
    have hDensity (C : Matrix (Fin 0) (Fin 0) ℂ) :=
      nativePositionOneVertex_emptyHistory_density A C H
    simp only [nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow,
      nativePositionShellGeometryPAtRatio, nativePositionShellGeometryP,
      hDensity]
  unfold NativePositionRetainedSubset.coefficient
  exact Finset.sum_congr rfl fun H _ => heach hK K.occurrences K.pick H _ _ _ _

/-- The uncontracted plane cut has the same degree and derivative order
as its input. Its signed reanchoring has at most the incoming Steiner
variation, and a contact input remains a contact. -/
theorem finiteWindowGroupedOrdinaryPlaneCarry_pretrim
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (κ R : ℝ) (hκ : 0 ≤ κ)
    (U : SelectedPlaneWords) (p : FiniteWindowGroupedCutIndex 0)
    (hK : (finiteWindowGroupedCut p.1 p.2).pairs = 0)
    (hFin : IsFiniteMeasure (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0).variation) :
    let K := finiteWindowGroupedCut p.1 p.2
    let dirs (i : Fin 1) := selectedPlaneDirections ∘ (p.1 i).2
    let μ := U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0
    let ν := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p
    K.degree = (p.1 0).1.val ∧ ordinaryJetOrder (K.directions dirs) = ordinaryJetOrder (dirs 0) ∧
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂ν.variation) ≤
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation) ∧
      IsFiniteMeasure ν.variation ∧
      (∀ a, μ = VectorMeasure.dirac 0 a → ν = VectorMeasure.dirac 0 (K.occurrences.wickSign * a)) := by
  classical
  intro K dirs μ ν
  let X (i : Fin 1) := U (p.1 i).1.val 0 (p.1 i).2 Fin.elim0
  let (i : Fin 1) : IsFiniteMeasure (X i).variation := by
    rw [Fin.eq_zero i]
    exact hFin
  have hd : K.degree = (p.1 0).1.val := by
    rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero hK 0]
    simp
  obtain ⟨π, hsign, hπ⟩ := K.wickSign_plane_oneVertex_of_pairs_eq_zero hK hd
  have hdirs : K.directions dirs = fun a => dirs 0 (Fin.cast hd (π a)) := by
    funext a
    rw [← hπ]
    unfold NativePositionRetainedSubset.directions
    generalize K.pick (.inr (.inr a)) = u
    obtain ⟨i,k⟩ := u
    obtain rfl := Fin.eq_zero i
    rfl
  have hOrder : ordinaryJetOrder (K.directions dirs) = ordinaryJetOrder (dirs 0) := by
    rw [hdirs]
    exact ((π.trans (finCongr hd)).sum_comp (fun k => (dirs 0 k).length))
  let out (x : Slots (p.1 0).1.val 0 → ℝ × ℝ) (k : Slots K.degree 0) :=
    k.elim (fun a => x (.inl (Fin.cast hd (π a)))) Fin.elim0
  let pin : Slots K.degree 0 := .inl ⟨0,K.degree_pos⟩
  let reindex := referenceUV_reanchor pin ∘ out
  have hν : ν = K.occurrences.wickSign • μ.map reindex := by
    unfold ν finiteWindowGroupedOrdinaryCutAt
    simp only [Nat.cast_zero, zero_add, inv_one]
    rw [planeSingleton_coefficient_eq_native K hK D z j dirs X]
    simpa only [hπ, reindex, pin, out] using
      K.coefficient_plane_oneVertex_of_pairs_eq_zero hK D 0 j dirs X
  let : Nonempty (Slots K.degree 0) := ⟨pin⟩
  let : Nonempty (Slots (p.1 0).1.val 0) := ⟨.inl ⟨0,(p.1 0).1.property.2⟩⟩
  have hout : Measurable out := by
    refine Measurable.of_eval fun k => ?_
    obtain k | k := k
    · exact measurable_pi_apply _
    · exact k.elim0
  have hMap : Measurable reindex := (referenceUV_reanchor_measurable pin).comp hout
  have hW (x : Slots (p.1 0).1.val 0 → ℝ × ℝ) :
      referencePlanar_steinerWeight κ (R • reindex x) ≤ referencePlanar_steinerWeight κ (R • x) := by
    have heq : R • reindex x = referenceUV_reanchor pin (R • out x) := by
      funext k
      exact smul_sub R (out x k) (out x pin)
    rw [heq]
    refine (nativePositionPlanarSteinerWeight_reanchor_le κ hκ pin _).trans ?_
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerTupleWeight
    apply referenceUV_steinerWeight_mono κ hκ (Finset.univ_nonempty.image (R • x))
    intro a ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    obtain k | k := k
    · exact Finset.mem_image.mpr ⟨.inl (Fin.cast hd (π k)),Finset.mem_univ _,rfl⟩
    · exact k.elim0
  refine ⟨hd,hOrder,?_,?_,?_⟩
  · have hNorm : ‖K.occurrences.wickSign‖ₑ = 1 := by
      rw [hsign, ← ofReal_norm]
      simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
    let W (x : Slots K.degree 0 → ℝ × ℝ) := referencePlanar_steinerWeight κ (R • x)
    have hWM : Measurable W :=
      (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
    change (∫⁻ x, W x ∂ν.variation) ≤ _
    rw [hν, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul, ← enorm_eq_nnnorm, hNorm, one_mul]
    exact (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans
      ((lintegral_map hWM hMap).le.trans (lintegral_mono hW))
  · rw [hν, VectorMeasure.variation_smul]
    let : IsFiniteMeasure μ.variation := hFin
    exact Measure.smul_finite _ ENNReal.coe_ne_top
  · intro a ha
    have hZero : reindex 0 = 0 := by
      funext k
      obtain k | k := k
      · simp [reindex, out, pin, referenceUV_reanchor]
      · exact k.elim0
    have hPush : (VectorMeasure.dirac 0 a).map reindex = VectorMeasure.dirac 0 a := by
      ext E hE
      rw [VectorMeasure.map_apply _ hMap hE]
      have hMembership : (0 : Slots (p.1 0).1.val 0 → ℝ × ℝ) ∈ reindex ⁻¹' E ↔
          (0 : Slots K.degree 0 → ℝ × ℝ) ∈ E := by
        change reindex 0 ∈ E ↔ _
        rw [hZero]
      by_cases h : (0 : Slots K.degree 0 → ℝ × ℝ) ∈ E
      · rw [VectorMeasure.dirac_apply_of_mem (hMap hE) (hMembership.mpr h),
          VectorMeasure.dirac_apply_of_mem hE h]
      · exact (VectorMeasure.dirac_apply_of_notMem (h ∘ hMembership.mp)).trans
          (VectorMeasure.dirac_apply_of_notMem h).symm
    rw [hν, ha, hPush, vectorMeasure_smul_dirac]

/-- After the first trim, relevant inputs are atoms. At each such receiving
depth the pairless cut therefore spends only the irrelevant carry price. -/
theorem finiteWindowGroupedOrdinaryPlaneCarry_branch_le_of_atomicContacts
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (κ ρ R : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (hζ : ‖ζ⁻¹‖ ≤ 201/200)
    (U : SelectedPlaneWords) (p : FiniteWindowGroupedCutIndex 0)
    (hK : (finiteWindowGroupedCut p.1 p.2).pairs = 0)
    (hFin : IsFiniteMeasure (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0).variation) :
    let K := finiteWindowGroupedCut p.1 p.2
    let dirs (i : Fin 1) := selectedPlaneDirections ∘ (p.1 i).2
    let μ := U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0
    let ν := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p
    let trim := K.trim dirs (nativePositionSourceDegree_le 0)
    (¬ 3 ≤ (p.1 0).1.val/2 + ordinaryJetOrder (dirs 0) →
      ∃ c, μ = VectorMeasure.dirac 0 c) →
    ∀ b : trim.Branch,
      nativePositionPlaneLabelMass κ ρ (R/2) (trim.directions b)
        (ζ⁻¹^(K.degree/2) • trim.measure nativePositionTrimGeometryP ν b) ≤
        finiteWindowCarryBranchPrice trim
          (nativePositionPlaneLabelMass κ ρ R (dirs 0) μ) b := by
  intro K dirs μ ν trim hAtom b
  obtain ⟨hd,hOrder,hPrice,_,hDirac⟩ :=
    finiteWindowGroupedOrdinaryPlaneCarry_pretrim D z j κ R hκ U p hK hFin
  change K.degree = (p.1 0).1.val at hd
  change ordinaryJetOrder (K.directions dirs) = ordinaryJetOrder (dirs 0) at hOrder
  have hMass : nativePositionPlaneLabelMass κ ρ R (K.directions dirs) ν ≤
      nativePositionPlaneLabelMass κ ρ R (dirs 0) μ := by
    have he : ρ^K.degree * (Real.sqrt R)^K.degree *
        R^(ordinaryJetOrder (K.directions dirs) + 0) / R^2 =
        ρ^(p.1 0).1.val * (Real.sqrt R)^(p.1 0).1.val *
        R^(ordinaryJetOrder (dirs 0) + 0) / R^2 := by
      rw [hOrder]
      exact congrArg (fun f : ℕ => ρ^f * (Real.sqrt R)^f *
        R^(ordinaryJetOrder (dirs 0) + 0) / R^2) hd
    exact mul_le_mul' (le_of_eq (congrArg ENNReal.ofReal he)) hPrice
  by_cases hirr : 3 ≤ K.degree/2 + (ordinaryJetOrder (K.directions dirs) + 0)
  · have ht : trim = .keep hirr := by
      generalize trim = τ
      cases τ <;> first | rfl | omega
    revert b
    rw [ht]
    intro b
    simp only [finiteWindowCarryBranchPrice, Fin.val_zero, ite_eq_left hirr]
    let keep (_ : Unit) : NativePositionTrim K.degree 0 (K.directions dirs) := .keep hirr
    have h := nativePositionPlaneIrrelevantCarry_mass_le_of_smallDisc (I := Unit)
      (fun _ => K.degree_pos) (fun _ => K.degree_even) (fun _ => hirr)
      κ ρ R hκ hρ hR 1 ζ (by simpa only [mul_one] using hζ) (fun _ => ν)
    change (∑' l : NativePositionTrimFamilyLabel keep, _) ≤ _ at h
    unfold nativeJetPlaneFamilyMass at h
    rw [ENNReal.tsum_sigma'] at h
    simp only [keep, NativePositionTrim.Branch, tsum_fintype, Fintype.sum_unique] at h
    have h' : nativePositionPlaneLabelMass κ ρ (R/2) (K.directions dirs)
        (ζ⁻¹^(K.degree/2) • ν) ≤
        (51/100 : ℝ≥0∞) * nativePositionPlaneLabelMass κ ρ R (K.directions dirs) ν := by
      simpa only [keep, nativePositionTrimFamily, nativePositionPlaneLabelMass,
        NativePositionTrim.measure, NativePositionTrim.directions, one_pow, one_smul] using h
    exact h'.trans (mul_le_mul' le_rfl hMass)
  · obtain ⟨c,hc⟩ := hAtom (by simpa only [hd,hOrder,add_zero] using hirr)
    have hν : ν = VectorMeasure.dirac 0 (K.occurrences.wickSign * c) := hDirac c hc
    simp only [finiteWindowCarryBranchPrice, Fin.val_zero, ite_eq_right hirr, hν,
      nativePositionTrim_measure_dirac_eq_zero trim hirr, smul_zero]
    simp [nativePositionPlaneLabelMass]

private theorem pairlessInput_injective :
    Function.Injective (fun p : {p : FiniteWindowGroupedCutIndex 0 //
      (finiteWindowGroupedCut p.1 p.2).pairs = 0} => p.val.1 0) := by
  rintro ⟨⟨p,S⟩,hp⟩ ⟨⟨q,Z⟩,hq⟩ he
  have h : p = q := funext fun i => by rw [Fin.eq_zero i]; exact he
  subst q
  have hSZ : S = Z := by
    apply Subtype.ext
    funext i
    exact ((finiteWindowGroupedCut p S).slots_eq_univ_of_pairs_eq_zero hp i).trans
      ((finiteWindowGroupedCut p Z).slots_eq_univ_of_pairs_eq_zero hq i).symm
  subst Z
  rfl

/-- The whole uncontracted part of the staged plane successor pays one carry
price per incoming word, since a pairless cut must retain every slot. -/
theorem finiteWindowGroupedOrdinaryPlaneCarry_mass_le_of_atomicContacts
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (κ ρ R : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (hζ : ‖ζ⁻¹‖ ≤ 201/200)
    (U : SelectedPlaneWords)
    (hFin : ∀ v : SelectedScalarInputWord,
      IsFiniteMeasure (U v.1.val 0 v.2 Fin.elim0).variation)
    (hAtom : ∀ v : SelectedScalarInputWord,
      ¬ 3 ≤ v.1.val/2 + ordinaryJetOrder (selectedPlaneDirections ∘ v.2) →
      ∃ c, U v.1.val 0 v.2 Fin.elim0 = VectorMeasure.dirac 0 c) :
    let C := {p : FiniteWindowGroupedCutIndex 0 // (finiteWindowGroupedCut p.1 p.2).pairs = 0}
    let K (p : C) := finiteWindowGroupedCut p.val.1 p.val.2
    let trim (p : C) := (K p).trim (fun i => selectedPlaneDirections ∘ (p.val.1 i).2)
      (nativePositionSourceDegree_le 0)
    let ν (p : C) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.val
    nativeJetPlaneFamilyMass (fun b : NativePositionTrimFamilyLabel trim => (K b.1).degree)
      κ ρ (R/2) (R/2) (fun b => (trim b.1).directions b.2)
      (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ ν) ≤
      (51/100 : ℝ≥0∞) * ∑' v : SelectedScalarInputWord,
        nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ v.2)
          (U v.1.val 0 v.2 Fin.elim0) := by
  classical
  intro C K trim ν
  let select (p : C) : SelectedScalarInputWord := p.val.1 0
  let e (v : SelectedScalarInputWord) : ℝ≥0∞ :=
    nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ v.2) (U v.1.val 0 v.2 Fin.elim0)
  let f (p : C) : ℕ := (K p).degree
  let dirs (p : C) : Fin (f p) → List (Fin 2) :=
    (K p).directions (fun i => selectedPlaneDirections ∘ (p.val.1 i).2)
  let τ : ∀ p : C, NativePositionTrim (f p) 0 (dirs p) := trim
  let B := NativePositionTrimFamilyLabel (f := f) (m := 0) τ
  let row (b : B) : ℝ≥0∞ := nativePositionPlaneLabelMass (m := 0) κ ρ (R/2)
    ((τ b.1).directions b.2) ((ζ⁻¹^(f b.1/2)) • (τ b.1).measure nativePositionTrimGeometryP (ν b.1) b.2)
  let price (b : B) : ℝ≥0∞ := finiteWindowCarryBranchPrice (τ b.1) (e (select b.1)) b.2
  change (∑' b : B, row b) ≤ (51/100 : ℝ≥0∞) * ∑' v, e v
  have hPoint (b : B) : row b ≤ price b :=
    finiteWindowGroupedOrdinaryPlaneCarry_branch_le_of_atomicContacts D z ζ j κ ρ R hκ hρ hR hζ U
      b.1.val b.1.property (hFin (select b.1)) (hAtom (select b.1)) b.2
  have hPrice := @finiteWindowCarryBranchPrice_tsum_le C f 0 dirs τ (fun p => e (select p))
  change (∑' b : B, price b) ≤ (51/100 : ℝ≥0∞) * ∑' p : C, e (select p) at hPrice
  have hSum : (∑' p : C, e (select p)) ≤ ∑' v, e v :=
    ENNReal.tsum_comp_le_tsum_of_injective pairlessInput_injective e
  exact ((ENNReal.tsum_le_tsum hPoint).trans hPrice).trans (mul_le_mul' le_rfl hSum)

/-- The first carry can contain nonlocal relevant words. Its Taylor
branches are charged by the compensated seed's full two-moment budget. -/
theorem finiteWindowGroupedOrdinaryPlaneSeedCarry_mass_le
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hζ : ‖ζ⁻¹‖ ≤ 201/200)
    (U : SelectedPlaneWords)
    (hFin : ∀ v : SelectedScalarInputWord,
      IsFiniteMeasure (U v.1.val 0 v.2 Fin.elim0).variation) :
    let C := {p : FiniteWindowGroupedCutIndex 0 // (finiteWindowGroupedCut p.1 p.2).pairs = 0}
    let K (p : C) := finiteWindowGroupedCut p.val.1 p.val.2
    let trim (p : C) := (K p).trim (fun i => selectedPlaneDirections ∘ (p.val.1 i).2)
      (nativePositionSourceDegree_le 0)
    let ν (p : C) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D 0 z) U p.val
    nativeJetPlaneFamilyMass (fun b : NativePositionTrimFamilyLabel trim => (K b.1).degree)
      κ ρ (1/2) (1/2) (fun b => (trim b.1).directions b.2)
      (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ ν) ≤
      (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
        ∑' v : SelectedScalarInputWord, nativePositionPlaneLabelMass κ ρ 1
          (selectedPlaneDirections ∘ v.2) (U v.1.val 0 v.2 Fin.elim0) := by
  classical
  intro C K trim ν
  let dirs (p : C) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.val.1 i).2)
  let select (p : C) : SelectedScalarInputWord := p.val.1 0
  let e (v : SelectedScalarInputWord) :=
    nativePositionPlaneLabelMass κ ρ 1 (selectedPlaneDirections ∘ v.2) (U v.1.val 0 v.2 Fin.elim0)
  let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  have ha : a ≤ ρ := by
    have hRoot : Real.sqrt (‖ζ⁻¹‖/2) ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hRoot hρ).trans_eq (mul_one _)
  have ha₀ : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  have hCut (p : C) := finiteWindowGroupedOrdinaryPlaneCarry_pretrim D z 0 κ 1 hκ.le
    U p.val p.property (hFin (select p))
  have hPoint (p : C) : nativePositionPlaneLabelMass κ a 1 (dirs p) (ν p) ≤ e (select p) := by
    obtain ⟨hDegree, _, hSpatial, _, _⟩ := hCut p
    have hDegree' : (K p).degree = (select p).1.val := hDegree
    have hPow : a^(K p).degree ≤ ρ^(select p).1.val :=
      (pow_le_pow_left₀ ha₀ ha _).trans_eq (congrArg (ρ ^ ·) hDegree')
    simpa only [nativePositionPlaneLabelMass, Real.sqrt_one, one_pow, mul_one, div_one,
      one_smul, e] using mul_le_mul' (ENNReal.ofReal_le_ofReal hPow) hSpatial
  refine (nativePositionTrimFamily_plane_mass_le_of_pretrimWeight trim
    (fun p => (K p).degree_pos) (fun p => (K p).degree_even) κ ρ 1 hκ hρ one_pos ζ ν
    (fun p => (hCut p).2.2.2.1)).trans ?_
  apply mul_le_mul' le_rfl
  exact (ENNReal.tsum_le_tsum hPoint).trans
    (ENNReal.tsum_comp_le_tsum_of_injective pairlessInput_injective e)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
