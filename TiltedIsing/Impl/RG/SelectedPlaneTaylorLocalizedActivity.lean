-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowActivityFibre
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import Mathlib.Tactic

/-! # Taylor-localized input activity for the selected plane -/

@[expose] public section

open Classical MeasureTheory Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
noncomputable section

abbrev SectorWord (m : ℕ) :=
  Σ f : ℕ, (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)

variable {f m : ℕ}

theorem inputActivity_eq_labelMass (κ a : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3)
    (he : Even f) (hp : 0 < f) (hm : m ≤ 2) :
    inputActivity κ a 1 j v ⟨f,m,β,c⟩ =
      ENNReal.ofReal ((m.factorial : ℝ)⁻¹) *
        nativePositionPlaneLabelMass κ a ((2:ℝ)^j)⁻¹
          (selectedPlaneDirections ∘ β) (v f m β c) := by
  simp only [inputActivity, ite_eq_left (And.intro he (And.intro hp hm)), one_pow, mul_one,
    nativePositionPlaneLabelMass, ordinaryJetOrder, Function.comp_apply, mul_pow]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv _ (m.factorial : ℝ),
    mul_comm _ ((m.factorial : ℝ)⁻¹)]

theorem inputActivity_trim_split (κ a : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (he : Even f) (hp : 0 < f) (hm : m ≤ 2) :
    let Z := (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)
    let e := fun z : Z => inputActivity κ a 1 j v ⟨f,m,z⟩
    let k := fun z : Z => ordinaryJetOrder (selectedPlaneDirections ∘ z.1)
    let T := fun z : Z =>
      let t := nativePositionTrimOfPositiveAtMostTwo (selectedPlaneDirections ∘ z.1) he hp hm
      ENNReal.ofReal ((m.factorial : ℝ)⁻¹) *
        ∑' b, nativePositionPlaneLabelMass κ a ((2:ℝ)^j)⁻¹ (t.directions b)
          (t.measure nativePositionTrimGeometryP (v f m z.1 z.2) b)
    (∑' z, e z) = (∑' z, if 3 ≤ f/2 + (k z + m) then T z else 0) +
      ∑' z, if 3 ≤ f/2 + (k z + m) then 0 else e z := by
  intro Z e k T
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro z
  split_ifs with hi
  · have hkeep (t : NativePositionTrim f m (selectedPlaneDirections ∘ z.1)) :
        e z = ENNReal.ofReal ((m.factorial : ℝ)⁻¹) *
          (∑' b, nativePositionPlaneLabelMass κ a ((2:ℝ)^j)⁻¹ (t.directions b)
            (t.measure nativePositionTrimGeometryP (v f m z.1 z.2) b)) + 0 := by
      unfold k at hi
      have ht : t = .keep hi := by cases t <;> first | rfl | omega
      subst t
      unfold e
      rw [inputActivity_eq_labelMass _ _ _ _ _ _ he hp hm, add_zero]
      simp [NativePositionTrim.Branch, NativePositionTrim.measure, NativePositionTrim.directions]
    exact hkeep (nativePositionTrimOfPositiveAtMostTwo (selectedPlaneDirections ∘ z.1) he hp hm)
  · exact (zero_add _).symm

theorem trimActivity_half_le (κ a : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3)
    (he : Even f) (hp : 0 < f) (hm : m ≤ 2)
    (t : NativePositionTrim f m (selectedPlaneDirections ∘ β))
    (hκ : 0 < κ) (ha : 0 ≤ a) (hv : IsFiniteMeasure (v f m β c).variation) :
    let R := ((2:ℝ)^j)⁻¹
    ENNReal.ofReal ((m.factorial : ℝ)⁻¹) *
      (∑' b, nativePositionPlaneLabelMass κ a (R/2) (t.directions b)
        (t.measure nativePositionTrimGeometryP (v f m β c) b)) ≤
      (if 3 ≤ f/2 + (ordinaryJetOrder (selectedPlaneDirections ∘ β) + m)
       then (3/5 : ℝ≥0∞) else 32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ)) *
        inputActivity κ a 1 j v ⟨f,m,β,c⟩ := by
  intro R
  have h := nativePositionPlaneTrim_mass_le t hp he κ a R hκ ha (by unfold R; positivity)
    1 1 (by norm_num) (v f m β c) hv
  simp only [inv_one, one_pow, one_smul] at h
  rw [inputActivity_eq_labelMass _ _ _ _ _ _ he hp hm, mul_left_comm _ (ENNReal.ofReal _)]
  exact mul_le_mul' le_rfl h

theorem prepared_quadratic_dirac (D : AdaptedInfraredCutoffData)
    (g κ A : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (β : Fin 2 → SelectedPlaneLeg) (c : Fin 0 → Fin 3)
    (hβ : ∀ k, selectedPlaneDirections (β k) = [])
    (z : ℂ) (hz : v 2 0 β c = VectorMeasure.dirac 0 z)
    (t : NativePositionTrim 2 0 (selectedPlaneDirections ∘ β)) :
    let u := prepared D g j v
    let R := ((2:ℝ)^j)⁻¹
    inputActivity κ (2*A) 1 j u ⟨2,0,β,c⟩ =
        ENNReal.ofReal (4*A^2/R) * ‖(1 + nativeStepRatio D g j)⁻¹ * z‖ₑ ∧
      ∀ b, t.measure nativePositionTrimGeometryP (u 2 0 β c) b = 0 := by
  intro u R
  have hu : u 2 0 β c = VectorMeasure.dirac 0 ((1 + nativeStepRatio D g j)⁻¹ * z) := by
    simp [u, prepared, hβ, hz, vectorMeasure_smul_dirac]
  have hk : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 := by
    simp [ordinaryJetOrder, hβ]
  constructor
  · have hR : 0 < R := by unfold R; positivity
    have hw : referencePlanar_steinerWeight κ (0 : Pos 2 0) = 1 := by
      unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
        (fun _ : Fin 2 ⊕ Fin 0 => (0 : ℝ × ℝ)))) = 1
      rw [Finset.image_const Finset.univ_nonempty]
      simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
    rw [inputActivity_eq_labelMass _ _ _ _ _ _ even_two (by decide) (by decide),
      hu, nativePositionPlaneLabelMass, hk, VectorMeasure.variation_dirac,
      lintegral_smul_measure, lintegral_dirac, smul_zero, hw, smul_eq_mul, mul_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, ENNReal.ofReal_one, one_mul,
      Nat.add_zero, pow_zero, mul_one]
    congr 2
    change (2*A)^2 * (Real.sqrt R)^2 / R^2 = _
    rw [Real.sq_sqrt hR.le]
    field_simp
    ring
  · rw [hu]
    exact nativePositionTrim_measure_dirac_eq_zero t (by omega) _

theorem quadratic_mass_lt_of_slice (κ A B U : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (hA : 0 < A) (hB : 0 < B) (hu : B * (2 * U) < 1)
    (hs : (∑' z : (Fin 2 → SelectedPlaneLeg) × (Fin 0 → Fin 3),
      inputActivity κ (2*A) 1 j v ⟨2,0,z⟩) ≤ ENNReal.ofReal U)
    (β : Fin 2 → SelectedPlaneLeg) (c : Fin 0 → Fin 3)
    (hβ : ∀ k, selectedPlaneDirections (β k) = []) :
    let R := ((2:ℝ)^j)⁻¹
    (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(v 2 0 β c).variation) <
      ENNReal.ofReal (R/(8*B*A^2)) := by
  intro R
  have hR : 0 < R := by unfold R; positivity
  have h : inputActivity κ (2*A) 1 j v ⟨2,0,β,c⟩ ≤ ENNReal.ofReal U :=
    (ENNReal.le_tsum (f := fun z : (Fin 2 → SelectedPlaneLeg) × (Fin 0 → Fin 3) =>
      inputActivity κ (2*A) 1 j v ⟨2,0,z⟩) (β,c)).trans hs
  have hk : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 := by
    simp [ordinaryJetOrder, hβ]
  rw [inputActivity_eq_labelMass _ _ _ _ _ _ even_two (by decide) (by decide),
    nativePositionPlaneLabelMass, hk] at h
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, ENNReal.ofReal_one, one_mul,
    Nat.add_zero, pow_zero, mul_one] at h
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (R/(4*A^2)))) h
  have hc : R/(4*A^2) * ((2*A)^2 * (Real.sqrt R)^2 / R^2) = 1 := by
    rw [Real.sq_sqrt hR.le]
    field_simp <;> ring
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show R/(4*A^2) *
    ((2*A)^2 * (Real.sqrt ((2:ℝ)^j)⁻¹)^2 / ((2:ℝ)^j)⁻¹^2) = 1 from hc, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (by positivity)] at hmul
  refine hmul.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
  calc
    _ = R/(8*B*A^2) * (B * (2 * U)) := by field_simp <;> ring
    _ < _ := mul_lt_of_lt_one_right (by positivity) hu

theorem inputActivity_slice_le_of_grouped {I : Type*} (κ a : ℝ) (j : ℕ)
    (v : SelectedPlaneWords) (p : I → SectorWord m) (U : ∀ i, VM (p i).1 m)
    (d : ∀ i, Fin (p i).1 → List (Fin 2))
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (he : Even f) (hp : 0 < f) (hm : m ≤ 2)
    (hs : ∀ z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), ∀ E, MeasurableSet E →
      HasSum (fun i : p ⁻¹' {(⟨f,z⟩ : SectorWord m)} =>
        (cast (congrArg (fun q : SectorWord m => VM q.1 m)
          (show p i.val = ⟨f,z⟩ from i.property)) (U i.val)) E) (v f m z.1 z.2 E)) :
    (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
      inputActivity κ a 1 j v ⟨f,m,z⟩) ≤
      ENNReal.ofReal ((m.factorial : ℝ)⁻¹) *
        nativeJetPlaneFamilyMass (fun i => (p i).1) κ a ((2:ℝ)^j)⁻¹ ((2:ℝ)^j)⁻¹ d U := by
  let R := ((2:ℝ)^j)⁻¹
  let M (i : I) := nativePositionPlaneLabelMass κ a R (d i) (U i)
  change _ ≤ _ * ∑' i, M i
  rw [← ENNReal.tsum_fiberwise M p, ENNReal.tsum_sigma']
  have hF := ENNReal.le_tsum (f := fun n : ℕ =>
    ∑' z : (Fin n → SelectedPlaneLeg) × (Fin m → Fin 3),
      ∑' i : p ⁻¹' {(⟨n,z⟩ : SectorWord m)}, M i.val) f
  refine le_trans ?_ (mul_le_mul' le_rfl hF)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  let w (i : p ⁻¹' {(⟨f,z⟩ : SectorWord m)}) : VM f m := cast (congrArg (fun q : SectorWord m => VM q.1 m)
    (show p i.val = ⟨f,z⟩ from i.property)) (U i.val)
  have hv : (v f m z.1 z.2).variation ≤ Measure.sum (fun i => (w i).variation) := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro E hE
    rw [Measure.sum_apply _ hE, ← (hs z E hE).tsum_eq]
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i =>
      VectorMeasure.enorm_measure_le_variation (w i) E)
  have hc (x y : SectorWord m) (e : x = y) (u : VM x.1 m) :
      nativePositionPlaneLabelMass κ a R (selectedPlaneDirections ∘ y.2.1)
        (cast (congrArg (fun q : SectorWord m => VM q.1 m) e) u) =
      nativePositionPlaneLabelMass κ a R (selectedPlaneDirections ∘ x.2.1) u := by
    subst y
    rfl
  rw [inputActivity_eq_labelMass _ _ _ _ _ _ he hp hm]
  refine mul_le_mul' le_rfl ?_
  unfold nativePositionPlaneLabelMass
  refine (mul_le_mul' le_rfl (lintegral_mono' hv le_rfl)).trans_eq ?_
  rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  have h := hc (p i.val) ⟨f,z⟩ i.property (U i.val)
  unfold nativePositionPlaneLabelMass at h
  rw [hd] at h
  exact h

/-- A grouped receiving family with bounded native plane mass bounds each fixed field-degree
activity slice. The grouped index can include Taylor branches and prescribed contacts. -/
theorem inputActivity_slice_le_of_groupedMass {I : Type*} (κ a Ubound : ℝ) (j : ℕ)
    (v : SelectedPlaneWords) (p : I → SectorWord m) (U : ∀ i, VM (p i).1 m)
    (d : ∀ i, Fin (p i).1 → List (Fin 2))
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (he : Even f) (hp : 0 < f) (hm : m ≤ 2)
    (hs : ∀ z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), ∀ E, MeasurableSet E →
      HasSum (fun i : p ⁻¹' {(⟨f,z⟩ : SectorWord m)} =>
        (cast (congrArg (fun q : SectorWord m => VM q.1 m)
          (show p i.val = ⟨f,z⟩ from i.property)) (U i.val)) E) (v f m z.1 z.2 E))
    (hMass : nativeJetPlaneFamilyMass (fun i => (p i).1) κ a ((2:ℝ)^j)⁻¹
      ((2:ℝ)^j)⁻¹ d U ≤ ENNReal.ofReal Ubound) :
    (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
      inputActivity κ a 1 j v ⟨f,m,z⟩) ≤ ENNReal.ofReal Ubound := by
  have h := inputActivity_slice_le_of_grouped κ a j v p U d hd he hp hm hs
  have hFactor : ENNReal.ofReal ((m.factorial : ℝ)⁻¹) ≤ 1 := by
    have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))
    exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hf)
  calc
    _ ≤ ENNReal.ofReal ((m.factorial : ℝ)⁻¹) *
        nativeJetPlaneFamilyMass (fun i => (p i).1) κ a ((2:ℝ)^j)⁻¹ ((2:ℝ)^j)⁻¹ d U := h
    _ ≤ 1 * nativeJetPlaneFamilyMass (fun i => (p i).1) κ a ((2:ℝ)^j)⁻¹
        ((2:ℝ)^j)⁻¹ d U := mul_le_mul' hFactor le_rfl
    _ = nativeJetPlaneFamilyMass (fun i => (p i).1) κ a ((2:ℝ)^j)⁻¹
        ((2:ℝ)^j)⁻¹ d U := one_mul _
    _ ≤ ENNReal.ofReal Ubound := hMass

/-- A uniform family of receiving words with summable fixed-degree activity has a small total
activity on a common source disc. This form is independent of how the receiving words were
constructed, so a Taylor-localized family can be supplied directly. -/
theorem activity_of_doubleRadius_from_slices
    (B κ A : ℝ) (j : ℕ) (v : SelectedPlaneWords) (hB : 0 ≤ B)
    (U : ℕ → ℝ) (hu : ∀ m, 0 ≤ U m) (hs : B * (2 * U 0) < 1)
    (h : ∀ f m : ℕ, m ≤ 2 →
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        inputActivity κ (2*A) 1 j v ⟨f,m,z⟩) ≤ ENNReal.ofReal (U m)) :
    ∃ δ : ℝ, 0 < δ ∧
      let E := ∑' p, inputActivity κ A δ j v p
      E < ⊤ ∧ ENNReal.ofReal B * E < 1 := by
  let L (x : ℝ) := ∑ m ∈ Finset.range 3, x^m * U m
  have hc : Continuous (fun x : ℝ => B * (2 * L x)) := by
    unfold L
    fun_prop
  have h0 : B * (2 * L 0) < 1 := by
    simpa [L, Finset.sum_range_succ] using hs
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have he' : ∀ᶠ x : ℝ in 𝓝[>] 0, B * (2 * L x) < 1 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0)
  obtain ⟨δ,hδ,hd⟩ := (he.and he').exists
  refine ⟨δ,hδ,?_⟩
  let e := inputActivity κ A δ j v
  let e' := inputActivity κ (2*A) 1 j v
  have sc (f m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :
      e ⟨f,m,z⟩ = (2⁻¹ : ℝ≥0∞)^f * ENNReal.ofReal (δ^m) * e' ⟨f,m,z⟩ := by
    unfold e e' inputActivity
    dsimp only
    split
    · have ht : (2⁻¹ : ℝ≥0∞)^f = ENNReal.ofReal ((2⁻¹ : ℝ)^f) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      rw [ht, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_assoc (2 : ℝ) A, mul_pow 2, one_pow, inv_pow]
      field_simp
      rw [mul_assoc _ ((1/2 : ℝ)^f) (2^f), ← mul_pow (1/2 : ℝ) 2 f,
        show (1/2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
    · simp
  have sl (f : ℕ) :
      (∑' m : ℕ, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), e ⟨f,m,z⟩)
        ≤ (2⁻¹ : ℝ≥0∞)^f * ENNReal.ofReal (L δ) := by
    rw [tsum_eq_sum (s := Finset.range 3) (fun m hm => by
      have hm' : ¬m ≤ 2 := by simp at hm; omega
      simp [e, inputActivity, hm'])]
    unfold L
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (pow_nonneg hδ.le _) (hu m)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    simp_rw [sc]
    rw [ENNReal.tsum_mul_left]
    rw [ENNReal.ofReal_mul (pow_nonneg hδ.le m), ← mul_assoc]
    exact mul_le_mul' le_rfl (h f m (by simp at hm; omega))
  have bound : (∑' p, e p) ≤ ENNReal.ofReal (2 * L δ) := by
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum sl).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨bound.trans_lt ENNReal.ofReal_lt_top, (mul_le_mul' le_rfl bound).trans_lt ?_⟩
  rw [← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_lt_one.mpr hd

/-- The all-order shape majorant reduction can consume any receiving-word family once its
fixed-degree activity bounds hold. In particular, the word family may be the Taylor-localized
receiving family with its prescribed contacts. -/
theorem geometric_of_sliceActivity
    (B κ A : ℝ) (j : ℕ) (v : SelectedPlaneWords) (hB : 0 ≤ B)
    (hA : 0 < A) (hA' : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (U : ℕ → ℝ) (hu : ∀ m, 0 ≤ U m) (hs : B * (2 * U 0) < 1)
    (h : ∀ f m : ℕ, m ≤ 2 →
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        inputActivity κ (2*A) 1 j v ⟨f,m,z⟩) ≤ ENNReal.ofReal (U m))
    {n m : ℕ} (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ 2) :
    ∃ M t : ℝ≥0∞, M < ⊤ ∧ t < 1 ∧ ∀ r : ℕ,
      (∑' d : {d : SelectedPlaneShape (m := m) out // d.r = r},
        shapeMajorant B κ j v col d.val) ≤ M * t^r := by
  obtain ⟨δ,hδ,he,ht⟩ := activity_of_doubleRadius_from_slices B κ A j v hB U hu hs h
  obtain ⟨C,hC,hf⟩ := inputTuple_fibre_le B κ A δ j v out col hm hB hA hδ hA'
  exact geometric_of_inputTuples B κ j v out col hA hδ hC he ht hf

/-- A receiving family presented as grouped Taylor rows and contact rows feeds the geometric
input-tuple reduction through its labelled plane mass. -/
theorem geometric_of_groupedReceiverMass
    (B κ A : ℝ) (j : ℕ) (v : SelectedPlaneWords) (hB : 0 ≤ B)
    (hA : 0 < A) (hA' : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (Mass : ℕ → ℝ) (hMassNonneg : ∀ m, 0 ≤ Mass m)
    (hs : B * (2 * Mass 0) < 1)
    (hGrouped : ∀ f m : ℕ, Even f → 0 < f → m ≤ 2 →
      ∃ (I : Type*) (p : I → SectorWord m) (words : ∀ i, VM (p i).1 m)
        (d : ∀ i, Fin (p i).1 → List (Fin 2)),
        (∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i)) ∧
        (∀ z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), ∀ E, MeasurableSet E →
          HasSum (fun i : p ⁻¹' {(⟨f,z⟩ : SectorWord m)} =>
            (cast (congrArg (fun q : SectorWord m => VM q.1 m)
              (show p i.val = ⟨f,z⟩ from i.property)) (words i.val)) E)
            (v f m z.1 z.2 E)) ∧
        nativeJetPlaneFamilyMass (fun i => (p i).1) κ (2*A) ((2:ℝ)^j)⁻¹
          ((2:ℝ)^j)⁻¹ d words ≤ ENNReal.ofReal (Mass m))
    {n m : ℕ} (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ 2) :
    ∃ M t : ℝ≥0∞, M < ⊤ ∧ t < 1 ∧ ∀ r : ℕ,
      (∑' d : {d : SelectedPlaneShape (m := m) out // d.r = r},
        shapeMajorant B κ j v col d.val) ≤ M * t^r := by
  have hSlices : ∀ f m : ℕ, m ≤ 2 →
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        inputActivity κ (2*A) 1 j v ⟨f,m,z⟩) ≤ ENNReal.ofReal (Mass m) := by
    intro f m hm
    by_cases he : Even f
    · by_cases hp : 0 < f
      · obtain ⟨I,p,words,d,hd,hsum,hM⟩ := hGrouped f m he hp hm
        exact inputActivity_slice_le_of_groupedMass κ (2*A) (Mass m) j v p words d hd
          he hp hm hsum hM
      · have hf : f = 0 := by omega
        subst f
        simp [inputActivity]
    · have hzero : ∀ z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
          inputActivity κ (2*A) 1 j v ⟨f,m,z⟩ = 0 := by
        intro z
        simp [inputActivity, he]
      simp_rw [hzero]
      simp
  exact geometric_of_sliceActivity B κ A j v hB hA hA' Mass hMassNonneg hs hSlices
    out col hm

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
