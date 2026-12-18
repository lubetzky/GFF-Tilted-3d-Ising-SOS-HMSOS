-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.FlatIsingLaw
public import TiltedIsing.Impl.Ising.JointCutoffJointWindow
public import TiltedIsing.Impl.V2.FlatIsingTransfer
public import TiltedIsing.Impl.V2.FlatIsingExceptionalMass
public import TiltedIsing.Impl.V2.OneSheetPinning
public import Mathlib.Probability.ConditionalProbability
import all TiltedIsing.Impl.Ising.JointCutoffJointWindow
import all TiltedIsing.Impl.Ising.JointCutoffWeightError
import TiltedIsing.Impl.V2.FlatInterfaceCutoffCount

/-! # Comparison of flat and tilted Ising walls -/

@[expose] public section
noncomputable section

namespace TiltedIsing.V2

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl TiltedIsing.Impl.Erasure TiltedIsing.Impl.Ising TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped ENNReal

/-- The rooted height read from a placed erasure in the common cylinder. -/
def rootedErasureHeight {n a b : ℕ+} {B : ℕ} (σ : tiltedConfigs n a b B) :
    ℤ × ℤ → ℤ :=
  fun x ↦ columnHeight (isingErasure n a b B σ) x -
    columnHeight (isingErasure n a b B σ) (0, 0)

/-- The restriction of a finite Gibbs law to an event, normalized and then observed. -/
private theorem weightLaw_subtype_eq_map_cond {α Ω : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]
    (C : Set α) (w : α → ℝ) (hw : ∀ x, 0 < w x) (obs : α → Ω) :
    isingLawOfWeights (fun x : C ↦ w x.1) (obs ∘ Subtype.val) =
      (ProbabilityTheory.cond (isingLawOfWeights w id) C).map obs := by
  classical
  let := Fintype.ofFinite α
  let Z : ℝ≥0∞ := ∑' x : α, ENNReal.ofReal (w x)
  let ZC : ℝ≥0∞ := ∑' x : C, ENNReal.ofReal (w x.1)
  ext E hE
  rw [Measure.map_apply (measurable_of_finite _) hE, ProbabilityTheory.cond_apply
    (Set.toFinite C).measurableSet]
  simp only [isingLawOfWeights_apply _ _ _ hE, isingLawOfWeights_apply _ _ _
    (Set.toFinite C).measurableSet,
    isingLawOfWeights_apply _ _ _ (Set.toFinite (C ∩ obs ⁻¹' E)).measurableSet,
    Function.id_def, Function.comp_apply]
  have hden : (∑' x : α, C.indicator (fun _ ↦ ENNReal.ofReal (w x)) x) = ZC := by
    calc
      _ = ∑' x : α, C.indicator (fun x ↦ ENNReal.ofReal (w x)) x := by
        apply tsum_congr
        intro x
        by_cases hx : x ∈ C <;> simp [hx]
      _ = ZC := (tsum_subtype C (fun x ↦ ENNReal.ofReal (w x))).symm
  let N : ℝ≥0∞ := ∑' x : C, E.indicator (fun _ ↦ ENNReal.ofReal (w x.1)) (obs x.1)
  have hnum : (∑' x : α, (C ∩ obs ⁻¹' E).indicator (fun _ ↦ ENNReal.ofReal (w x)) x) = N := by
    calc
      _ = ∑' x : α, C.indicator
          (fun x ↦ E.indicator (fun _ ↦ ENNReal.ofReal (w x)) (obs x)) x := by
        apply tsum_congr
        intro x
        by_cases hx : x ∈ C <;> by_cases he : obs x ∈ E <;> simp [hx, he]
      _ = N := (tsum_subtype C _).symm
  rw [hden, hnum]
  change ZC⁻¹ * N = (Z⁻¹ * ZC)⁻¹ * (Z⁻¹ * N)
  by_cases hC : C.Nonempty
  · have hZ : Z ≠ 0 := by
      obtain ⟨x, _⟩ := hC
      exact ne_of_gt ((ENNReal.ofReal_pos.mpr (hw x)).trans_le
        (ENNReal.le_tsum (f := fun y ↦ ENNReal.ofReal (w y)) x))
    have hZt : Z ≠ ⊤ := by
      dsimp [Z]
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.mpr (fun _ _ ↦ ENNReal.ofReal_ne_top)
    rw [ENNReal.mul_inv (Or.inl (by simpa using hZt)) (Or.inl (by simpa using hZ)), inv_inv]
    calc
      _ = ZC⁻¹ * ((Z * Z⁻¹) * N) := by rw [ENNReal.mul_inv_cancel hZ hZt, one_mul]
      _ = _ := by ac_rfl
  · have : IsEmpty C := ⟨fun x ↦ hC ⟨x.1, x.2⟩⟩
    simp [N, ZC]

/-- The flat height law is the image of the law on the enclosing tilted cylinder
conditioned on the flat wall spins. The same all-bond energy weights both laws. -/
theorem flatIsingLaw_eq_cond_outer (β : ℝ) (n a b : ℕ+) :
    let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
    let B := flatEnvelope a b M
    (flatIsingLaw β n a b) =
      (ProbabilityTheory.cond (isingFiniteCylinderConfigGibbsLaw β n a b B)
        (flatConfigs n a b M)).map rootedErasureHeight := by
  let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
  let B := flatEnvelope a b M
  let C := flatConfigs n a b M
  let : Finite (tiltedConfigs n a b B) := tiltedConfigs_finite n a b B
  let E : tiltedConfigs n a b B → ℝ := fun σ ↦ isingEnergy n σ.1
  let obs : tiltedConfigs n a b B → ℤ × ℤ → ℤ := rootedErasureHeight
  let w : tiltedConfigs n a b B → ℝ := fun σ ↦ Real.exp (-β * E σ)
  have hμ : isingFiniteCylinderConfigGibbsLaw β n a b B = isingLawOfWeights w id :=
    isingLawOfWeights_exp_energy E id β
  have hcond := weightLaw_subtype_eq_map_cond C w (fun _ ↦ Real.exp_pos _) obs
  change gibbsLaw C E obs β = (ProbabilityTheory.cond
    (isingFiniteCylinderConfigGibbsLaw β n a b B) C).map obs
  rw [hμ]
  exact hcond

/-- The tilted height law is the image of the law on a larger tilted cylinder
conditioned on its original wall spins. Erasure uses the same placed configuration. -/
theorem isingLaw_eq_cond_outer (β : ℝ) (n a b : ℕ+) {B : ℕ}
    (hMB : ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊ ≤ B) :
    let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
    (isingLaw β n a b) =
      (ProbabilityTheory.cond (isingFiniteCylinderConfigGibbsLaw β n a b B)
        {σ | σ.1 ∈ tiltedConfigs n a b M}).map rootedErasureHeight := by
  let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
  let C : Set (tiltedConfigs n a b B) := {σ | σ.1 ∈ tiltedConfigs n a b M}
  let : Finite (tiltedConfigs n a b B) := tiltedConfigs_finite n a b B
  let e : tiltedConfigs n a b M ≃ C :=
    { toFun := fun σ ↦ ⟨⟨σ.1, tiltedConfigs_mono_cutoff n a b hMB σ.1 σ.2⟩, σ.2⟩
      invFun := fun σ ↦ ⟨σ.1.1, σ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change isingLaw β n a b = (ProbabilityTheory.cond
    (isingFiniteCylinderConfigGibbsLaw β n a b B) C).map rootedErasureHeight
  rw [isingLaw, isingLawOfWeights_exp_energy, isingFiniteCylinderConfigGibbsLaw,
    isingLawOfWeights_exp_energy, ← weightLaw_subtype_eq_map_cond _ _ (fun _ ↦ Real.exp_pos _)]
  convert isingLawOfWeights_equiv_observe e
    (fun σ ↦ Real.exp (-β * (isingEnergy n σ.1 : ℝ)))
    (fun σ ↦ Real.exp (-β * (isingEnergy n σ.1.1 : ℝ)))
    (fun _ ↦ rfl) (rootedErasureHeight ∘ Subtype.val) using 2
  funext σ x
  have he := erasure_extension_invariant n a b hMB σ.1 σ.2 (e σ).1.2
  change columnHeight (isingErasure n a b M σ) x -
    columnHeight (isingErasure n a b M σ) (0, 0) =
    columnHeight (isingErasure n a b B ⟨σ.1, (e σ).1.2⟩) x -
    columnHeight (isingErasure n a b B ⟨σ.1, (e σ).1.2⟩) (0, 0)
  rw [he]

private theorem innerTilted_flatWalls {n a b : ℕ+} {L M : ℕ} (σ : tiltedConfigs n a b L)
    (hLM : (L : ℝ) < M)
    (hheight : ∀ c : Cube, 0 ≤ interfaceTiltedHeight n a b c - flatHeight n a b c ∧
      interfaceTiltedHeight n a b c - flatHeight n a b c ≤ (M : ℝ) - L) :
    FlatWalls n a b M σ.1 := by
  intro c
  have hd := hheight c
  constructor
  · intro hc
    have hc' : (flatHeight n a b c : ℝ) < -(M : ℝ) := by exact_mod_cast hc
    exact σ.2.2.1 c ((inBottomSlab_iff_interfaceTiltedHeight n a b L c).2 (by linarith))
  · intro hc
    have hc' : (M : ℝ) ≤ flatHeight n a b c := by exact_mod_cast hc
    exact σ.2.2.2 c ((inTopSlab_iff_interfaceTiltedHeight n a b L c).2 (by linarith))

/-- The flat and tilted admissible configurations lie between the same inner and outer
tilted cylinders. All inclusions identify a spin field with the same field in the larger band. -/
theorem flatIsing_commonCylinder (n a b : ℕ+) (M : ℕ)
    (hHM : 2 * ((a : ℕ) + (b : ℕ)) + 2 ≤ M) :
    let L := M - (2 * ((a : ℕ) + (b : ℕ)) + 2)
    let B := flatEnvelope a b M
    tiltedConfigs n a b L ⊆ Subtype.val '' flatConfigs n a b M ∧
      Subtype.val '' flatConfigs n a b M ⊆ tiltedConfigs n a b B ∧
      tiltedConfigs n a b L ⊆ tiltedConfigs n a b M ∧
      tiltedConfigs n a b M ⊆ tiltedConfigs n a b B := by
  intro L B
  have hLM : L < M := by dsimp [L]; omega
  have hMB : M ≤ B := by dsimp [B, flatEnvelope]; omega
  have hLs : (L : ℝ) + ((2 * ((a : ℕ) + (b : ℕ)) + 2 : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hHM)
  have hgeo (c : Cube) : 0 ≤ interfaceTiltedHeight n a b c - flatHeight n a b c ∧
      interfaceTiltedHeight n a b c - flatHeight n a b c ≤ (M : ℝ) - L := by
    obtain ⟨h₀, h₁⟩ := flatHeight_centered_difference n a b c
    push_cast at hLs
    exact ⟨h₀, by linarith⟩
  refine ⟨?_, ?_, tiltedConfigs_mono_cutoff n a b hLM.le,
    tiltedConfigs_mono_cutoff n a b hMB⟩
  · intro σ hσ
    let τ : tiltedConfigs n a b B :=
      ⟨σ, tiltedConfigs_mono_cutoff n a b (hLM.le.trans hMB) σ hσ⟩
    exact ⟨τ, innerTilted_flatWalls ⟨σ, hσ⟩ (by exact_mod_cast hLM) hgeo, rfl⟩
  · rintro σ ⟨τ, _, rfl⟩
    exact τ.2

private theorem real_cond_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (C A : Set α) (hC : MeasurableSet C) :
    (ProbabilityTheory.cond μ C).real A = μ.real (A ∩ C) / μ.real C := by
  rw [Measure.real, ProbabilityTheory.cond_apply hC, Set.inter_comm C A,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [Measure.real]
  ring

private theorem eventTv_of_common_restriction {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] (μ : Measure α) [IsProbabilityMeasure μ]
    (G : Set α) (hG : MeasurableSet G) (obs : α → Ω) (ho : Measurable obs)
    (ν₁ ν₂ : Measure Ω) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ A : Set Ω, MeasurableSet A →
      μ.real (G ∩ obs ⁻¹' A) ≤ ν₁.real A ∧ μ.real (G ∩ obs ⁻¹' A) ≤ ν₂.real A) :
    InterfaceEventTotalVariationBound ν₁ ν₂ (μ.real Gᶜ) := by
  intro A hA
  have hsplit : μ.real (G ∩ obs ⁻¹' A) + μ.real (G ∩ obs ⁻¹' Aᶜ) = μ.real G := by
    rw [← measureReal_union (by
      rw [Set.disjoint_left]
      exact fun _ hx hy ↦ hy.2 hx.2) (hG.inter (ho hA.compl))]
    congr 1
    ext x
    simp
  have hGcomp := measureReal_add_measureReal_compl hG (μ := μ)
  have hA₁ := measureReal_add_measureReal_compl hA (μ := ν₁)
  have hA₂ := measureReal_add_measureReal_compl hA (μ := ν₂)
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hGcomp hA₁ hA₂
  obtain ⟨h₁, h₂⟩ := h A hA
  obtain ⟨h₁c, h₂c⟩ := h Aᶜ hA.compl
  simp only [Measure.real] at hsplit h₁ h₂ h₁c h₂c ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem pins_mass_pos {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ) (hw : ∀ x, 0 < w x) (C : Set α) (hC : C.Nonempty) :
    isingLawOfWeights w id C ≠ 0 := by
  obtain ⟨x, hx⟩ := hC
  have h₁ : 0 < ENNReal.ofReal (w x) := ENNReal.ofReal_pos.mpr (hw x)
  rw [isingLawOfWeights_apply _ _ _ (Set.toFinite C).measurableSet]
  apply ne_of_gt
  apply ENNReal.mul_pos
  · exact ENNReal.inv_ne_zero.mpr (Summable.of_finite : Summable w).tsum_ofReal_ne_top
  · have htsum := ENNReal.le_tsum (f := fun y ↦ C.indicator
        (fun _ ↦ ENNReal.ofReal (w y)) (id y)) x
    exact (h₁.trans_le (by simpa [hx] using htsum)).ne'

private theorem finiteCylinder_pin_tv (hP : OneSheetPinningStatement)
    {n a b : ℕ+} {L B : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (C₁ C₂ : Set (tiltedConfigs n a b B)) (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty)
    (hPins : ∀ (I : ErasureInterface n a b B),
      I.1.1 ∈ tiltedConfigs n a b L →
        (∃ P : Set Cube, C₁ = {σ | Set.EqOn σ.1 I.1.1 P}) ∧
        (∃ P : Set Cube, C₂ = {σ | Set.EqOn σ.1 I.1.1 P})) :
    let μ := isingFiniteCylinderConfigGibbsLaw β n a b B
    InterfaceEventTotalVariationBound
      ((ProbabilityTheory.cond μ C₁).map rootedErasureHeight)
      ((ProbabilityTheory.cond μ C₂).map rootedErasureHeight)
      (μ.real {σ | endSeparatingCount n a b B σ ≠ 1 ∨
        (erasureInterfaceOfConfig n a b B σ).1.1 ∉ tiltedConfigs n a b L}) := by
  classical
  let α := tiltedConfigs n a b B
  let : Finite α := tiltedConfigs_finite n a b B
  let : Fintype (ErasureInterface n a b B) := Fintype.ofFinite _
  let μ := isingFiniteCylinderConfigGibbsLaw β n a b B
  let w : α → ℝ := fun σ ↦ Real.exp (-β * (isingEnergy n σ.1 : ℝ))
  have hw (σ : α) : 0 < w σ := Real.exp_pos _
  have hμ : μ = isingLawOfWeights w id :=
    isingLawOfWeights_exp_energy (fun σ : α ↦ (isingEnergy n σ.1 : ℝ)) id β
  let : IsProbabilityMeasure μ := by
    rw [hμ]
    apply isingLawOfWeights_probability _ _ (fun σ ↦ (hw σ).le) Summable.of_finite
    obtain ⟨x, -⟩ := hC₁
    exact (hw x).trans_le ((Summable.of_finite : Summable w).le_tsum x (fun y _ ↦ (hw y).le))
  have hμC₁ : μ C₁ ≠ 0 := hμ ▸ pins_mass_pos w hw C₁ hC₁
  have hμC₂ : μ C₂ ≠ 0 := hμ ▸ pins_mass_pos w hw C₂ hC₂
  let ν₁ := ProbabilityTheory.cond μ C₁
  let ν₂ := ProbabilityTheory.cond μ C₂
  let : IsProbabilityMeasure ν₁ := cond_isProbabilityMeasure hμC₁
  let : IsProbabilityMeasure ν₂ := cond_isProbabilityMeasure hμC₂
  let obs : α → ℤ × ℤ → ℤ := rootedErasureHeight
  have ho : Measurable obs := measurable_of_finite _
  let G : Set α := {σ | endSeparatingCount n a b B σ = 1 ∧
    (erasureInterfaceOfConfig n a b B σ).1.1 ∈ tiltedConfigs n a b L}
  change InterfaceEventTotalVariationBound (ν₁.map obs) (ν₂.map obs) _
  have hcomplement : Gᶜ = {σ | endSeparatingCount n a b B σ ≠ 1 ∨
      (erasureInterfaceOfConfig n a b B σ).1.1 ∉ tiltedConfigs n a b L} := by
    ext σ
    change (¬ (_ = 1 ∧ _ ∈ tiltedConfigs n a b L)) ↔
      (endSeparatingCount n a b B σ ≠ 1 ∨
        (erasureInterfaceOfConfig n a b B σ).1.1 ∉ tiltedConfigs n a b L)
    exact not_and_or
  rw [← hcomplement]
  apply eventTv_of_common_restriction μ G (Set.toFinite G).measurableSet obs ho
  intro A hA
  let F (I : ErasureInterface n a b B) : Set α :=
    {σ | endSeparatingCount n a b B σ = 1 ∧ isingErasure n a b B σ = I.1.1}
  let J : Finset (ErasureInterface n a b B) := Finset.univ.filter fun I ↦
    I.1.1 ∈ tiltedConfigs n a b L ∧
      (fun x ↦ columnHeight I.1.1 x - columnHeight I.1.1 (0, 0)) ∈ A
  have hcover : G ∩ obs ⁻¹' A = ⋃ I ∈ J, F I := by
    ext σ
    change (σ ∈ G ∧ obs σ ∈ A) ↔ _
    simp only [Set.mem_iUnion, J, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨erasureInterfaceOfConfig n a b B σ, ⟨h.1.2, h.2⟩, h.1.1, rfl⟩
    · rintro ⟨I, hI, hK, he⟩
      change isingErasure n a b B σ = I.1.1 at he
      exact ⟨⟨hK, by change isingErasure n a b B σ ∈ _; rw [he]; exact hI.1⟩,
        by unfold obs rootedErasureHeight; rw [he]; exact hI.2⟩
  have hd : Set.PairwiseDisjoint (↑J) F := by
    intro I _ I' _ hne
    change Disjoint (F I) (F I')
    rw [Set.disjoint_left]
    intro σ hσ hσ'
    exact hne (Subtype.ext (Subtype.ext (hσ.2.symm.trans hσ'.2)))
  have hdom (C : Set α) (hμC : μ C ≠ 0)
      (hpin : ∀ I : ErasureInterface n a b B, I.1.1 ∈ tiltedConfigs n a b L →
        ∃ P : Set Cube, C = {σ | Set.EqOn σ.1 I.1.1 P}) :
      μ.real (G ∩ obs ⁻¹' A) ≤ ((ProbabilityTheory.cond μ C).map obs).real A := by
    let ν := ProbabilityTheory.cond μ C
    let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hμC
    have hm (I : ErasureInterface n a b B) (_hI : I ∈ J) : MeasurableSet (F I) :=
      (Set.toFinite (F I)).measurableSet
    change _ ≤ (ν.map obs).real A
    rw [map_measureReal_apply ho hA]
    calc
      μ.real (G ∩ obs ⁻¹' A) = ∑ I ∈ J, μ.real (F I) := by
        rw [hcover, measureReal_biUnion_finset hd hm]
      _ ≤ ∑ I ∈ J, ν.real (F I) := by
        apply Finset.sum_le_sum
        intro I hI
        obtain ⟨P, hP'⟩ := hpin I (Finset.mem_filter.mp hI).2.1
        have hcorr : μ.real (F I) * μ.real C ≤ μ.real (F I ∩ C) := by
          rw [hP']
          exact hP hβ I P
        rw [real_cond_apply μ C (F I) (Set.toFinite C).measurableSet]
        exact (le_div_iff₀ (ENNReal.toReal_pos hμC (measure_ne_top μ C))).2 hcorr
      _ = ν.real (G ∩ obs ⁻¹' A) := by
        rw [hcover, measureReal_biUnion_finset hd hm]
      _ ≤ ν.real (obs ⁻¹' A) := measureReal_mono Set.inter_subset_right
  exact ⟨hdom C₁ hμC₁ (fun I hI ↦ (hPins I hI).1),
    hdom C₂ hμC₂ (fun I hI ↦ (hPins I hI).2)⟩

private theorem flat_pins {n a b : ℕ+} {M : ℕ}
    (I : tiltedConfigs n a b (flatEnvelope a b M)) (hI : FlatWalls n a b M I.1) :
    flatConfigs n a b M =
      {σ | Set.EqOn σ.1 I.1 {c | flatHeight n a b c < -(M : ℤ) ∨
        (M : ℤ) ≤ flatHeight n a b c}} := by
  ext σ
  change FlatWalls n a b M σ.1 ↔ _
  constructor
  · intro hσ c hc
    rcases hc with hc | hc
    · exact ((hσ c).1 hc).trans ((hI c).1 hc).symm
    · exact ((hσ c).2 hc).trans ((hI c).2 hc).symm
  · intro hσ c
    exact ⟨fun hc ↦ (hσ (Or.inl hc)).trans ((hI c).1 hc),
      fun hc ↦ (hσ (Or.inr hc)).trans ((hI c).2 hc)⟩

private theorem tilted_pins {n a b : ℕ+} {M B : ℕ}
    (I : tiltedConfigs n a b B) (hI : I.1 ∈ tiltedConfigs n a b M) :
    {σ : tiltedConfigs n a b B | σ.1 ∈ tiltedConfigs n a b M} =
      {σ | Set.EqOn σ.1 I.1 {c | InBottomSlab n a b M c ∨ InTopSlab n a b M c}} := by
  ext σ
  change σ.1 ∈ tiltedConfigs n a b M ↔ _
  constructor
  · intro hσ c hc
    rcases hc with hc | hc
    · exact (hσ.2.1 c hc).trans (hI.2.1 c hc).symm
    · exact (hσ.2.2 c hc).trans (hI.2.2 c hc).symm
  · intro hσ
    exact ⟨σ.2.1, fun c hc ↦ (hσ (Or.inl hc)).trans (hI.2.1 c hc),
      fun c hc ↦ (hσ (Or.inr hc)).trans (hI.2.2 c hc)⟩

private theorem flatIsingTv_finite (hP : OneSheetPinningStatement) {n a b : ℕ+} {β : ℝ}
    (hβ : 0 ≤ β) :
    let M := multipleSurfacesCutoff n
    let B := flatEnvelope a b M
    let H := 2 * ((a : ℕ) + (b : ℕ)) + 2
    H ≤ M →
    InterfaceEventTotalVariationBound (flatIsingLaw β n a b) (isingLaw β n a b)
      ((isingFiniteCylinderConfigGibbsLaw β n a b B).real
        {σ | endSeparatingCount n a b B σ ≠ 1 ∨
          (erasureInterfaceOfConfig n a b B σ).1.1 ∉ tiltedConfigs n a b (M - H)}) := by
  intro M B H hHM
  obtain ⟨hF, _, hLM, _⟩ := flatIsing_commonCylinder n a b M hHM
  have hMB' : M ≤ B := by dsimp [B, flatEnvelope]; omega
  obtain ⟨σ, hσL, -⟩ := tiltedConfigs_bubbleFree_nonempty n a b (M - H)
  obtain ⟨τ, hτ, hτσ⟩ := hF hσL
  have hflat : (flatConfigs n a b M).Nonempty := ⟨τ, hτ⟩
  have htilted : ({τ : tiltedConfigs n a b B | τ.1 ∈ tiltedConfigs n a b M}).Nonempty :=
    ⟨τ, by change τ.1 ∈ tiltedConfigs n a b M; rw [hτσ]; exact hLM hσL⟩
  rw [flatIsingLaw_eq_cond_outer β n a b, isingLaw_eq_cond_outer β n a b hMB']
  refine finiteCylinder_pin_tv (L := M - H) hP hβ _ _ hflat htilted ?_
  intro I hI
  obtain ⟨τ, hτ, he⟩ := hF hI
  have hτI : τ = I.1 := Subtype.ext he
  refine ⟨⟨_, flat_pins I.1 (hτI ▸ hτ)⟩, ⟨_, tilted_pins I.1 (hLM hI)⟩⟩

private theorem flatWallMargin_eventually {θ₁ θ₂ : ℝ} {Θ : ℕ+ → ℕ+ × ℕ+}
    (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∀ᶠ n in atTop, 2 * ((Θ n).1 + (Θ n).2 : ℕ) + 2 <
      ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊ := by
  let C : ℝ := max (max θ₁ θ₂) 0 + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith [le_max_right (max θ₁ θ₂) 0]
  have h₁ := hΘ.1.eventually (eventually_le_nhds (show θ₁ < C by
    dsimp [C]; linarith [(le_max_left θ₁ θ₂).trans (le_max_left (max θ₁ θ₂) 0)]))
  have h₂ := hΘ.2.eventually (eventually_le_nhds (show θ₂ < C by
    dsimp [C]; linarith [(le_max_right θ₁ θ₂).trans (le_max_left (max θ₁ θ₂) 0)]))
  have hn := (tendsto_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    tendsto_PNat_val_atTop_atTop)) (4 * C + 3)
  filter_upwards [h₁, h₂, hn] with n ha hb hn
  have hnpos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hnone : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have ha' := (div_le_iff₀ hnpos).mp ha
  have hb' := (div_le_iff₀ hnpos).mp hb
  have hExp := Real.add_one_le_exp (((n : ℕ) : ℝ) ^ 2)
  have hM := Nat.le_ceil (Real.exp (((n : ℕ) : ℝ) ^ 2))
  change 4 * C + 3 ≤ ((n : ℕ) : ℝ) at hn
  exact_mod_cast (show
    ((2 * ((Θ n).1 + (Θ n).2 : ℕ) + 2 : ℕ) : ℝ) <
      (⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊ : ℕ) by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn hnpos.le])

/-- Pinning transfers the outer one-sheet mass in the inner band to both wall laws.
The exceptional mass therefore bounds the eventwise total variation of their rooted heights. -/
theorem flatIsingTv_of_pinning_and_mass (hP : OneSheetPinningStatement)
    (hM : FlatIsingExceptionalMassStatement) : FlatIsingTvStatement := by
  intro K hK
  obtain ⟨β₀, hβ₀, hmass⟩ := hM K hK
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ θ hθ Θ hΘ
  let H (n : ℕ+) : ℕ := 2 * ((Θ n).1 + (Θ n).2 : ℕ) + 2
  let B (n : ℕ+) := multipleSurfacesCutoff n + H n
  let L (n : ℕ+) := multipleSurfacesCutoff n - H n
  let ε (n : ℕ+) : ℝ :=
    (isingFiniteCylinderConfigGibbsLaw β n (Θ n).1 (Θ n).2 (B n)).real
      {σ | endSeparatingCount n (Θ n).1 (Θ n).2 (B n) σ ≠ 1 ∨
        (erasureInterfaceOfConfig n (Θ n).1 (Θ n).2 (B n) σ).1.1 ∉
          tiltedConfigs n (Θ n).1 (Θ n).2 (L n)}
  refine ⟨ε, hmass β hβ θ.1 θ.2 hθ Θ hΘ, ?_⟩
  filter_upwards [flatWallMargin_eventually hΘ] with n hn
  exact flatIsingTv_finite hP (n := n) (a := (Θ n).1) (b := (Θ n).2)
    (hβ₀.le.trans hβ) hn.le

end TiltedIsing.V2
