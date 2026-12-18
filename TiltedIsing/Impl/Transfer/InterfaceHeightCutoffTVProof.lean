-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTheoremReconstructionSteps
import TiltedIsing.Impl.Transfer.InterfaceTheoremApplicationAssembly
import TiltedIsing.Impl.Transfer.PhysicalInterfaceCutoffLimit
import TiltedIsing.Impl.Lozenge.TorusBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Projection of the physical band comparison to rooted heights -/

public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

private theorem gibbsLaw_apply_weighted {α γ : Type*} [MeasurableSpace γ]
    (S : Set α) (E : α → ℝ) (obs : α → γ) (β c : ℝ)
    (w : S → ℝ≥0∞) (hw : ∀ a : S, ENNReal.ofReal (Real.exp (-β * E a)) =
      ENNReal.ofReal (Real.exp c) * w a)
    (A : Set γ) (hA : MeasurableSet A) :
    gibbsLaw S E obs β A =
      (∑' a : S, if obs a ∈ A then w a else 0) / (∑' a : S, w a) := by
  classical
  simp only [gibbsLaw, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hA,
    Measure.dirac_apply' _ hA, hw]
  rw [show (∑' a : S, ENNReal.ofReal (Real.exp c) * w a * A.indicator 1 (obs a)) =
      ENNReal.ofReal (Real.exp c) * ∑' a : S, if obs a ∈ A then w a else 0 by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    by_cases ha : obs a ∈ A <;> simp [ha]]
  rw [ENNReal.tsum_mul_left, mul_comm (_⁻¹), ← div_eq_mul_inv]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top

private theorem exp_perturbedPhysicalEnergy {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hβ : β ≠ 0) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    ENNReal.ofReal (Real.exp (-β * interfacePerturbedPhysicalEnergy U β hn φ hφ I)) =
      ENNReal.ofReal (Real.exp (-β * torusArea n Θ₁ Θ₂)) *
        interfacePerturbedWeight U β hn φ hφ I.1 := by
  unfold interfacePerturbedPhysicalEnergy interfacePerturbedWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  field_simp
  ring

private def rootedHeights {n Θ₁ Θ₂ : ℕ+} (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (x : ℤ × ℤ) : ℤ :=
  columnHeight I.1.1 x - columnHeight I.1.1 (0, 0)

private theorem band_rootedHeights {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ M) :
    rootedHeights (physicalInterfaceRootOf (physicalInterfaceBandInclusion J)) =
      fun x => columnHeight J.1.1 x - columnHeight J.1.1 (0, 0) := by
  let I := physicalInterfaceBandInclusion J
  let k := -physicalInterfaceRootHeight I
  have he := physicalInterface_columnHeight_cubeTranslate I.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M I.1 J.1.2 2) (0, 0, k)
  funext x
  change columnHeight (interfaceVerticalTranslate I.1 k) x -
    columnHeight (interfaceVerticalTranslate I.1 k) (0, 0) =
      columnHeight I.1 x - columnHeight I.1 (0, 0)
  have ht : interfaceVerticalTranslate I.1 k = fun c : Cube => I.1 (c - (0, 0, k)) := by
    funext c
    simp [interfaceVerticalTranslate, Prod.add_def, sub_eq_add_neg]
  rw [ht, he]
  simp [physicalHmsosTranslate]

private theorem sum_pushforward_atoms {α ι : Type*} [DecidableEq ι] (f : α → ι)
    (w : α → ℝ≥0∞) (Z : ℝ≥0∞) (S : Set ι) :
    (∑' a, if f a ∈ S then w a else 0) / Z =
      ∑' i, if i ∈ S then (∑' a, if f a = i then w a else 0) / Z else 0 := by
  classical
  have hterm (i : ι) :
      (if i ∈ S then (∑' a, if f a = i then w a else 0) / Z else 0) =
        Z⁻¹ * ∑' a, if f a = i ∧ i ∈ S then w a else 0 := by
    by_cases hi : i ∈ S <;> simp [hi, ENNReal.div_eq_inv_mul]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm, ENNReal.div_eq_inv_mul]
  congr 1
  apply tsum_congr
  intro a
  rw [tsum_eq_single (f a)]
  · simp
  · intro i hi
    simp [Ne.symm hi]

private theorem rootedHeightLaw_apply {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hβ : β ≠ 0) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (A : Set (ℤ × ℤ → ℤ)) (hA : MeasurableSet A) :
    interfacePerturbedRootedHeightLaw U β hn φ hφ A =
      ∑' I, if rootedHeights I ∈ A then physicalInterfaceRootProbability U β hn φ hφ I else 0 := by
  classical
  let e := Equiv.Set.univ (PhysicalInterfaceRoot n Θ₁ Θ₂)
  change gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂))
    (interfacePerturbedPhysicalEnergy U β hn φ hφ) rootedHeights β A = _
  rw [gibbsLaw_apply_weighted
    _ _ rootedHeights β (-β * torusArea n Θ₁ Θ₂)
    (fun I => interfacePerturbedWeight U β hn φ hφ I.1.1)
    (fun I => exp_perturbedPhysicalEnergy U β hβ hn φ hφ I.1) A hA]
  let w : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ :=
    fun I => interfacePerturbedWeight U β hn φ hφ I.1
  change (∑' I : (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂)),
    if rootedHeights (e I) ∈ A then w (e I) else 0) / (∑' I, w (e I)) = _
  rw [e.tsum_eq (fun I => if rootedHeights I ∈ A then w I else 0), e.tsum_eq w]
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro I
  by_cases hI : rootedHeights I ∈ A <;>
    simp [hI, w, physicalInterfaceRootProbability, physicalInterfaceRootPartitionENN,
      ENNReal.div_eq_inv_mul]

private theorem bandHeightLaw_apply {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hβ : β ≠ 0) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (M : ℕ+)
    (A : Set (ℤ × ℤ → ℤ)) (hA : MeasurableSet A) :
    interfacePerturbedBandHeightLaw U β hn φ hφ M A =
      ∑' I, if rootedHeights I ∈ A then
        physicalInterfaceBandRootProbability U β hn φ hφ M I else 0 := by
  classical
  let S : Set (Cube → Bool) := {σ | σ ∈ tiltedConfigs n Θ₁ Θ₂ (M : ℕ) ∧
    IsBubbleFree n Θ₁ Θ₂ (M : ℕ) σ}
  let e : S ≃ BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ) :=
    ⟨fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩, fun J => ⟨J.1.1, J.1.2, J.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let f := fun J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ) =>
    physicalInterfaceRootOf (physicalInterfaceBandInclusion J)
  let w := fun J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ) =>
    interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J)
  have hw (J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ)) :
      interfacePerturbedWeight U β hn φ hφ (f J).1 = w J := by
    simpa [f, w, physicalInterfaceRootOf] using
      physicalInterfacePerturbedWeight_vertical U β hn φ hφ
        (physicalInterfaceBandInclusion J) (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion J))
  rw [interfacePerturbedBandHeightLaw, gibbsLaw_apply_weighted _ _ _ β
    (-β * torusArea n Θ₁ Θ₂) (fun a : S => w (e a)) ?_ A hA]
  · have hobs (a : S) :
        (fun x => columnHeight a.1 x - columnHeight a.1 (0, 0)) = rootedHeights (f (e a)) :=
      (band_rootedHeights (e a)).symm
    have hsum :
        (∑' a : S, if (fun x => columnHeight a.1 x - columnHeight a.1 (0, 0)) ∈ A
          then w (e a) else 0) =
        ∑' a : S, if rootedHeights (f (e a)) ∈ A then w (e a) else 0 := by
      apply tsum_congr
      intro a
      rw [hobs a]
    rw [hsum, e.tsum_eq (fun J => if rootedHeights (f J) ∈ A then w J else 0),
      e.tsum_eq w]
    exact sum_pushforward_atoms f w _ (rootedHeights ⁻¹' A)
  · intro a
    have ha : a.1 ∈ tiltedConfigs n Θ₁ Θ₂ (M : ℕ) ∧
        IsBubbleFree n Θ₁ Θ₂ (M : ℕ) a.1 := a.2
    rw [dite_eq_left ha, ← hw (e a)]
    exact exp_perturbedPhysicalEnergy U β hβ hn φ hφ (f (e a))

private theorem heightLaw_eventDiff_le {ι Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (obs : ι → Ω) (p q : ι → ℝ≥0∞)
    (hp : ∑' i, p i = 1) (hq : ∑' i, q i = 1)
    (hμ : ∀ A : Set Ω, MeasurableSet A → μ A = ∑' i, if obs i ∈ A then p i else 0)
    (hν : ∀ A : Set Ω, MeasurableSet A → ν A = ∑' i, if obs i ∈ A then q i else 0) :
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      InterfaceEventTotalVariationBound μ ν (∑' i, |(p i).toReal - (q i).toReal|) := by
  classical
  have hpμ : IsProbabilityMeasure μ := by
    constructor
    rw [hμ Set.univ MeasurableSet.univ]
    simpa using hp
  have hqν : IsProbabilityMeasure ν := by
    constructor
    rw [hν Set.univ MeasurableSet.univ]
    simpa using hq
  refine ⟨hpμ, hqν, ?_⟩
  intro A hA
  have hsum (w : ι → ℝ≥0∞) (hw : ∑' i, w i = 1) : (∑' i, w i) ≠ ⊤ := by
    rw [hw]
    exact ENNReal.one_ne_top
  have hfinite (w : ι → ℝ≥0∞) (hw : ∑' i, w i = 1) (i : ι) : w i ≠ ⊤ :=
    ne_top_of_le_ne_top (hsum w hw) (ENNReal.le_tsum i)
  let d : ι → ℝ := fun i => (p i).toReal - (q i).toReal
  have hd : Summable d :=
    (ENNReal.summable_toReal (hsum p hp)).sub (ENNReal.summable_toReal (hsum q hq))
  have hpA := (ENNReal.summable_toReal (hsum p hp)).indicator (obs ⁻¹' A)
  have hqA := (ENNReal.summable_toReal (hsum q hq)).indicator (obs ⁻¹' A)
  have hreal (w : ι → ℝ≥0∞) (hw : ∑' i, w i = 1) (m : Measure Ω)
      (hm : m A = ∑' i, if obs i ∈ A then w i else 0) :
      (m A).toReal = ∑' i, (obs ⁻¹' A).indicator (fun i => (w i).toReal) i := by
    rw [hm, ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro i
      by_cases hi : obs i ∈ A <;> simp [hi]
    · intro i
      by_cases hi : obs i ∈ A
      · simpa [hi] using hfinite w hw i
      · simp [hi]
  rw [hreal p hp μ (hμ A hA), hreal q hq ν (hν A hA), ← hpA.tsum_sub hqA]
  have heq :
      (fun i => (obs ⁻¹' A).indicator (fun i => (p i).toReal) i -
        (obs ⁻¹' A).indicator (fun i => (q i).toReal) i) =
          (obs ⁻¹' A).indicator d := by
    funext i
    by_cases hi : obs i ∈ A <;> simp [hi, d]
  rw [heq]
  calc
    _ ≤ ∑' i, ‖(obs ⁻¹' A).indicator d i‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (hd.indicator (obs ⁻¹' A)).norm
    _ ≤ _ := by
      apply ((hd.indicator (obs ⁻¹' A)).norm).tsum_le_tsum _ (by
        simpa only [Real.norm_eq_abs] using hd.norm)
      intro i
      by_cases hi : obs i ∈ A <;> simp [hi, d, Real.norm_eq_abs]

private theorem rootedAtoms_sum_one {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (hZ : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤)
    (hZ0 : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ 0) :
    ∑' I, physicalInterfaceRootProbability U β hn φ hφ I = 1 := by
  simp only [physicalInterfaceRootProbability, ENNReal.div_eq_inv_mul,
    ENNReal.tsum_mul_left]
  exact ENNReal.inv_mul_cancel hZ0 hZ

private theorem bandAtoms_sum_one {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (M : ℕ+) :
    ∑' I, physicalInterfaceBandRootProbability U β hn φ hφ M I = 1 := by
  classical
  let Z := physicalInterfaceBandPartitionENN U β hn φ hφ M
  let JType := BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ)
  let w : JType → ℝ≥0∞ := fun J =>
    interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J)
  let f : JType → PhysicalInterfaceRoot n Θ₁ Θ₂ := fun J =>
    physicalInterfaceRootOf (physicalInterfaceBandInclusion J)
  let _ : Fintype (InterfaceCylinderConfig n Θ₁ Θ₂ (M : ℕ)) :=
    (tiltedConfigs_finite n Θ₁ Θ₂ (M : ℕ)).fintype
  let _ : Fintype JType := Fintype.ofFinite _
  have hZ : Z ≠ ⊤ := by
    change (∑' J, w J) ≠ ⊤
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun J _ => by simp [w, interfacePerturbedWeight])
  obtain ⟨σ, hσ, hNB⟩ := tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ (M : ℕ)
  let J : JType := ⟨⟨σ, hσ⟩, hNB⟩
  have hZ0 : Z ≠ 0 := (lt_of_lt_of_le
    (show 0 < w J from ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    (show w J ≤ Z from ENNReal.le_tsum (f := w) J)).ne'
  have hh := sum_pushforward_atoms f w Z Set.univ
  simp only [Set.mem_univ, ite_true] at hh
  change (∑' I, (∑' J, if f J = I then w J else 0) / Z) = 1
  exact hh.symm.trans (ENNReal.div_self hZ0 hZ)

/-- A full rooted-interface atom estimate implies the corresponding cutoff
comparison for the source height observables. -/
theorem interfaceHeightCutoffTV_of_rootedAtomBound
    (hAtom : ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀),
      ∃ β₀ : ℝ, ∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, 0 < C ∧
        ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
          (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
          (β : ℝ), β₀ ≤ β →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s) →
          (((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s) →
          ∀ M : ℕ+,
            (1 / 2 : ℝ) * (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              |(physicalInterfaceBandRootProbability U β hn φ hφ M I).toReal -
                (physicalInterfaceRootProbability U β hn φ hφ I).toReal|) ≤
              min 1 (C * (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ))) :
    InterfaceHeightCutoffTVStatement := by
  intro C₀ U K hK
  obtain ⟨_, s, _, _, hs, hSlopes⟩ := compactPositiveSlopes_bounds K hK
  obtain ⟨βa, hAtom⟩ := hAtom U
  obtain ⟨C, hC, hAtom⟩ := hAtom s hs.le
  obtain ⟨βf, hFinite⟩ := physicalInterfaceLaw_rootedFiniteness U
  let β₀ := max 1 (max βa βf)
  refine ⟨2 * max 1 C, β₀, by positivity, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ hSlope hn φ hφ M
  have hβpos : 0 < β := zero_lt_one.trans_le ((le_max_left 1 _).trans hβ)
  have hβa : βa ≤ β := (le_max_left βa βf).trans ((le_max_right 1 _).trans hβ)
  have hβf : βf ≤ β := (le_max_right βa βf).trans ((le_max_right 1 _).trans hβ)
  have hZ : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤ :=
    hFinite hn φ hφ β hβf
  have hZ0 : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ 0 := by
    obtain ⟨σ, hσ, hNB⟩ := tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ 1
    let I := physicalInterfaceRootOf (physicalInterfaceBandInclusion ⟨⟨σ, hσ⟩, hNB⟩)
    have hpos : 0 < interfacePerturbedWeight U β hn φ hφ I.1 := by
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact (hpos.trans_le (ENNReal.le_tsum
      (f := fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        interfacePerturbedWeight U β hn φ hφ I.1) I)).ne'
  obtain ⟨hp, hq, hTV⟩ := heightLaw_eventDiff_le _ _ rootedHeights _ _
    (bandAtoms_sum_one U β hn φ hφ M) (rootedAtoms_sum_one U β hn φ hφ hZ hZ0)
    (bandHeightLaw_apply U β hβpos.ne' hn φ hφ M)
    (rootedHeightLaw_apply U β hβpos.ne' hn φ hφ)
  refine ⟨hp, hq, fun A hA => (hTV A hA).trans ?_⟩
  have hS := hSlopes _ hSlope
  have hL1 := hAtom hn φ hφ β hβa hS.2.1 hS.2.2 M
  let r : ℝ := (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ)
  have harea : (torusArea n Θ₁ Θ₂ : ℝ) =
      ((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) := by
    simp only [torusArea, Nat.cast_mul, Nat.cast_add]
    ring
  rw [← harea]
  change _ ≤ 2 * max 1 C * min 1 r
  rw [mul_div_assoc] at hL1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hmul : min 1 (C * r) ≤ max 1 C * min 1 r := by
    by_cases h : r ≤ 1
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
    · rw [min_eq_left (le_of_not_ge h), mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
  linarith

private theorem rootProbability_toReal {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (physicalInterfaceRootProbability U β hn φ hφ I).toReal =
      physicalInterfaceRootProbabilityReal U β hn φ hφ I := by
  unfold physicalInterfaceRootProbability physicalInterfaceRootProbabilityReal
  exact ENNReal.toReal_div _ _

/-- **`eq:interface-height-cutoff-tv`** (eq. (6.31) [`eq:interface-height-cutoff-tv`]): the band and infinite-height
rooted height laws are within `C min 1 (N₀ / M)` in event total variation, uniformly on every
compact positive slope range. The proof follows the source (the proof of Proposition 6.19 [`prop:physical-interface-law`]): the rooted atoms
are compared by the band reweighting (`physicalInterface_band_reweighting`) and the area
moment (`physicalInterface_energyMoment`), packaged as `physicalInterface_heightCutoffTV`, and
the height laws are projections of the atom laws
(`interfaceHeightCutoffTV_of_rootedAtomBound`). -/
theorem interfaceHeightCutoffTV_proof : InterfaceHeightCutoffTVStatement := by
  refine interfaceHeightCutoffTV_of_rootedAtomBound ?_
  intro C₀ U
  obtain ⟨β₀, h⟩ := physicalInterface_heightCutoffTV U
  refine ⟨β₀, fun s hs => ?_⟩
  obtain ⟨C, hC, hb⟩ := h s hs
  refine ⟨C, hC, fun {n Θ₁ Θ₂} hn φ hφ β hβ h1 h2 M => ?_⟩
  have := hb hn φ hφ β hβ h1 h2 M
  unfold physicalInterfaceRootBandTV at this
  simpa only [rootProbability_toReal] using this

/-- The actual-law interface height limit with the cutoff comparison supplied by
`interfaceHeightCutoffTV_proof` (eq. (6.31) [`eq:interface-height-cutoff-tv`]). -/
theorem interface_gff_limits_of_statements_without_cutoff
    (hRg : InterfaceCoefficientRgApplicationStatement interfaceJointLawFamily)
    (hTails : InterfaceDisplacementTailStatement)
    (hReconstruction : InterfaceReconstructionAfterDisplacementsStatement)
    (hTransfer : InterfacePhysicalHeightTransferStatement)
    (hParity : TiltedIsing.Impl.Dimers.HoneycombTorusParitySignInput)
    (hBulk : TiltedIsing.Impl.Dimers.WeightedBulkLocalStatisticsInput)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∀ M : ℕ+ → ℕ,
        Filter.Tendsto (fun n : ℕ+ ↦ (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) Filter.atTop Filter.atTop →
        ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
          ConvergesLocally
            (fun n ↦ TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n)) μ ∧
          (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
            (μ : Measure (ℤ × ℤ → ℤ))) ∧
          ∃ s : ℝ, 0 < s ∧
            ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
              TiltedIsing.HasGFFScalingLimit μ s L :=
  interface_gff_limits_of_rgApplication hRg hTails hReconstruction
    interfaceHeightCutoffTV_proof hTransfer hParity hBulk θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

end TiltedIsing.Impl.Transfer
end
