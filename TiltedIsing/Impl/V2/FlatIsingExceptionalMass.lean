-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Impl.Erasure.StepsCount
public import TiltedIsing.Impl.Ising.FiberMarginal
public import TiltedIsing.Impl.Ising.JointCutoffJointWindow
public import TiltedIsing.Impl.Ising.MultipleSurfacesCutoffTV
public import TiltedIsing.Impl.Lozenge.TorusBounds
import TiltedIsing.Impl.Ising.ClusterExpansionTheorem
import TiltedIsing.Impl.Ising.JointCutoffMixtureLaw
import TiltedIsing.Impl.Ising.JointCutoffPartitionRatio
import TiltedIsing.Impl.Ising.JointCutoffRemoveMultipleSurfacesFinal
import TiltedIsing.Impl.Ising.JointCutoffWindowMargin
import TiltedIsing.Impl.V2.FlatIsingOuterSheets
import all TiltedIsing.Impl.Transfer.IsingTheoremConditionalConditionedWeights
import all TiltedIsing.Impl.Transfer.IsingTheoremConditionalNormalizationAssembly
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalProvidedNormalization
import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness

namespace TiltedIsing.V2

open MeasureTheory Filter Topology
open TiltedIsing.Impl.ClusterExpansion TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

/-- A shift fitting between two outer shifts at distance `d` fits the inner band. -/
private theorem fitsBand_of_shift_margin {n a b : ℕ+} {I : PhysicalInterfaceRoot n a b}
    {L d : ℕ} {k : ℤ}
    (hlo : InterfaceFitsBand n a b I.1.1 (L + d) (k - d))
    (hhi : InterfaceFitsBand n a b I.1.1 (L + d) (k + d)) :
    InterfaceFitsBand n a b I.1.1 L k := by
  constructor
  · intro x hx
    have h := hhi.1 x hx
    push_cast at h
    linarith
  · intro x hx
    have h := hlo.2 x hx
    push_cast at h
    linarith

/-- At most `2 * d` placements in the outer band fail the inner band condition. -/
private theorem exceptionalShift_card_le {n a b : ℕ+} (I : PhysicalInterfaceRoot n a b)
    (L d : ℕ) :
    (Finset.univ.filter (fun k : PhysicalInterfaceBandShifts I (L + d) ↦
      ¬ InterfaceFitsBand n a b I.1.1 L k.1)).card ≤ 2 * d := by
  obtain ⟨lo, hi, hinterval⟩ := physicalInterfaceBandShifts_isInterval I (L + d)
  let shell := (Finset.Icc lo hi).filter (fun k ↦ min (k - lo) (hi - k) < (d : ℤ))
  have hmem (k : PhysicalInterfaceBandShifts I (L + d))
      (hk : ¬ InterfaceFitsBand n a b I.1.1 L k.1) : k.1 ∈ shell := by
    obtain ⟨hl, hu⟩ := (hinterval _).mp k.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, ?_⟩
    by_contra! hm
    obtain ⟨hmlo, hmhi⟩ := le_min_iff.mp hm
    exact hk (fitsBand_of_shift_margin ((hinterval _).mpr ⟨by omega, by omega⟩)
      ((hinterval _).mpr ⟨by omega, by omega⟩))
  let f (k : ↥(Finset.univ.filter (fun k : PhysicalInterfaceBandShifts I (L + d) ↦
      ¬ InterfaceFitsBand n a b I.1.1 L k.1))) : ↥shell :=
    ⟨k.1.1, hmem k.1 (Finset.mem_filter.mp k.2).2⟩
  have hf : Function.Injective f := by
    intro k k' h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun j : ↥shell ↦ j.1) h
  simpa only [Fintype.card_coe] using
    (Fintype.card_le_of_injective f hf).trans (by
      simpa only [Fintype.card_coe] using jointWindow_exceptionalTranslates_card_le lo hi d)

/-- Summing the pointwise cutoff error at an arbitrary positive cutoff. -/
private theorem outerPartition_error_le (β Cw Ca : ℝ) (n a b B : ℕ+)
    (hCw : 0 ≤ Cw)
    (hArea : Summable (fun I : PhysicalInterfaceRoot n a b ↦ isingRootedUnperturbedAreaWeight β I))
    (hMoment : (∑' I : PhysicalInterfaceRoot n a b, isingRootedUnperturbedAreaWeight β I) ≤
      Ca * (torusArea n a b + 1) * ∑' I : PhysicalInterfaceRoot n a b,
        isingRootedUnperturbedWeight β I)
    (hWeight : ∀ I : PhysicalInterfaceRoot n a b,
      |isingRootedOneSheetCutoffWeight β n a b B I - isingRootedInfiniteHeightWeight β I| ≤
        (Cw / (B : ℕ)) * isingRootedUnperturbedAreaWeight β I) :
    |(∑' I, isingRootedOneSheetCutoffWeight β n a b B I) -
      (∑' I : PhysicalInterfaceRoot n a b, isingRootedInfiniteHeightWeight β I)| ≤
      Cw * Ca * (torusArea n a b + 1) / (B : ℕ) *
        ∑' I : PhysicalInterfaceRoot n a b, isingRootedUnperturbedWeight β I := by
  have hmajor := hArea.mul_left (Cw / (B : ℕ))
  have herr := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hWeight hmajor
  have hdiff : Summable (fun I : PhysicalInterfaceRoot n a b ↦
      isingRootedOneSheetCutoffWeight β n a b B I - isingRootedInfiniteHeightWeight β I) :=
    summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using herr)
  have hcut := oneSheetCutoffWeight_summable β n a b B
  have hinf : Summable (fun I : PhysicalInterfaceRoot n a b ↦
      isingRootedInfiniteHeightWeight β I) := (hcut.sub hdiff).congr fun _ ↦ by ring
  rw [← hcut.tsum_sub hinf]
  calc
    _ ≤ ∑' I, |isingRootedOneSheetCutoffWeight β n a b B I -
        isingRootedInfiniteHeightWeight β I| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff.norm
    _ ≤ ∑' I, (Cw / (B : ℕ)) * isingRootedUnperturbedAreaWeight β I :=
      herr.tsum_le_tsum hWeight hmajor
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hMoment (div_nonneg hCw (by positivity))).trans_eq (by ring)

/-- An event of placed erasures containing at most `m` shifts per root has one-sheet
probability at most `m * Z₀ / (2 * B * W_B)`. -/
private theorem oneSheetErasureEventMass_le (β : ℝ) (n a b B : ℕ+)
    (E : Set (ErasureInterface n a b B)) (m : ℕ)
    (hcount : ∀ J : PhysicalInterfaceRoot n a b,
      (Finset.univ.filter (fun k : PhysicalInterfaceBandShifts J B ↦
        physicalBandErasureInterface (physicalInterfaceBandOfShift J k) ∈ E)).card ≤ m)
    (hsum : Summable (fun J : PhysicalInterfaceRoot n a b ↦ isingRootedUnperturbedWeight β J)) :
    (∑' I : ErasureInterface n a b B,
      E.indicator (fun J ↦ isingErasureInterfaceBoltzmann β J *
        isingErasureFiberMass β n a b B J) I) / isingErasureTotalMass β n a b B ≤
      m * (∑' J : PhysicalInterfaceRoot n a b, isingRootedUnperturbedWeight β J) /
        (2 * (B : ℕ) * ∑' J, isingRootedOneSheetCutoffWeight β n a b B J) := by
  let Zc := closedContourPartitionFunction n a b B β
  let g := Real.exp (-β * (torusArea n a b : ℝ))
  let w (J : PhysicalInterfaceRoot n a b) := isingRootedUnperturbedWeight β J
  let W := ∑' J, isingRootedOneSheetCutoffWeight β n a b B J
  let f := E.indicator (fun J ↦ isingErasureInterfaceBoltzmann β J *
    isingErasureFiberMass β n a b B J)
  have hg : 0 < g := Real.exp_pos _
  have hZc : 0 < Zc := closedContourPartitionFunction_pos β n a b B
  have hW : 0 < W := isingRootedOneSheetCutoffWeight_sum_pos β n a b B
  have hB : 0 < ((B : ℕ) : ℝ) := by exact_mod_cast B.pos
  have hw (J : PhysicalInterfaceRoot n a b) : 0 ≤ w J := (Real.exp_pos _).le
  have hpoint (J : PhysicalInterfaceRoot n a b) (k : PhysicalInterfaceBandShifts J B) :
      isingErasureInterfaceBoltzmann β (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) *
        isingErasureFiberMass β n a b B (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) ≤
      g * Zc * w J := by
    have heq : Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) = g * w J := by
      dsimp [g, w, isingRootedUnperturbedWeight]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [isingErasureInterfaceBoltzmann_band, heq]
    calc
      _ ≤ (g * w J) * Zc := mul_le_mul_of_nonneg_left
        (isingErasureFiberMass_le β n a b B _) (mul_nonneg hg.le (hw J))
      _ = _ := by ring
  have hroot (J : PhysicalInterfaceRoot n a b) :
      ∑ k : PhysicalInterfaceBandShifts J B, f (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) ≤
        (g * Zc * m) * w J := by
    rw [show (∑ k : PhysicalInterfaceBandShifts J B,
        f (physicalBandErasureInterface (physicalInterfaceBandOfShift J k))) =
        ∑ k ∈ Finset.univ.filter (fun k : PhysicalInterfaceBandShifts J B ↦
          physicalBandErasureInterface (physicalInterfaceBandOfShift J k) ∈ E),
          isingErasureInterfaceBoltzmann β (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) *
            isingErasureFiberMass β n a b B
              (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) by
        rw [Finset.sum_filter]
        rfl]
    calc
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : PhysicalInterfaceBandShifts J B ↦
          physicalBandErasureInterface (physicalInterfaceBandOfShift J k) ∈ E), g * Zc * w J :=
        Finset.sum_le_sum (fun k _ ↦ hpoint J k)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        calc
          _ ≤ (m : ℝ) * (g * Zc * w J) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcount J)
              (mul_nonneg (mul_nonneg hg.le hZc.le) (hw J))
          _ = _ := by ring
  have hmajor := hsum.mul_left (g * Zc * (m : ℝ))
  have hminor := Summable.of_nonneg_of_le
    (fun J ↦ Finset.sum_nonneg (fun k _ ↦ Set.indicator_nonneg
      (fun I _ ↦ mul_nonneg (isingErasureInterfaceBoltzmann_pos β I).le
        (isingErasureFiberMass_pos β n a b B I).le) _))
    hroot hmajor
  change (∑' I, f I) / isingErasureTotalMass β n a b B ≤ _
  rw [tsum_erasureInterface_eq_roots, isingErasureTotalMass_eq]
  change _ / (isingRootedMixtureScale β n a b B * W) ≤ _
  calc
    _ ≤ ((g * Zc * (m : ℝ)) * ∑' J, w J) / (isingRootedMixtureScale β n a b B * W) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg (isingRootedMixtureScale_pos β n a b B).le hW.le)
      rw [← tsum_mul_left]
      exact hminor.tsum_le_tsum hroot hmajor
    _ = _ := by
      change (g * Zc * (m : ℝ) * ∑' J, w J) / (2 * (B : ℕ) * Zc * g * W) =
        (m : ℝ) * (∑' J, w J) / (2 * (B : ℕ) * W)
      field_simp [hg.ne', hZc.ne', hB.ne', hW.ne']

/-- Regroup the finite one-sheet Boltzmann sum by the placed erased interface. -/
private theorem oneSheetErasureEventWeight_eq (β : ℝ) (n a b B : ℕ+)
    (E : Set (ErasureInterface n a b B)) :
    (∑' σ : IsingOneSheetConfig n a b B,
      E.indicator (fun _ ↦ Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ)))
        (erasureInterfaceOfConfig n a b B σ.1)) =
    ∑' I : ErasureInterface n a b B, E.indicator (fun J ↦
      isingErasureInterfaceBoltzmann β J * isingErasureFiberMass β n a b B J) I := by
  have : Finite (ErasureCylinderConfig n a b B) :=
    Set.finite_coe_iff.mp (TiltedIsing.tiltedConfigs_finite n a b B)
  have := isingErasureInterface_finite n a b (B : ℕ)
  have (I : ErasureInterface n a b B) : Finite (OneSheetErasureFiber n a b B I) :=
    Finite.of_injective (fun σ ↦ σ.1) Subtype.val_injective
  let e := isingOneSheetConfigEquiv n a b (B : ℕ)
  let w (σ : IsingOneSheetConfig n a b B) :=
    E.indicator (fun _ ↦ Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ)))
      (erasureInterfaceOfConfig n a b B σ.1)
  change (∑' σ, w σ) = _
  rw [← e.symm.tsum_eq w,
    Summable.tsum_sigma' (fun _ ↦ Summable.of_finite) Summable.of_finite]
  apply tsum_congr
  intro I
  have hpoint (σ : OneSheetErasureFiber n a b B I) :
      w (e.symm ⟨I, σ⟩) =
        E.indicator (fun _ ↦ Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ))) I := by
    change E.indicator _ (erasureInterfaceOfConfig n a b B σ.1) = _
    rw [σ.2.1]
    rfl
  simp_rw [hpoint]
  by_cases hI : I ∈ E
  · simp only [Set.indicator_of_mem hI, isingErasureFiberMass_eq, isingErasureInterfaceBoltzmann]
    let : Fintype (OneSheetErasureFiber n a b B I) := Fintype.ofFinite _
    rw [tsum_fintype, oneSheetErasurePartitionFunction, Finset.mul_sum]
    apply Finset.sum_congr (by ext; simp) (fun σ _ ↦ ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  · simp [Set.indicator_of_notMem hI]

/-- The full Gibbs probability of a placed one-sheet event is bounded by its conditional
one-sheet probability. -/
private theorem outerOneSheetErasureEventProbability_le (β : ℝ) (n a b B : ℕ+)
    (E : Set (ErasureInterface n a b B)) :
    (isingFiniteCylinderConfigGibbsLaw β n a b B).real
      {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n a b B σ = 1 ∧
        erasureInterfaceOfConfig n a b B σ ∈ E} ≤
    (∑' I : ErasureInterface n a b B, E.indicator (fun J ↦
      isingErasureInterfaceBoltzmann β J * isingErasureFiberMass β n a b B J) I) /
      isingErasureTotalMass β n a b B := by
  let α := ErasureCylinderConfig n a b B
  have : Finite α := Set.finite_coe_iff.mp (TiltedIsing.tiltedConfigs_finite n a b B)
  let P : Set α := {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n a b B σ = 1}
  let A : Set α := {σ | erasureInterfaceOfConfig n a b B σ ∈ E}
  let w (σ : α) := Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))
  have hw (σ : α) : 0 ≤ w σ := (Real.exp_pos _).le
  have hμ : isingFiniteCylinderConfigGibbsLaw β n a b B = isingLawOfWeights w id := by
    unfold isingFiniteCylinderConfigGibbsLaw
    exact isingLawOfWeights_exp_energy (fun σ : α ↦ (TiltedIsing.isingEnergy n σ.1 : ℝ)) id β
  change (isingFiniteCylinderConfigGibbsLaw β n a b B).real (P ∩ A) ≤ _
  rw [hμ, isingLawOfWeights_real_apply w id _ (Set.toFinite _).measurableSet hw Summable.of_finite]
  have hnum : (∑' σ : α, (id ⁻¹' (P ∩ A)).indicator w σ) =
      ∑' σ : P, E.indicator (fun _ ↦ w σ.1) (erasureInterfaceOfConfig n a b B σ.1) := by
    rw [show (id ⁻¹' (P ∩ A)).indicator w = P.indicator (A.indicator w) by
      ext σ; by_cases hP : σ ∈ P <;> by_cases hA : σ ∈ A <;> simp [Set.indicator, hP, hA]]
    rw [← tsum_subtype]
    apply tsum_congr
    intro σ
    rfl
  have hden : (∑' σ : α, P.indicator w σ) = isingErasureTotalMass β n a b B := by
    rw [← tsum_subtype]
    simpa only [Set.indicator_univ, isingErasureTotalMass] using
      oneSheetErasureEventWeight_eq β n a b B Set.univ
  rw [hnum, oneSheetErasureEventWeight_eq β n a b B E]
  apply div_le_div_of_nonneg_left
  · exact tsum_nonneg (fun I ↦ Set.indicator_nonneg
      (fun J _ ↦ mul_nonneg (isingErasureInterfaceBoltzmann_pos β J).le
        (isingErasureFiberMass_pos β n a b B J).le) I)
  · exact isingErasureTotalMass_pos β n a b B
  · rw [← hden]
    exact Summable.tsum_le_tsum
      (fun σ ↦ by by_cases hσ : σ ∈ P <;> simp [Set.indicator, hσ, hw σ])
      Summable.of_finite Summable.of_finite

/-- Decompose the outer exceptional mass into the multiple-sheet event and the placements
of a one-sheet erasure that miss the inner band. -/
private theorem outerExceptionalMass_le (β : ℝ) (n a b L : ℕ+) (d : ℕ)
    (hsum : Summable (fun J : PhysicalInterfaceRoot n a b ↦ isingRootedUnperturbedWeight β J)) :
    let B : ℕ+ := ⟨(L : ℕ) + d, Nat.add_pos_left L.pos d⟩
    let μ := isingFiniteCylinderConfigGibbsLaw β n a b B
    μ.real {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n a b B σ ≠ 1 ∨
      (erasureInterfaceOfConfig n a b B σ).1.1 ∉ TiltedIsing.tiltedConfigs n a b L} ≤
      μ.real {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n a b B σ ≠ 1} +
      (d : ℝ) * (∑' J : PhysicalInterfaceRoot n a b, isingRootedUnperturbedWeight β J) /
        ((B : ℕ) * ∑' J, isingRootedOneSheetCutoffWeight β n a b B J) := by
  dsimp only
  let B : ℕ+ := ⟨(L : ℕ) + d, Nat.add_pos_left L.pos d⟩
  let μ := isingFiniteCylinderConfigGibbsLaw β n a b B
  let E : Set (ErasureInterface n a b B) := {I | I.1.1 ∉ TiltedIsing.tiltedConfigs n a b L}
  let A := {σ : ErasureCylinderConfig n a b B |
    TiltedIsing.Impl.Erasure.endSeparatingCount n a b B σ ≠ 1}
  let F := {σ : ErasureCylinderConfig n a b B |
    TiltedIsing.Impl.Erasure.endSeparatingCount n a b B σ = 1 ∧
      erasureInterfaceOfConfig n a b B σ ∈ E}
  have hcount (J : PhysicalInterfaceRoot n a b) :
      (@Finset.filter (PhysicalInterfaceBandShifts J B)
        (fun k ↦ physicalBandErasureInterface (physicalInterfaceBandOfShift J k) ∈ E)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤ 2 * d := by
    have hfilter : (@Finset.filter (PhysicalInterfaceBandShifts J B)
        (fun k ↦ physicalBandErasureInterface (physicalInterfaceBandOfShift J k) ∈ E)
        (fun _ ↦ Classical.propDecidable _) Finset.univ) =
        Finset.univ.filter (fun k : PhysicalInterfaceBandShifts J B ↦
          ¬ InterfaceFitsBand n a b J.1.1 L k.1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (interfaceVerticalTranslate J.1.1 k.1 ∉ TiltedIsing.tiltedConfigs n a b L) ↔
        ¬ InterfaceFitsBand n a b J.1.1 L k.1
      obtain ⟨N, hN, _⟩ := J.1.2
      exact not_congr (interfaceFitsBand_iff_translate_mem n a b N L J.1.1 hN k.1).symm
    rw [hfilter]
    exact exceptionalShift_card_le J (L : ℕ) d
  have hsplit : {σ : ErasureCylinderConfig n a b B |
      TiltedIsing.Impl.Erasure.endSeparatingCount n a b B σ ≠ 1 ∨
      (erasureInterfaceOfConfig n a b B σ).1.1 ∉ TiltedIsing.tiltedConfigs n a b L} = A ∪ F := by
    ext σ
    by_cases h : TiltedIsing.Impl.Erasure.endSeparatingCount n a b B σ = 1 <;> simp [A, F, E, h]
  change μ.real _ ≤ μ.real A + _
  rw [hsplit]
  refine (measureReal_union_le A F).trans (add_le_add_right ?_ _)
  refine (outerOneSheetErasureEventProbability_le β n a b B E).trans
    ((oneSheetErasureEventMass_le β n a b B E (2 * d) hcount hsum).trans_eq ?_)
  let W := ∑' J, isingRootedOneSheetCutoffWeight β n a b B J
  let Z₀ := ∑' J : PhysicalInterfaceRoot n a b, isingRootedUnperturbedWeight β J
  change ((↑(2 * d : ℕ) : ℝ) * Z₀) / (2 * (B : ℕ) * W) = (d : ℝ) * Z₀ / ((B : ℕ) * W)
  push_cast
  rw [mul_assoc, mul_assoc]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-- The finite cutoff error and the unperturbed-to-infinite partition ratio, with constants
uniform in the cutoff and in the windings in the given slope bound. -/
private theorem outerPartitionBounds (s : ℝ) (hs : 0 ≤ s) :
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
      ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ β, 0 ≤ δ β) ∧
        ∀ β : ℝ, β₀ ≤ β → ∀ (n a b : ℕ+), 3 ≤ (n : ℕ) →
          ((a : ℕ) : ℝ) / (n : ℕ) ≤ s → ((b : ℕ) : ℝ) / (n : ℕ) ≤ s →
          let Z₀ := ∑' J : PhysicalInterfaceRoot n a b, isingRootedUnperturbedWeight β J
          let Z := ∑' J : PhysicalInterfaceRoot n a b, isingRootedInfiniteHeightWeight β J
          Summable (fun J : PhysicalInterfaceRoot n a b ↦ isingRootedUnperturbedWeight β J) ∧
          Z₀ ≤ Real.exp (δ β * torusArea n a b) * Z ∧
          ∀ B : ℕ+, |(∑' J, isingRootedOneSheetCutoffWeight β n a b B J) - Z| ≤
            C * (torusArea n a b + 1) * Z₀ / (B : ℕ) := by
  obtain ⟨Cw, bw, hCw, hbw, hw⟩ := eq_ising_cutoff_weight_error rootedPolymerConvergenceInput s hs
  obtain ⟨Ca, ba, hCa, ha⟩ := isingUnperturbedEnergyMoment_proved
  obtain ⟨bs, _, hsum⟩ := physicalInterfaceRoot_unperturbed_summable
  obtain ⟨δ, bz, _, hδ, hδnonneg, hz⟩ :=
    isingRootPartition_le_exp_mul_infinite_of_matchingFiber
      isingUnperturbedMatchingFiberBudgetIdentity_proved rootedPolymerConvergenceInput
  refine ⟨Cw * (Ca + 1), max bw (max ba (max (bs + 1) bz)), by positivity,
    hbw.trans_le (le_max_left _ _), δ, hδ, hδnonneg, ?_⟩
  intro β hβ n a b hn haSlope hbSlope
  simp only [max_le_iff] at hβ
  obtain ⟨hβw, hβa, hβs, hβz⟩ := hβ
  obtain ⟨hbase, hratio⟩ := hz β hβz n a b hn
  refine ⟨hbase, hratio, ?_⟩
  intro B
  let φ := physicalRootGammaMatching n a b
  have hφ := physicalRootGammaMatching_mem n a b
  have hArea := unperturbedAreaWeight_summable β (hsum (β - 1) (by linarith) :
    Summable (fun J : PhysicalInterfaceRoot n a b ↦ isingRootedUnperturbedWeight (β - 1) J))
  have hMoment := isingUnperturbedAreaWeight_tsum_le_of_energyMoment hn φ hφ β Ca
    hCa.le hbase hArea (ha hn φ hφ β hβa)
  have hWeight (J : PhysicalInterfaceRoot n a b) :
      |isingRootedOneSheetCutoffWeight β n a b B J - isingRootedInfiniteHeightWeight β J| ≤
        (Cw / (B : ℕ)) * isingRootedUnperturbedAreaWeight β J := by
    refine (hw β hβw n a b haSlope hbSlope B J).trans_eq ?_
    unfold isingRootedUnperturbedAreaWeight isingRootedUnperturbedWeight
    ring
  refine (outerPartition_error_le β Cw (Ca + 1) n a b B hCw.le hArea hMoment hWeight).trans_eq ?_
  ring

/-- At exponential outer height, the excess over the multiple-sheet probability is at
most twice the band gap times the exponential tail, eventually in the transverse size. -/
private theorem outerExceptionalMass_eventually_le (s : ℝ) (hs : 0 ≤ s) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (a b L : ℕ+ → ℕ+) (d : ℕ+ → ℕ),
        (∀ᶠ n : ℕ+ in atTop, ((a n : ℕ) : ℝ) / (n : ℕ) ≤ s ∧
          ((b n : ℕ) : ℝ) / (n : ℕ) ≤ s) →
        let B (n : ℕ+) : ℕ+ := ⟨(L n : ℕ) + d n, Nat.add_pos_left (L n).pos _⟩
        (∀ᶠ n : ℕ+ in atTop, Real.exp (((n : ℕ) : ℝ) ^ 2) ≤ (B n : ℕ)) →
        ∀ᶠ n : ℕ+ in atTop,
          let μ := isingFiniteCylinderConfigGibbsLaw β n (a n) (b n) (B n)
          μ.real {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n (a n) (b n) (B n) σ ≠ 1 ∨
            (erasureInterfaceOfConfig n (a n) (b n) (B n) σ).1.1 ∉
              TiltedIsing.tiltedConfigs n (a n) (b n) (L n)} ≤
            μ.real {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n (a n) (b n) (B n) σ ≠ 1} +
            2 * (d n : ℝ) * Real.exp (-((((n : ℕ) : ℝ) ^ 2) / 2)) := by
  obtain ⟨C, bw, hC, hbw, δ, hδ, hδnonneg, hpartition⟩ := outerPartitionBounds s hs
  let κ := 1 + 2 * s
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hδsmall := ((by simpa using hδ.mul_const κ :
    Tendsto (fun β ↦ δ β * κ) atTop (𝓝 0))).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨bd, hd⟩ := eventually_atTop.mp hδsmall
  refine ⟨max bw bd, hbw.trans_le (le_max_left _ _), ?_⟩
  intro β hβ a b L d hslopes B hheight
  simp only [max_le_iff] at hβ
  obtain ⟨hβw, hβd⟩ := hβ
  let Q (n : ℕ+) : ℝ := ((n : ℕ) : ℝ) ^ 2
  have hQ : Tendsto Q atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop)
  let r (n : ℕ+) := Q n / 2 * Real.exp (-(Q n / 2))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (hQ.atTop_div_const (by norm_num))
  have hrelative : Tendsto (fun n ↦ (2 * C * (κ + 1)) * r n) atTop (𝓝 0) := by
    simpa using hr.const_mul (2 * C * (κ + 1))
  have hrelativeSmall := hrelative.eventually (eventually_le_nhds
    (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hslopes, hheight, hrelativeSmall,
    eventually_atTop.2 ⟨(3 : ℕ+), fun _ hn ↦ hn⟩] with n hsl hB hsmall hn
  let A : ℝ := torusArea n (a n) (b n)
  let Z₀ := ∑' J : PhysicalInterfaceRoot n (a n) (b n), isingRootedUnperturbedWeight β J
  let Z := ∑' J : PhysicalInterfaceRoot n (a n) (b n), isingRootedInfiniteHeightWeight β J
  let W := ∑' J, isingRootedOneSheetCutoffWeight β n (a n) (b n) (B n) J
  have hW : 0 < W := isingRootedOneSheetCutoffWeight_sum_pos β n (a n) (b n) (B n)
  have hZ : 0 ≤ Z := tsum_nonneg (fun _ ↦ (Real.exp_pos _).le)
  have hnpos : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hn1 : 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hQ1 : 1 ≤ Q n := by dsimp [Q]; nlinarith
  have hA : A ≤ κ * Q n := by
    obtain ⟨ha, hb⟩ := hsl
    have ha' := (div_le_iff₀ hnpos).mp ha
    have hb' := (div_le_iff₀ hnpos).mp hb
    change _ ≤ s * ((n : ℕ) : ℝ) at ha' hb'
    dsimp [A, torusArea, κ, Q]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha' hb') hnpos.le]
  have hE : δ β * A ≤ Q n / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hA (hδnonneg β),
      mul_le_mul_of_nonneg_right (hd β hβd) (show 0 ≤ Q n from sq_nonneg _)]
  have hInv : Real.exp (δ β * A) / (B n : ℕ) ≤ Real.exp (-(Q n / 2)) := by
    calc
      _ ≤ Real.exp (Q n / 2) / Real.exp (Q n) :=
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hE) (by positivity)).trans
          (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hB)
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  obtain ⟨hbase, hratio, herror⟩ := hpartition β hβw n (a n) (b n) hn hsl.1 hsl.2
  change Z₀ ≤ Real.exp (δ β * A) * Z at hratio
  have herror' : |W - Z| ≤ C * (A + 1) * Z₀ / (B n : ℕ) := herror (B n)
  have herrorHalf : |W - Z| ≤ Z / 2 := by
    have hfactor : C * (A + 1) * (Real.exp (δ β * A) / (B n : ℕ)) ≤ 1 / 2 := by
      calc
        _ ≤ C * ((κ + 1) * Q n) * Real.exp (-(Q n / 2)) := by
          have hA1 : A + 1 ≤ (κ + 1) * Q n := by linarith
          gcongr
        _ = 2 * C * (κ + 1) * r n := by dsimp [r]; ring
        _ ≤ _ := hsmall
    calc
      _ ≤ C * (A + 1) * Z₀ / (B n : ℕ) := herror'
      _ ≤ C * (A + 1) * (Real.exp (δ β * A) * Z) / (B n : ℕ) := by
        have hA0 : 0 ≤ A := by dsimp [A]; positivity
        gcongr
      _ = (C * (A + 1) * (Real.exp (δ β * A) / (B n : ℕ))) * Z := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hfactor hZ]
  have hratio' : Z₀ ≤ Real.exp (δ β * A) * (2 * W) := by
    refine hratio.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    linarith [(abs_le.mp herrorHalf).1]
  have hshell : (d n : ℝ) * Z₀ / ((B n : ℕ) * W) ≤ 2 * (d n : ℝ) * Real.exp (-(Q n / 2)) := by
    calc
      _ ≤ (d n : ℝ) * (Real.exp (δ β * A) * (2 * W)) / ((B n : ℕ) * W) := by gcongr
      _ = (2 * (d n : ℝ)) * (Real.exp (δ β * A) / (B n : ℕ)) := by
        have hBpos : 0 < ((B n : ℕ) : ℝ) := by exact_mod_cast (B n).pos
        field_simp [hW.ne', hBpos.ne']
      _ ≤ _ := by gcongr
  apply (outerExceptionalMass_le β n (a n) (b n) (L n) (d n) hbase).trans
  exact add_le_add le_rfl hshell

/-- Exceptional mass at the flat-walls bridge heights with literal fundamental-square
representatives. -/
private theorem flatWallsOuterExceptionalMass_tendsto
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
          let H (n : ℕ+) : ℕ := 2 * ((Θ n).1 + (Θ n).2 : ℕ) + 2
          let B (n : ℕ+) := multipleSurfacesCutoff n + H n
          let L (n : ℕ+) := multipleSurfacesCutoff n - H n
          Tendsto (fun n ↦ (isingFiniteCylinderConfigGibbsLaw β n (Θ n).1 (Θ n).2 (B n)).real
            {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n (Θ n).1 (Θ n).2 (B n) σ ≠ 1 ∨
              (erasureInterfaceOfConfig n (Θ n).1 (Θ n).2 (B n) σ).1.1 ∉
                TiltedIsing.tiltedConfigs n (Θ n).1 (Θ n).2 (L n)}) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, _, hC, hslopes⟩ := compactPositiveSlopes_bounds K hK
  have hlower : ∃ c' : ℝ, 0 < c' ∧ ∀ p ∈ K, c' ≤ p.2 := by
    by_cases hne : K.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hK.1.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨p.2, (hK.2 p hp).2, fun q hq ↦ hmin hq⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨c', hc', hlower'⟩ := hlower
  let s := C + 1
  let S := Set.Icc (c / 2) s ×ˢ Set.Icc (c' / 2) s
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hS : IsCompactPositiveSlopeSet S := by
    refine ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩
    intro p hp
    exact ⟨(half_pos hc).trans_le hp.1.1, (half_pos hc').trans_le hp.2.1⟩
  obtain ⟨Cp, bp, _, hbp, hp⟩ := flatIsingOuterNotOneSheetProbability_le S hS
  obtain ⟨bw, hbw, hbound⟩ := outerExceptionalMass_eventually_le s hs
  refine ⟨max bp bw, hbp.trans_le (le_max_left _ _), ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ H B L
  let Q (n : ℕ+) : ℝ := ((n : ℕ) : ℝ) ^ 2
  let a (n : ℕ+) := (Θ n).1
  let b (n : ℕ+) := (Θ n).2
  let L' (n : ℕ+) : ℕ+ := ⟨max (L n) 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  let d (n : ℕ+) := 2 * H n
  let B' (n : ℕ+) : ℕ+ := ⟨(L' n : ℕ) + d n, Nat.add_pos_left (L' n).pos _⟩
  obtain ⟨hθ₁, hθ₁', hθ₂'⟩ := hslopes (θ₁, θ₂) hθ
  have hwinding : ∀ᶠ n : ℕ+ in atTop, multipleSurfacesSlope n (a n) (b n) ∈ S := by
    exact ((hΘ.1.eventually (eventually_ge_nhds (show c / 2 < θ₁ by linarith))).and
      (hΘ.1.eventually (eventually_le_nhds (show θ₁ < s by dsimp [s]; linarith)))).and
      ((hΘ.2.eventually (eventually_ge_nhds (show c' / 2 < θ₂ by linarith [hlower' (θ₁, θ₂) hθ]))).and
      (hΘ.2.eventually (eventually_le_nhds (show θ₂ < s by dsimp [s]; linarith))))
  have hsl : ∀ᶠ n : ℕ+ in atTop, ((a n : ℕ) : ℝ) / (n : ℕ) ≤ s ∧
      ((b n : ℕ) : ℝ) / (n : ℕ) ≤ s :=
    hwinding.mono fun _ h ↦ ⟨h.1.2, h.2.2⟩
  have hnLarge := (tendsto_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    tendsto_PNat_val_atTop_atTop)) (4 * s + 3)
  have hgeo : ∀ᶠ n : ℕ+ in atTop, (L' n : ℕ) = L n ∧ (B' n : ℕ) = B n ∧
      Real.exp (Q n) ≤ (B' n : ℕ) ∧ (H n : ℝ) ≤ Q n := by
    filter_upwards [hsl, hnLarge] with n hnSlope hnLarge'
    have hnpos : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have ha := (div_le_iff₀ hnpos).mp hnSlope.1
    have hb := (div_le_iff₀ hnpos).mp hnSlope.2
    change 4 * s + 3 ≤ ((n : ℕ) : ℝ) at hnLarge'
    have hHQ : (H n : ℝ) ≤ Q n := by
      change ((2 * ((a n : ℕ) + (b n : ℕ)) + 2 : ℕ) : ℝ) ≤ _
      push_cast
      dsimp [Q]
      nlinarith [mul_le_mul_of_nonneg_right hnLarge' hnpos.le]
    have hExp := Real.add_one_le_exp (Q n)
    have hM : Real.exp (Q n) ≤ (multipleSurfacesCutoff n : ℝ) := Nat.le_ceil _
    have hHM : H n < multipleSurfacesCutoff n := by
      exact_mod_cast (show (H n : ℝ) < (multipleSurfacesCutoff n : ℝ) by linarith)
    have hL : (L' n : ℕ) = L n := max_eq_left (by dsimp [L]; omega)
    have hB : (B' n : ℕ) = B n := by
      change (L' n : ℕ) + 2 * H n = _
      rw [hL]
      dsimp [L, B]
      omega
    refine ⟨hL, hB, ?_, hHQ⟩
    rw [hB]
    dsimp [B]
    push_cast
    linarith [show 0 ≤ (H n : ℝ) by positivity]
  have hex := hbound β ((le_max_right _ _).trans hβ) a b L' d hsl
    (hgeo.mono fun _ h ↦ h.2.2.1)
  have hQ : Tendsto Q atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop)
  have hpLimit : Tendsto (fun n ↦ Cp * Real.exp (-Q n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hQ).const_mul Cp
  have htail : Tendsto (fun n ↦ 4 * Q n * Real.exp (-(Q n / 2))) atTop (𝓝 0) := by
    convert (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hQ.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul 8) using 1
    · ext n
      simp only [Function.comp_apply, pow_one]
      ring
    · simp
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ measureReal_nonneg)) ?_
    (by simpa using hpLimit.add htail)
  filter_upwards [hex, hgeo, hwinding] with n he hg hslope
  let mass (lower upper : ℕ) :=
    (isingFiniteCylinderConfigGibbsLaw β n (a n) (b n) upper).real
      {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n (a n) (b n) upper σ ≠ 1 ∨
        (erasureInterfaceOfConfig n (a n) (b n) upper σ).1.1 ∉
          TiltedIsing.tiltedConfigs n (a n) (b n) lower}
  let multi (upper : ℕ) :=
    (isingFiniteCylinderConfigGibbsLaw β n (a n) (b n) upper).real
      {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n (a n) (b n) upper σ ≠ 1}
  change mass (L' n) (B' n) ≤ multi (B' n) + 2 * (d n : ℝ) * Real.exp (-(Q n / 2)) at he
  rw [hg.1, hg.2.1] at he
  have he' : mass (L n) (B n) ≤ multi (B n) + 4 * (H n : ℝ) * Real.exp (-(Q n / 2)) := by
    simpa only [d, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
      using he
  have hp' : multi (B n) ≤ Cp * Real.exp (-Q n) :=
    hp n (a n) (b n) β ((le_max_left _ _).trans hβ) hslope
  exact he'.trans (add_le_add hp' (by gcongr; exact hg.2.2.2))

public section

/-- The outer Gibbs law assigns vanishing mass to configurations with an end-separating
count other than one or whose erased interface lies outside the inner flat-walls band. -/
@[expose] def FlatIsingExceptionalMassStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (_hK : CompactPositiveSlopes K),
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
          let H (n : ℕ+) : ℕ := 2 * ((Θ n).1 + (Θ n).2 : ℕ) + 2
          let B (n : ℕ+) := multipleSurfacesCutoff n + H n
          let L (n : ℕ+) := multipleSurfacesCutoff n - H n
          Tendsto (fun n ↦ (isingFiniteCylinderConfigGibbsLaw β n (Θ n).1 (Θ n).2 (B n)).real
            {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n (Θ n).1 (Θ n).2 (B n) σ ≠ 1 ∨
              (erasureInterfaceOfConfig n (Θ n).1 (Θ n).2 (B n) σ).1.1 ∉
                TiltedIsing.tiltedConfigs n (Θ n).1 (Θ n).2 (L n)}) atTop (𝓝 0)

/-- The flat-walls exceptional mass tends to zero at sufficiently large inverse temperature. -/
theorem flatIsingExceptionalMass : FlatIsingExceptionalMassStatement :=
  flatWallsOuterExceptionalMass_tendsto

end

end TiltedIsing.V2
