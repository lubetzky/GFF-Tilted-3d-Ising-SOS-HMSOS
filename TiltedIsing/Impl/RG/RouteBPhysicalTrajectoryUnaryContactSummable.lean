-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryCutIndex
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryRawCutPriceOne

/-! # Summability over the one-mark cuts of the restored contacts

The restored contact of a local label at a cut is the colour sign times the total mass of the
cut, divided by the outgoing divisor, and vanishes outside field degree two.  The degree-one
raw-cut price (`RouteBKeptRawCutPriceOne`) bounds the total masses of the degree-two cuts. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The contact amplitudes of a one-mark cut are bounded by the divisor and the total variation
at field degree two, and vanish otherwise. -/
theorem marked_contactAmplitude_enorm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℕ} {dirs : Fin f → List (Fin 2)} (t : NativePositionTrim f 1 dirs)
      (c : Fin f → Bool × Bool) (ζ : ℂ) (U : VM f 1) (lab : NativePositionLocalLabel 1),
      ‖nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP c ζ U lab‖ₑ ≤
        if f = 2 then ENNReal.ofReal C * ‖ζ⁻¹‖ₑ * U.variation univ else 0 := by
  classical
  obtain ⟨C, hC⟩ := (Set.finite_range (fun x : (Fin 2 → Bool × Bool) × (Fin 2 → Bool × Bool) =>
    ‖nativePositionQuadraticContactSign x.1 x.2 (fun _ => []) (fun _ => [])‖)).bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro f dirs t c ζ U lab
  by_cases h : f = 2
  · subst h
    rw [if_pos rfl, nativePositionContactAmplitude_marked_plane]
    by_cases ho : ordinaryJetOrder dirs = 0
    · rw [if_pos ho, enorm_mul, enorm_mul]
      have hs : ‖nativePositionQuadraticContactSign c lab (fun _ => []) (fun _ => [])‖ₑ ≤
          ENNReal.ofReal (max C 0) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hC ⟨(c, lab), rfl⟩).trans (le_max_left _ _))
      calc ‖ζ⁻¹‖ₑ * (‖nativePositionQuadraticContactSign c lab (fun _ => []) (fun _ => [])‖ₑ *
            ‖U univ‖ₑ) ≤ ‖ζ⁻¹‖ₑ * (ENNReal.ofReal (max C 0) * U.variation univ) :=
            mul_le_mul' le_rfl (mul_le_mul' hs (VectorMeasure.enorm_measure_le_variation U univ))
        _ = _ := by ring
    · rw [if_neg ho, enorm_zero]; exact zero_le
  · rw [if_neg h]
    refine le_of_eq ?_
    have : nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP c ζ U lab = 0 := by
      unfold nativePositionContactAmplitude
      have hd : ¬ f = nativePositionLocalWordLabels.degree 1 lab := fun e => h (e.trans rfl)
      simp only [dif_neg hd]
    rw [this, enorm_zero]

/-- The restored contact of a local label at a cut is bounded by the divided total variation of
the raw cut at field degree two, and vanishes otherwise. -/
theorem markedContact_enorm_le (C : ℝ)
    (hC : ∀ {f : ℕ} {dirs : Fin f → List (Fin 2)} (t : NativePositionTrim f 1 dirs)
      (c : Fin f → Bool × Bool) (ζ : ℂ) (U : VM f 1) (lab : NativePositionLocalLabel 1),
      ‖nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP c ζ U lab‖ₑ ≤
        if f = 2 then ENNReal.ofReal C * ‖ζ⁻¹‖ₑ * U.variation univ else 0)
    (G : NativePositionShellGeometry) (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (l : NativePositionLocalLabel 1) (p : MarkedSuccessor.Cut) :
    ‖finiteWindowMarkedContactAt G nativePositionTrimGeometryP ζ U col l p‖ₑ ≤
      if (MarkedSuccessor.cut p).degree = 2 then
        ENNReal.ofReal C * (‖ζ⁻¹‖ₑ * (MarkedSuccessor.raw G U col p).variation univ) else 0 := by
  have h := hC ((MarkedSuccessor.cut p).trim (MarkedSuccessor.inputDirs p)
    (nativePositionSourceDegree_le 1)) (MarkedSuccessor.cut p).colors ζ
    (MarkedSuccessor.raw G U col p) l
  unfold finiteWindowMarkedContactAt
  refine h.trans ?_
  split_ifs
  · rw [mul_assoc]
  · exact le_rfl

/-- Under the degree-one raw-cut price, the divided total variations of the degree-two cuts are
summable. -/
theorem markedCuts_degreeTwo_variation_ne_top
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (U : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (hM : 1 ≤ M) (hPrice : RouteBKeptRawCutPriceOne D g j M U) :
    (∑' p : MarkedSuccessor.Cut,
      if (MarkedSuccessor.cut p).degree = 2 then
        ‖(1 + nativeStepRatio D g (j+1))⁻¹‖ₑ *
          (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
            U col p).variation univ else 0) ≠ ⊤ := by
  classical
  set ζ : ℂ := 1 + nativeStepRatio D g (j+1) with hζ
  let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U
  let w (q : routeBCutOfDegree 1 2) : ℝ≥0∞ := ‖ζ⁻¹‖ₑ * (raw q.val).variation univ
  let T (p : MarkedSuccessor.Cut) : ℝ≥0∞ :=
    if (MarkedSuccessor.cut p).degree = 2 then
      ‖ζ⁻¹‖ₑ * (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
        U col p).variation univ else 0
  change (∑' p, T p) ≠ ⊤
  let e : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = 2} ≃ routeBCutOfDegree 1 2 :=
    Equiv.subtypeEquiv markedCutEquiv (fun p => Iff.rfl)
  have hSub : (∑' p : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = 2}, T p.val) =
      ∑' p, T p := by
    refine tsum_subtype_eq_of_support_subset ?_
    intro p hp
    by_contra h
    exact hp (if_neg h)
  have hT (p : {p : MarkedSuccessor.Cut // (MarkedSuccessor.cut p).degree = 2}) :
      T p.val = w (e p) := by
    simp only [T, w, if_pos p.property]
    rw [markedRaw_eq_physicalRaw]
    rfl
  rw [← hSub]
  simp_rw [hT]
  rw [e.tsum_eq w]
  rw [← ENNReal.tsum_fiberwise w (routeBCutFieldLabel col)]
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.mpr fun β _ => ?_
  have h := hPrice (f := 2) (by norm_num) col hM β
  rw [← (routeBCutFibreEquiv col 2 β).tsum_eq (fun p => ((1+nativeStepRatio D g (j+1))⁻¹ ^
    ((routeBPhysicalCutLabel col p.val).1 / 2) • raw p.val).variation univ)] at h
  refine ne_top_of_le_ne_top h (le_of_eq ?_)
  refine tsum_congr fun r => ?_
  have h2 : (routeBPhysicalCutLabel col r.val.val).1 = 2 := r.val.property
  change ‖ζ⁻¹‖ₑ * (raw r.val.val).variation univ = _
  simp only [routeBCutFibreEquiv, Equiv.coe_fn_mk]
  rw [h2]
  simp only [Nat.reduceDiv, pow_one]
  have hv : ((1 + nativeStepRatio D g (j+1))⁻¹ • raw r.val.val).variation =
      ‖(1 + nativeStepRatio D g (j+1))⁻¹‖₊ • (raw r.val.val).variation :=
    VectorMeasure.variation_smul
  refine Eq.trans ?_ (congrArg (fun ν => ν univ) hv).symm
  rw [Measure.coe_nnreal_smul_apply]
  rfl

/-- The restored contact of every local label is summable over the one-mark cuts, from the
degree-one raw-cut price. -/
theorem markedContacts_summable_of_priceOne
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (U : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (hM : 1 ≤ M) (hPrice : RouteBKeptRawCutPriceOne D g j M U)
    (l : NativePositionLocalLabel 1) :
    Summable (fun p : MarkedSuccessor.Cut => finiteWindowMarkedContactAt
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) nativePositionTrimGeometryP
      (1 + nativeStepRatio D g (j+1)) U col l p) := by
  obtain ⟨C, _, hC⟩ := marked_contactAmplitude_enorm_le
  have hT := markedCuts_degreeTwo_variation_ne_top D g j M U col hM hPrice
  have hF : (∑' p : MarkedSuccessor.Cut, ‖finiteWindowMarkedContactAt
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) nativePositionTrimGeometryP
      (1 + nativeStepRatio D g (j+1)) U col l p‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hT) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    refine (markedContact_enorm_le C hC _ _ U col l p).trans ?_
    split_ifs <;> simp
  exact Summable.of_norm ((ENNReal.summable_toReal hF).congr fun p => toReal_enorm _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
