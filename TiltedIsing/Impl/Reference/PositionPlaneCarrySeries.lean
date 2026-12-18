-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneKineticSeriesSplit
public import TiltedIsing.Impl.Reference.PositionPlaneCarryContact
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import TiltedIsing.Impl.Reference.PositionPlaneKineticSummable
import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import TiltedIsing.Impl.Reference.PositionHistorySlopeLimit
import Mathlib.Tactic

/-! # The ordinary plane kinetic series is the Taylor contact of the shell -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem planeDisplacement_integrable {J : Type*} [Fintype J]
    (μ : VectorMeasure (J → ℝ × ℝ) ℂ) {R : ℝ} (hR : 0 < R)
    (hμ : (∫⁻ x, referencePlanar_steinerWeight 0 (R • x) ∂μ.variation) < ⊤)
    (a b : J) (axis : Fin 2) :
    μ.Integrable (fun x => (nativePositionQuadraticComponent (x b - x a) axis : ℂ)) := by
  refine ⟨(measurable_slopeComponent a b axis).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono (g := fun x => ENNReal.ofReal R⁻¹ *
    referencePlanar_steinerWeight 0 (R • x)) fun x => ?_).trans_lt ?_
  · have h := (norm_nativePositionQuadraticComponent_le (x b - x a) axis).trans
      (norm_sub_le_inv_mul_steinerWeight_zero hR x a b)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), ENNReal.ofReal_toReal]
    exact ENNReal.ofReal_ne_top
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ

private theorem oneVertex_slope_with_zero_source_slots
    {f src : Fin 1 → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (hsrc : src = fun _ => 0)
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (he : Even (f 0)) (hpos : 0 < f 0)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : VectorMeasure ((Fin (f 0) ⊕ Fin 0) → ℝ × ℝ) ℂ) (hu : HEq (U 0) u)
    (hU : ∀ a b axis, u.Integrable (fun x =>
      (nativePositionQuadraticComponent (x (.inl b) - x (.inl a)) axis : ℂ)))
    (χ : Bool) (axis : Fin 2) :
    nativePositionContactAmplitude (m := 0) (K.trim dirs (by decide)) nativePositionTrimGeometryP
      K.colors 1 (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs Fin.elim0 U
        (fun _ => 1) 1) (nativePositionKineticLabel χ axis) =
    nativePositionContactAmplitude (m := 0)
      (nativePositionTrimOfPositive (dirs 0) he hpos (by decide)) nativePositionTrimGeometryP
      (β 0) 1 u (nativePositionKineticLabel χ axis) := by
  subst src
  obtain rfl := eq_of_heq hu
  exact K.slope_plane_oneVertex_of_pairs_eq_zero hK D g j dirs he hpos U hU
    (nativePositionLocalPairColors χ) (by cases χ <;> decide) axis

private theorem ordinary_tuple_fullContact_eq
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
    (p : NativePositionShellTuple I 0 0)
    (hU : (∫⁻ x, referencePlanar_steinerWeight 0 (((2 : ℝ)^j)⁻¹ • x)
        ∂(U 0 (p 0)).variation) < ⊤) :
    let hf := fun i => labels.even _ (p i)
    let β := fun i => labels.colors _ (p i)
    let K := nativePositionFullRetainedSubset hf (fun i => labels.positive _ (p i)) β
    nativePositionUndividedRowKineticContactP labels D g j U p
      ((nativePositionRetainedSubsetSlotsEquiv hf β).symm K) =
    nativePositionContactAmplitude (nativePositionCarryTrim labels (p 0))
      nativePositionTrimGeometryP (labels.colors 0 (p 0)) 1 (U 0 (p 0))
      (nativePositionKineticLabel true 1) := by
  intro hf β K
  unfold nativePositionUndividedRowKineticContactP nativePositionUndividedTupleRowP
  dsimp only
  have hK : nativePositionRetainedSubsetOfSlots hf β
      ((nativePositionRetainedSubsetSlotsEquiv hf β).symm K) = K :=
    (nativePositionRetainedSubsetSlotsEquiv hf β).apply_symm_apply K
  change nativePositionContactAmplitude _ _ _ _ _ _ = _
  rw [hK]
  let src (i : Fin 1) := (nativePositionTupleSector (r := 0) 0 i).val
  have hsrc : src = fun _ => 0 := by
    funext i
    exact congrArg Fin.val (nativePositionTupleSector_zero i)
  exact oneVertex_slope_with_zero_source_slots hsrc K
    (nativePositionFullRetainedSubset_pairs hf _ β) D g j
    (fun i => labels.directions _ (p i)) (labels.even 0 (p 0)) (labels.positive 0 (p 0))
    (fun i => U _ (p i)) (U 0 (p 0)) HEq.rfl
    (fun a b axis => planeDisplacement_integrable _ (by positivity) hU (.inl a) (.inl b) axis) true 1

/-- On a plane ordinary prefix with finite first moments and an absolutely
summable undivided kinetic series, the limiting raw slope is the shell's
signed second-coordinate kinetic contact at divisor one. -/
theorem nativePositionPlaneKineticSeries_eq_shellTaylorContacts_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
    (hU : ∀ l, (∫⁻ x, referencePlanar_steinerWeight 0 (((2 : ℝ)^j)⁻¹ • x)
        ∂(U 0 l).variation) < ⊤) :
    let S {r} (p : NativePositionShellTuple I 0 r) :=
      NativePositionRetainedSubset (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))
    let e {r} (p : NativePositionShellTuple I 0 r) :=
      nativePositionRetainedSubsetSlotsEquiv (fun i => labels.even _ (p i))
        (fun i => labels.colors _ (p i))
    let read {r} (p : NativePositionShellTuple I 0 r) (K : S p) :=
      nativePositionUndividedRowKineticContactP labels D g j U p ((e p).symm K)
    Summable (fun x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p =>
      ((x.1+1 : ℕ) : ℂ)⁻¹ * read x.2.1 x.2.2) →
    nativePositionKineticContactSeriesP labels D g j U =
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) 1 U 0 (nativePositionKineticLabel true 1) := by
  intro S e read hs
  rw [nativePositionPlaneKineticSeries_split_of_summable labels D g j U hs]
  unfold nativePositionShellTaylorContacts
  simp only [ite_true, one_pow, one_smul, nativePositionTupleSector_zero]
  rw [add_comm]
  congr 1
  let C (l : I 0) := nativePositionContactAmplitude (nativePositionCarryTrim labels l)
    nativePositionTrimGeometryP (labels.colors 0 l) 1 (U 0 l) (nativePositionKineticLabel true 1)
  have hC :
      (∑' p : NativePositionShellTuple I 0 0, C (p 0)) = ∑' l : I 0, C l := by
    let E := (nativePositionOrdinaryTupleEquiv I 0).trans (Equiv.funUnique (Fin 1) (I 0))
    exact E.tsum_eq C
  refine Eq.trans ?_ hC
  apply tsum_congr
  intro p
  exact ordinary_tuple_fullContact_eq labels D g j U p (hU (p 0))

/-- The engineering activity of the selected ordinary prefix controls both
the first moments and the signed row sum in its plane kinetic readout. -/
theorem selectedPositionPlaneKineticSeries_eq_shellTaylorContacts_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val)) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation] (a A : ℝ),
        0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let M := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0)
      M ≠ ⊤ → ENNReal.ofReal θ * M ≤ 1/2 →
      nativePositionKineticContactSeriesP labels D g j U =
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) 1 U 0 (nativePositionKineticLabel true 1) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hsum⟩ := selectedPositionUndividedRows_kineticContact_summable P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hdirs hslots U _ a A ha hA hg hb hG M hfin hsmall
  have hR : 0 < R := by positivity
  have hMass : nativePositionPlaneIrrelevantMass labels κ A R 0 U +
      nativePositionPlaneRelevantMass labels κ A R 0 U < ⊤ := by
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact lt_top_iff_ne_top.mpr hfin
  have hMoment l :
      (∫⁻ x, referencePlanar_steinerWeight 0 (R • x) ∂(U 0 l).variation) < ⊤ := by
    letI := hslots 0 l
    exact (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ 0 hκ.le (R • x)).trans_lt
      (nativePositionPlane_integral_lt_top_of_mass labels κ A R hA hR 0 U hMass l)
  have hs := hsum i g j hz κ hκ hcap labels hdirs hslots U a A ha hA hg hb hG hfin hsmall
  exact nativePositionPlaneKineticSeries_eq_shellTaylorContacts_of_summable labels D g j U hMoment hs.of_norm

end TiltedIsing.Impl.Reference.Packet7R1
