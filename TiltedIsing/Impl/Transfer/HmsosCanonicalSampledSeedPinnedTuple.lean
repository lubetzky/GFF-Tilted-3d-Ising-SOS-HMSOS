-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalPin
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFibreGeometry
import Mathlib.Tactic

/-! # A common physical chart for the labelled regular UV tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Lift a marked regular quotient tuple so one chosen input contains the
actual planar source occurrence. The chart works for every input label
and gives the reflected-mode comparison the very same rooted supports.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVRegularTuple_exists_pinnedCharts
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (E : Finset CoefficientRgEdge)
    (a : ℝ) (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹)
    (hN : 18 * F.shapeConstant < (T.scale : ℝ))
    (i : hmsosSampledUVRegularTorusSet T E a) (root : Fin (i.val.1 + 1)) (f : E)
    (hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∈
      torusFirstTreesInputSourceEdges (i.val.2 root))
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let mode := lastModeUVModeSupportEquiv T
    ∃ (p : Fin (i.val.1 + 1) → TorusFirstTreesPlanarInput)
      (hi : ∀ v, Set.InjOn (quotientHex Γ) ((p v).support : Set HexVertex)),
      (∀ v, (p v).project T (hi v) = Sum.map id Subtype.val (i.val.2 v)) ∧
      torusFirstStepSourceEdge f.val ∈ (p root).edges ∧
      (∀ v P, p v = Sum.inl P →
        (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
        Set.InjOn (QuotientAddGroup.mk' Γ)
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord)) ∧
      ∀ v (b : HmsosSampledUVLabel (p v)),
        let chart := hmsosSampledUVSourceChart (hmsosSampledUVLabelInput (p v) b)
        let patch := (firstTreeCanonicalInputData L M chart).2.2
        rgPlanarPatternSupportFinset chart.1 = (p v).support ∧
          (rgPlanarPatternSize chart.1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
          (firstTreePatchSupport patch).image (quotientHex Γm) =
            (torusFirstTreesInputSupport (i.val.2 v)).image mode := by
  intro Γ Γm mode
  have hexists (v : Fin (i.val.1 + 1)) :
      ∃ (p : TorusFirstTreesPlanarInput)
        (hi : Set.InjOn (quotientHex Γ) (p.support : Set HexVertex)),
        p.project T hi = Sum.map id Subtype.val (i.val.2 v) ∧
        (v = root → torusFirstStepSourceEdge f.val ∈ p.edges) ∧
        ∀ P, p = Sum.inl P →
          (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
          Set.InjOn (QuotientAddGroup.mk' Γ)
            (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord) := by
    by_cases hv : v = root
    · subst v
      obtain ⟨p, hi, hproj, hedge, hsmall⟩ :=
        hmsosSampledUVRegularInput_exists_lift_at_source F hT E a ha (i.val.2 root)
          (i.property root) f hf
      exact ⟨p, hi, hproj, fun _ => hedge, hsmall⟩
    · obtain ⟨p, hi, hproj, hsmall⟩ :=
        lastModeUV_regularInput_exists_lift F hT E a ha (i.val.2 v) (i.property v)
      exact ⟨p, hi, hproj, fun h => (hv h).elim, hsmall⟩
  choose p hi hproj hedge hsmall using hexists
  refine ⟨p, hi, hproj, hedge root rfl, hsmall, ?_⟩
  intro v b chart patch
  have hsupp := hmsosSampledUVLabelInput_chart_support (p v) b
  refine ⟨hsupp, ?_, lastModeUV_chartSupport_eq_modeSupport (p v) (i.val.2 v) (hi v)
    (hproj v) L M chart hsupp⟩
  have hshort (x : TorusFirstTreesPlanarInput) (b' : HmsosSampledUVLabel x)
      (hx : ∀ P, x = Sum.inl P →
        (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
      (rgPlanarPatternSize (hmsosSampledUVSourceChart (hmsosSampledUVLabelInput x b')).1 : ℝ) <
        (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    cases x with
    | inl P => exact hx P rfl
    | inr e =>
      change (rgPlanarPatternSize (firstSourceFreePattern (torusFirstTreesPlanarSourceEquiv e)) : ℝ) < _
      rw [firstSourceFreePattern_size, Nat.cast_one, ← div_eq_inv_mul]
      exact (lt_div_iff₀ (by positivity [F.shapeConstant_pos])).2 (by simpa using hN)
  exact hshort (p v) b (fun P h => (hsmall v P h).1)

/-- The selected physical occurrence pays one rooted source leg in the
quotient support sum. The estimate uses only incidence at the marked
vertex and is uniform in the volume (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularTuple_one_le_sourceLeg
    {T : RGTorusShape} (E : Finset CoefficientRgEdge) (i : HmsosSampledUVTorusTuple T E)
    (root : Fin (i.1 + 1)) (f : E)
    (hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ∈
      torusFirstTreesInputSourceEdges (i.2 root)) :
    let Γ := rgPeriodLattice T.basis
    let marks := E.image (fun e => quotientHex Γ (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    1 ≤ ∑ v, ∑ x ∈ torusFirstTreesInputSupport (i.2 v), leg x := by
  intro Γ marks leg
  let x := quotientHex Γ (torusFirstStepSourceEdge f.val).1
  have hx : x ∈ torusFirstTreesInputSupport (i.2 root) :=
    lastModeUV_sourceOrbit_black_mem_support (i.2 root) hf
  have hm : x ∈ marks := Finset.mem_image_of_mem _ f.property
  have hl : leg x = 1 := ite_eq_left hm
  calc
    1 = leg x := hl.symm
    _ ≤ ∑ u ∈ torusFirstTreesInputSupport (i.2 root), leg u :=
      Finset.single_le_sum (fun _ _ => bot_le) hx
    _ ≤ _ := Finset.single_le_sum
      (f := fun v => ∑ u ∈ torusFirstTreesInputSupport (i.2 v), leg u)
      (fun _ _ => bot_le) (Finset.mem_univ root)

end TiltedIsing.Impl.Transfer

end
