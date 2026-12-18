-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformTrimBranch
import all TiltedIsing.Impl.Reference.PositionPlaneTrimFamily
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedMeasure
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.SelectedPreparedWordLimit

/-! # Normalized moving Taylor branches in the auxiliary period limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A moving signed cut with its outgoing divisor converges after the
same Taylor branch is applied on both carriers. The stronger plane
moment is used only to compare the two trim geometries. The reciprocal
divisor limit is taken on the untrimmed kinetic step. -/
theorem NativePositionTrim.normalized_weightedVariation_tendsto_of_input
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {f m : ℕ}
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (hf : 0 < f) (b : trim.Branch)
    (T : α → Ioi (0 : ℝ)) (hT : Tendsto (fun t => (T t).val) l atTop)
    (r κ κ' : ℝ) (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ < κ')
    (U : α → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ t, IsFiniteMeasure (U t).variation] [IsFiniteMeasure V.variation]
    (hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) < ⊤)
    (hU : ∀ᶠ t in l,
      letI : Fact (0 < r*(T t).val) := ⟨mul_pos hr (T t).property⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (r*(T t).val) κ (r • x) ∂(U t).variation) < ⊤)
    (hLim : Tendsto (fun t =>
      letI : Fact (0 < r*(T t).val) := ⟨mul_pos hr (T t).property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (r*(T t).val) κ (r • x)
        ∂(U t - V).variation) l (𝓝 0))
    (z : α → ℂ) (z₀ : ℂ) (hz : Tendsto z l (𝓝 z₀)) (hζ : 1 + z₀ ≠ 0) :
    Tendsto (fun t =>
      letI : Fact (0 < (T t).val) := ⟨(T t).property⟩
      letI : Fact (0 < r*(T t).val) := ⟨mul_pos hr (T t).property⟩
      letI : Fact (0 < (r/2)*(T t).val) := ⟨mul_pos (half_pos hr) (T t).property⟩
      let A := trim.measure (nativePositionTrimGeometryT (T t).val r hr) (U t) b
      let B := trim.measure nativePositionTrimGeometryP V b
      ∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*(T t).val) κ ((r/2) • x)
        ∂((1 + z t)⁻¹^(f/2) • A - (1 + z₀)⁻¹^(f/2) • B).variation) l (𝓝 0) := by
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0,hf⟩⟩
  let A (t : α) : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
    letI : Fact (0 < (T t).val) := ⟨(T t).property⟩
    letI : Fact (0 < r*(T t).val) := ⟨mul_pos hr (T t).property⟩
    trim.measure (nativePositionTrimGeometryT (T t).val r hr) (U t) b
  let B := trim.measure nativePositionTrimGeometryP V b
  let W (t : α) (x : ((Fin f ⊕ Fin m) → ℝ × ℝ)) :=
    letI : Fact (0 < (r/2)*(T t).val) := ⟨mul_pos (half_pos hr) (T t).property⟩
    referenceUV_torusSteinerWeight ((r/2)*(T t).val) κ ((r/2) • x)
  let M := ∫⁻ x, referencePlanar_steinerWeight κ ((r/2) • x) ∂B.variation
  have hRaw : Tendsto (fun t => ∫⁻ x, W t x ∂(A t - B).variation) l (𝓝 0) :=
    trim.weightedVariation_tendsto_of_input_and_spatialReserve T hT r κ hr hκ U (fun _ => V)
      κ' hκ' (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation)
      hStrong.ne (.of_forall fun _ => le_rfl) hU hLim b
  have hWeak : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂V.variation) < ⊤ :=
    (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le
      (r • x)).trans_lt hStrong
  obtain ⟨p, _, _, hPlane⟩ := positionTrim_planeBranch trim b hf r κ hr hκ V
  have hM : M ≠ ⊤ := (hPlane.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWeak)).ne
  have hWT (t : α) : (∫⁻ x, W t x ∂B.variation) ≤ M := by
    letI : Fact (0 < (r/2)*(T t).val) := ⟨mul_pos (half_pos hr) (T t).property⟩
    exact lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar
      ((r/2)*(T t).val) κ hκ.le ((r/2) • x)
  have h0 (t : α) : W t 0 ≤ 1 := by
    letI : Fact (0 < (r/2)*(T t).val) := ⟨mul_pos (half_pos hr) (T t).property⟩
    refine (referencePlanar_torusSteinerWeight_le_planar ((r/2)*(T t).val) κ hκ.le
      ((r/2) • (0 : ((Fin f ⊕ Fin m) → ℝ × ℝ)))).trans_eq ?_
    rw [smul_zero]
    exact steinerWeight_zero_positions κ
  simpa only [VectorMeasure.dirac_zero, sub_zero] using
    preparedWord_weightedVariation_tendsto_of_ratio_and_contact W 0 A B z (fun _ => 0) z₀ 0 f
      hz hζ tendsto_const_nhds hRaw hM ENNReal.one_ne_top (.of_forall fun t => ⟨hWT t,h0 t⟩)

end TiltedIsing.Impl.Reference.Packet7R1
