-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticRowRead
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticMass
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.PlaneVectorFubini
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout

/-! # Undivided kinetic tests of derivative-free auxiliary rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem kineticPairedJetWord_eq_pinned
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let W (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ f (fun i =>
        nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map ![(1,0),(0,1)]) (y (.inl i)))
    nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a β dirs U) =
      ∫ᵛ y, (T : ℂ)^2 * nativeKineticTestTwo c L (W y) ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  intro W
  let b := basis (irDim c L)
  let F (u : Finset (Fin (4*irDim c L))) (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
    b.coord u (W y)
  let Q := ∑ u, ((T : ℂ)^2 * ∫ᵛ y, F u y ∂[ContinuousLinearMap.mul ℝ ℂ; U]) • b u
  have hQ (u : Finset (Fin (4*irDim c L))) :
      b.coord u Q = (T : ℂ)^2 * ∫ᵛ y, F u y ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
    simp only [Q, Module.Basis.coord_apply, Module.Basis.repr_sum_self]
  have hRead := nativeKineticTestTwo_of_neutralCoords c L T (Finset.univ : Finset Unit)
    (fun _ => nativeSuccessorPairedJetWord c L T a β dirs U) Q 1 (fun u _ hN => by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      rw [hQ, coord_nativeSuccessorPairedJetWord]
      exact nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β dirs U
        (nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral
          c L T a u hN f β (fun i => (dirs i).map ![(1,0),(0,1)])))
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at hRead
  rw [hRead]
  have hTestMeas (u : Finset (Fin (4*irDim c L))) :
      Measurable (F u) ∧ U.Integrable (F u) := by
    obtain ⟨hF,C,hC⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
      c L T a (b.coord u) β (fun i => (dirs i).map ![(1,0),(0,1)])
    let p (y : (Fin f ⊕ Fin m) → ℝ × ℝ) := y ∘ Sum.inl
    have hp : Measurable p := Measurable.of_eval fun _ => measurable_pi_apply _
    exact ⟨hF.comp hp, Integrable.of_bound (hF.comp hp).aestronglyMeasurable C
      (ae_of_all _ fun y => hC (p y))⟩
  have hW (y) : W y = ∑ u, F u y • b u := (b.sum_repr (W y)).symm
  have hTest (y) : (T : ℂ)^2 * nativeKineticTestTwo c L (W y) =
      ∑ u, (((T : ℂ)^2 * nativeKineticTestTwo c L (b u)) * F u y) := by
    rw [hW, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]; ring
  simp_rw [hTest]
  rw [VectorMeasure.integral_finsetSum _ (fun u _ => (hTestMeas u).2.const_mul _)]
  simp only [Q, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [vectorIntegral_const_mul U _ _ (hTestMeas u).1 (hTestMeas u).2]
  ring

/-- The undivided kinetic stencil of a derivative-free quadratic row
is bounded by its torus diameter mass. The same read has zero value
at all other positive degrees. -/
theorem auxiliaryBareRow_kinetic_enorm_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D/2*L)]
    (hSize : 2 * Real.pi / packet7InitialRadius D ≤ L)
    {f : ℕ} (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let c := packet7InitialRadius D
    let s := c/2
    let Q := packet7C3Parameters D
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
    ‖nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a β (fun _ => []) U)‖ₑ ≤
      ENNReal.ofReal Q.sqrtDisc * ∫⁻ y, referenceUV_torusSteinerWeight T 0 y ∂U.variation := by
  intro c s Q T a
  have hMask (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ∃ hn : n ∈ irModes c L,
        irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L 0 := by
    obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      (packet7Radius_pos D) hL 0 (by simpa only [pow_zero, mul_one] using hSize) n
      (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hn',h 1⟩
  have hMode (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :=
    (hMask n hn).choose
  by_cases hf : f = 2
  · subst f
    have h := kineticPairedJetWord_eq_pinned c L T a β (fun _ => []) U
    dsimp only at h
    simp only [List.map_nil, nativeOrdinaryOccurrenceJet_nil] at h
    rw [h]
    let g (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := (T : ℂ)^2 * nativeKineticTestTwo c L
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
    have hBound (y) : ‖g y‖ₑ ≤ ENNReal.ofReal Q.sqrtDisc * referenceUV_torusSteinerWeight T 0 y := by
      let b : ℝ := (Real.sqrt (s^3 * Q.sqrtDisc))⁻¹
      have hb : (b : ℂ) = a := by simp [b, a]
      have hh := nativeKineticTestTwo_retainedPair_area_enorm_le_steiner D hL hMode β (y ∘ Sum.inl)
        (κ := 0) le_rfl
      change ‖(T : ℂ)^2 * nativeKineticTestTwo c L
        (ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T b (β i) (y (.inl i))))‖ₑ ≤
        ENNReal.ofReal Q.sqrtDisc * referenceUV_torusSteinerWeight T 0 (y ∘ Sum.inl) at hh
      rw [hb] at hh
      have he : referenceUV_torusSteinerWeight T 0 (y ∘ Sum.inl) =
          referenceUV_torusSteinerWeight T 0 y := by
        unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
        congr 2
      exact hh.trans_eq (congrArg (_ * ·) he)
    let M := ContinuousLinearMap.mul ℝ ℂ
    have hTrans : (U.transpose M).variation = U.variation :=
      VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [M, nnnorm_mul])
    refine (VectorMeasure.enorm_integral_le_lintegral_enorm_transpose (μ := U) (f := g)).trans ?_
    rw [hTrans, ← lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable T 0)]
    exact lintegral_mono hBound
  · rw [nativeKineticTestTwo_pairedJetWord_eq_zero_of_degree_ne c L T 0 hMask hf]
    simp

end TiltedIsing.Impl.Reference.Packet7R1
