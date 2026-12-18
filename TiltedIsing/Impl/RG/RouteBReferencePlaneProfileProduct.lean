-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SourceTransportComparisonR
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Integrability of the tested plane allocation rows -/

public section

open MeasureTheory
open scoped BigOperators ENNReal SchwartzMap
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract TiltedIsing.Impl.Height

/-- One labelled profile supplies the integral over the common
translation. The other profiles are bounded at their own offsets,
including when any of the ordered source positions coincide. -/
private theorem packet9PlaneProfileProduct_uniform
    {m : ℕ} (J : Fin m → 𝓢(Plane, ℂ)) (i : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin m → Plane,
      Integrable (fun z => ∏ l, J l (z + y l)) ∧
        (∫ z, ‖∏ l, J l (z + y l)‖) ≤ C := by
  classical
  let K := ∏ l ∈ Finset.univ.erase i, SchwartzMap.seminorm ℝ 0 0 (J l)
  let L := ∫ z, ‖J i z‖
  have hK : 0 ≤ K := Finset.prod_nonneg (fun _ _ => apply_nonneg _ _)
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨K*L, mul_nonneg hK hL, ?_⟩
  intro y
  let F (z : Plane) := ∏ l, J l (z + y l)
  have hF : Continuous F := continuous_finsetProd _ fun l _ =>
    (J l).continuous.comp (continuous_id.add continuous_const)
  have hBound (z : Plane) : ‖F z‖ ≤ K * ‖J i (z + y i)‖ := by
    dsimp only [F]
    rw [norm_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun l _ => SchwartzMap.norm_le_seminorm ℝ (J l) _)) (norm_nonneg _)
  have hshift := measurePreserving_add_right (volume : Measure Plane) (y i)
  have hshifted : Integrable (fun z => ‖J i (z + y i)‖) :=
    hshift.integrable_comp_of_integrable (J i).integrable.norm
  refine ⟨(hshifted.const_mul K).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall hBound), ?_⟩
  calc
    _ ≤ ∫ z, K * ‖J i (z + y i)‖ :=
      integral_mono ((hshifted.const_mul K).mono' hF.aestronglyMeasurable
        (Filter.Eventually.of_forall hBound)).norm (hshifted.const_mul K) hBound
    _ = K * L := by
      rw [integral_const_mul]
      exact congrArg (K * ·)
        (hshift.integral_comp (by exact (MeasurableEquiv.addRight (y i)).measurableEmbedding)
          (fun z => ‖J i z‖))

/-- Finite variation of an anchored plane row gives the product
integrability required for the ordered scalar test. The same envelope
bounds the vector-measure pairing by the row's variation. -/
theorem packet9RouteBReferencePlaneProfileProduct_integrable
    (D : AdaptedInfraredCutoffData) {m : ℕ} (J : Fin m → 𝓢(Plane, ℂ)) (i : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ν : VM 0 m) [IsFiniteMeasure ν.variation],
        let test (x : Pos 0 m) (z : Plane) := ∏ l, J l (z + physical D (x (.inr l)))
        Integrable (Function.uncurry test) (ν.variation.prod volume) ∧
          ‖∫ᵛ x, (∫ z, test x z) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]‖ ≤
            C * ‖ContinuousLinearMap.mul ℝ ℂ‖ * ν.variation.real Set.univ := by
  obtain ⟨C,hC,hUniform⟩ := packet9PlaneProfileProduct_uniform J i
  refine ⟨C,hC,?_⟩
  intro ν _ test
  have htest : Continuous (Function.uncurry test) := by
    apply continuous_finsetProd
    intro l _
    exact (J l).continuous.comp (continuous_snd.add ((physical D).continuous.comp
      ((continuous_apply (Sum.inr l)).comp continuous_fst)))
  have hSlice (x : Pos 0 m) : Integrable (test x) ∧ (∫ z, ‖test x z‖) ≤ C :=
    hUniform (fun l => physical D (x (.inr l)))
  have hInner : Integrable (fun x => ∫ z, ‖test x z‖) ν.variation := by
    apply (integrable_const C).mono'
      (htest.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact (hSlice x).2
  refine ⟨(integrable_prod_iff htest.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun x => (hSlice x).1, hInner⟩, ?_⟩
  exact VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x =>
    (norm_integral_le_integral_norm _).trans (hSlice x).2)

/-- A finite shape variation sum gives the absolute sum of the
actual colour-resolved tests in the scalar comparison. -/
theorem packet9RouteBReferencePlaneTest_summable_of_shapeVariation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j m : ℕ) (U : SelectedPlaneWords)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) :
    let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    let ν (s : (Fin (m+1) → Fin 3) × Shape) := selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr 0)
    let J (c : Fin (m+1) → Fin 3) (i : Fin (m+1)) :=
      packet9TransportedSourceR (fun r _ => if r = c i then 1 else 0) (a i) k true
    let test (s : (Fin (m+1) → Fin 3) × Shape) (x : Pos 0 (m+1)) (z : Plane) :=
      ∏ i, J s.1 i (z + physical D (x (.inr i)))
    let F s := (-1 : ℂ)^(m+1) * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      ∫ᵛ x, (∫ z, test s x z) ∂[ContinuousLinearMap.mul ℝ ℂ; ν s]
    (∀ c, (∑' d : Shape, (ν (c,d)).variation Set.univ) < ⊤) →
    (∀ s, IsFiniteMeasure (ν s).variation ∧
      Integrable (Function.uncurry (test s)) ((ν s).variation.prod volume)) ∧
      Summable (fun s => ‖F s‖) := by
  intro Shape ν J test F hMass
  have hFinite (c : Fin (m+1) → Fin 3) (d : Shape) :
      IsFiniteMeasure (ν (c,d)).variation :=
    ⟨(ENNReal.le_tsum d).trans_lt (hMass c)⟩
  constructor
  · rintro ⟨c,d⟩
    let := hFinite c d
    obtain ⟨C,_,hC⟩ := packet9RouteBReferencePlaneProfileProduct_integrable D (J c) 0
    exact ⟨hFinite c d,(hC (ν (c,d))).1⟩
  · apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    refine ⟨?_, (hasSum_fintype _).summable⟩
    intro c
    obtain ⟨C,_,hC⟩ := packet9RouteBReferencePlaneProfileProduct_integrable D (J c) 0
    let b : ℂ := (-1 : ℂ)^(m+1) * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    have hs := (ENNReal.summable_toReal (hMass c).ne).mul_left
      (‖b‖ * (C * ‖ContinuousLinearMap.mul ℝ ℂ‖))
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun d => ?_
    let := hFinite c d
    change ‖b * ∫ᵛ x, (∫ z, test (c,d) x z) ∂[ContinuousLinearMap.mul ℝ ℂ; ν (c,d)]‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC (ν (c,d))).2 (norm_nonneg b)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
