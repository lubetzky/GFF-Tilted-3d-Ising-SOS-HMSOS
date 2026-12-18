-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4UVSelectedQuarterTurn
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCoefficientVolume
import TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedL1
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectedMeasure
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedPinnedMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! # Quarter-turn of ordered planar UV coefficient measures -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem map_map_complexMeasure {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : VectorMeasure X ℂ) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) : (ν.map f).map g = ν.map (g ∘ f) := by
  ext B hB
  rw [VectorMeasure.map_apply _ hg hB, VectorMeasure.map_apply _ hf (hg hB),
    VectorMeasure.map_apply _ (hg.comp hf) hB]
  rfl

/-- In the complete pinned measure, rotating the reanchored output and
multiplying by the density's character recovers the original coefficient. -/
theorem nativeUVC3TopPlaneOrderedCoefficient_quarterTurn {r q f : ℕ}
    [Nonempty (Fin (r + q))]
    (t : NativeUVC3TopDilation) (w : ℝ) (hw : 0 < w) (h M : ℕ) (hh : h ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
    let a := (∏ i, c (χ i)) / (∏ i, if (α i).2 then c (α i).1 else 1)
    let μ := nativeUVC3TopPlaneOrderedCoefficient (r := r) t w h M χ α j
    a • μ.map (fun x i => (-(x i).2, (x i).1)) = μ := by
  classical
  intro c a μ
  let T : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    MeasurableEquiv.prodComm.trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))
  have hTapply (x : ℝ × ℝ) : T x = (-x.2, x.1) := rfl
  have hTzero : T 0 = 0 := by simp [hTapply]
  let R (x : (Fin f ⊕ Fin q) → ℝ × ℝ) (i : Fin f ⊕ Fin q) := T (x i)
  have hT : MeasurePreserving T := by
    change MeasurePreserving (fun x : ℝ × ℝ => (-x.2, x.1))
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap
  have hR : Measurable R := Measurable.of_eval fun i =>
    T.measurable.comp (measurable_pi_apply i)
  let TL : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := T
      map_add' := fun x y => Prod.ext (neg_add _ _) rfl
      map_smul' := fun b x => Prod.ext (by change -(b * x.2) = b * -x.2; ring) rfl }
  let select (u : {s // s ∈ referenceUV_bareSelections r q f}) :=
    let ν := referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite u j)
    let D := nativeUVC3TopPlaneSelectedDensity t w h M χ u j
    (ν.withDensityᵥ D).map (fun x => referenceUV_reanchor j
      (fun i => x (referenceUV_bareOutputSite u i)))
  have hSelect (u : {s // s ∈ referenceUV_bareSelections r q f})
      (hu : referenceUV_bareRetainedWord χ u = α) :
      a • (select u).map R = select u := by
    let anchor := referenceUV_bareOutputSite u j
    let ν := referencePlanar_barePinnedMeasure anchor
    let D := nativeUVC3TopPlaneSelectedDensity t w h M χ u j
    let p (x : ReferenceUVBarePositions r q) := referenceUV_reanchor j
      (fun i => x (referenceUV_bareOutputSite u i))
    let e (x : ReferenceUVBarePositions r q) (i : Fin (2 * r + q)) := T (x i)
    have he : Measurable e := Measurable.of_eval fun i =>
      T.measurable.comp (measurable_pi_apply i)
    have hp : Measurable p := (referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _)
    have hν : ν.map e = ν := by
      rw [referencePlanar_pinnedMeasure_map_equiv anchor T hTzero, hT.map_eq]
      rfl
    have hint : Integrable D (ν.map e) := by
      rw [hν]
      exact (nativeUVC3TopLiftedSelectedDensity_L1_on_interval hw le_rfl t h M hh χ u j).1
        w ⟨le_rfl, le_rfl⟩
    have heq : D ∘ e = a • D := by
      funext x
      change D (e x) = a * D x
      simpa only [D, e, hTapply, a, c, hu] using
        nativeUVC3TopPlaneSelectedDensity_quarterTurn t w h M hh χ u j x
    have hp' : p ∘ e = R ∘ p := by
      funext x
      exact referencePlanar_selectedOutput_linear u j TL x
    have H := referencePlanar_weightedPushforward_of_integrable ν e he p hp D hint
    rw [hν, heq, hp', ← map_map_complexMeasure _ hp hR, withDensityᵥ_smul,
      VectorMeasure.map_smul, VectorMeasure.map_smul] at H
    exact H
  change a • (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
    ∑ u ∈ Finset.univ.filter (fun u => referenceUV_bareRetainedWord χ u = α), select u).map R = _
  rw [VectorMeasure.map_smul, smul_comm]
  congr 1
  change a • (VectorMeasure.mapGm R) _ = _
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u hu => hSelect u (Finset.mem_filter.mp hu).2

/-- The fermion and source permutation projections preserve the same UV
character, since their complete products are invariant under reordering. -/
theorem nativeUVC3TopPlaneCoefficient_quarterTurn {r q f : ℕ}
    [Nonempty (Fin (r + q))]
    (t : NativeUVC3TopDilation) (w : ℝ) (hw : 0 < w) (h M : ℕ) (hh : h ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
    let a := (∏ i, c (χ i)) / (∏ i, if (α i).2 then c (α i).1 else 1)
    let μ := nativeUVC3TopPlaneCoefficient (r := r) t w h M χ α j
    a • μ.map (fun x i => (-(x i).2, (x i).1)) = μ := by
  classical
  intro c a μ
  let R (x : (Fin f ⊕ Fin q) → ℝ × ℝ) (i : Fin f ⊕ Fin q) := (-(x i).2, (x i).1)
  have hR : Measurable R := by fun_prop
  have hperm (e : Equiv.Perm (Fin f ⊕ Fin q)) :
      Measurable (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => x ∘ e) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  let F := ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹
  let B (p : Equiv.Perm (Fin f)) (σ : Equiv.Perm (Fin q)) :=
    let e := p.sumCongr σ
    let ν := nativeUVC3TopPlaneOrderedCoefficient (r := r) t w h M
      (χ ∘ σ.symm) (α ∘ p.symm) (e j)
    (p.sign : ℂ) • ν.map (fun x => x ∘ e)
  have hB (p : Equiv.Perm (Fin f)) (σ : Equiv.Perm (Fin q)) : a • (B p σ).map R = B p σ := by
    let e := p.sumCongr σ
    let ν := nativeUVC3TopPlaneOrderedCoefficient (r := r) t w h M
      (χ ∘ σ.symm) (α ∘ p.symm) (e j)
    have hχ : (∏ i, c ((χ ∘ σ.symm) i)) = ∏ i, c (χ i) :=
      Equiv.prod_comp σ.symm (c ∘ χ)
    have hα : (∏ i, if ((α ∘ p.symm) i).2 then c ((α ∘ p.symm) i).1 else 1) =
        ∏ i, if (α i).2 then c (α i).1 else 1 :=
      Equiv.prod_comp p.symm (fun i => if (α i).2 then c (α i).1 else 1)
    have hν : a • ν.map R = ν := by
      have H := nativeUVC3TopPlaneOrderedCoefficient_quarterTurn (r := r) t w hw h M hh
        (χ ∘ σ.symm) (α ∘ p.symm) (e j)
      change ((∏ i, c ((χ ∘ σ.symm) i)) /
        (∏ i, if ((α ∘ p.symm) i).2 then c ((α ∘ p.symm) i).1 else 1)) • ν.map R = ν at H
      rw [hχ, hα] at H
      exact H
    change a • ((p.sign : ℂ) • ν.map (fun x => x ∘ e)).map R = _
    rw [VectorMeasure.map_smul, smul_comm a, map_map_complexMeasure _ (hperm e) hR]
    change (p.sign : ℂ) • (a • ν.map ((fun x => x ∘ e) ∘ R)) = _
    rw [← map_map_complexMeasure _ hR (hperm e), ← VectorMeasure.map_smul, hν]
  change a • (F • ∑ p, ∑ σ, B p σ).map R = F • ∑ p, ∑ σ, B p σ
  rw [VectorMeasure.map_smul, smul_comm a F]
  congr 1
  change a • (VectorMeasure.mapGm R) _ = _
  simp only [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => hB p σ

end TiltedIsing.Impl.Reference.Packet7R1
