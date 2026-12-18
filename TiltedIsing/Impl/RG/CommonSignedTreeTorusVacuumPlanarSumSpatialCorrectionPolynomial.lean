-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
import Mathlib.Tactic

/-! # The exact correction contraction on the finite spatial section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanarSpatial_choice_contraction_restrict
    {L X : Type*} [Fintype L] [DecidableEq X] {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : L × X → L × X → ℂ)
    (K : (i : Fin r) → (Fin (d.words i).length → L) → (Fin (d.words i).length → X) → ℂ)
    (V : Finset X) (a : Fin n → L) (x : Fin n → V) :
    let val : L × V → L × X := fun l => (l.1, l.2.val)
    jetKernelOneStepContraction d g (fun i α z => if ∀ j, z j ∈ V then K i α z else 0)
        a (Subtype.val ∘ x) =
      jetKernelOneStepContraction d (fun l m => g (val l) (val m))
        (fun i α z => K i α (Subtype.val ∘ z)) a x := by
  classical
  intro val
  let f (z : Fin (q + q) → L × X) :=
    jetKernelOneStepInputProduct d K (jetKernelOneStepOccurrences z a (Subtype.val ∘ x)) *
      renormalizedVertexCumulant d (jetKernelOneStepCovariance g z)
  have hfit (z : Fin (q + q) → L × X) :
      (∀ j, (jetKernelOneStepOccurrences z a (Subtype.val ∘ x) j).2 ∈ V) ↔
        ∀ j, (z j).2 ∈ V := by
    constructor
    · intro h j
      simpa only [jetKernelOneStepOccurrences, Fin.append_left] using h (Fin.castAdd n j)
    · intro h j
      refine Fin.addCases ?_ ?_ j
      · intro k
        simpa only [jetKernelOneStepOccurrences, Fin.append_left] using h k
      · intro k
        simpa only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply] using
          (x k).property
  have hv (z : Fin (q + q) → L × V) :
      jetKernelOneStepOccurrences (val ∘ z) a (Subtype.val ∘ x) =
        val ∘ jetKernelOneStepOccurrences z a x := by
    funext j
    refine Fin.addCases ?_ ?_ j <;> intro k
    · simp only [jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply]
    · simp only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply, val]
  calc
    _ = ∑' z : Fin (q + q) → L × X, if ∀ j, (z j).2 ∈ V then f z else 0 := by
      unfold jetKernelOneStepContraction
      apply tsum_congr
      intro z
      rw [vacuumPlanarSpatial_inputProduct_restrict]
      by_cases hz : ∀ j, (z j).2 ∈ V
      · rw [ite_eq_left ((hfit z).mpr hz), ite_eq_left hz]
      · simp only [mt (hfit z).mp hz, hz, ite_false, zero_mul]
    _ = ∑ z : Fin (q + q) → L × V, f (val ∘ z) :=
      vacuumPlanarSpatial_occurrence_tsum_eq_finset V f
    _ = _ := by
      rw [jetKernelOneStepContraction, tsum_fintype]
      apply Finset.sum_congr rfl
      intro z _
      unfold f
      rw [hv]
      rfl

/-- For a fixed positive-degree correction datum, the original raw
kernel restricted on every child is the finite selected polynomial of
the section. The exact input factorials and the order of the jets are
retained. -/
theorem vacuumPlanarSpatial_colorContraction_polynomial
    {r m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (a : JetKernelOneStepColorDatum (r+1)) (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (K : Fin (r+1) → Raw)
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × V → Fin m)
    (v : JetLeg × V → GeneratorSpace d)
    (hC : ∀ l z, C (b l) (w z) = g.value (l.1,l.2.val) (z.1,z.2.val)) :
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let c := (∏ i, (((a.family.words i).length.factorial : ℕ) : ℂ))⁻¹
    let input := sourceRGRawMaskedInput a.family a.mask K
    let restricted := fun i => vacuumPlanarSpatialRestrict V (fun _ => K i) []
    c • (∑ y : (i : Fin (r+1)) → Fin (a.degree i + 2) → JetLeg × V,
      let coord := fun k => y (slot.symm k).1 (slot.symm k).2
      (∏ i, input i (fun j => (y i (Fin.cast (a.length i) j)).1)
          (fun j => (y i (Fin.cast (a.length i) j)).2.val)) •
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (b ∘ coord) (w ∘ coord) (v ∘ coord)) =
      (a.external.factorial : ℂ)⁻¹ •
        (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
          sourceRGRawColorContraction g (r+1) a restricted a.external α (Subtype.val ∘ x) •
            ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) := by
  classical
  intro slot role c input restricted
  let val : JetLeg × V → JetLeg × Pt := fun l => (l.1, l.2.val)
  let cfg (i : Fin (r+1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → V) := input i α (Subtype.val ∘ x)
  have hin : sourceRGRawMaskedInput a.family a.mask restricted =
      fun i α z => if ∀ j, z j ∈ V then input i α z else 0 := by
    funext i α z
    by_cases hα : a.mask i α <;> by_cases hz : ∀ j, z j ∈ V <;>
      simp [sourceRGRawMaskedInput, input, restricted, vacuumPlanarSpatialRestrict, hα, hz]
  have hpair : (fun l z => C (b l) (w z)) = fun l z => g.value (val l) (val z) := by
    funext l z
    exact hC l z
  have hc (α : Fin a.external → JetLeg) (x : Fin a.external → V) :
      sourceRGRawColorContraction g (r+1) a restricted a.external α (Subtype.val ∘ x) =
        jetKernelOneStepAlternatingContraction a.family (fun l z => C (b l) (w z)) cfg α x := by
    have hExt : a.external =
        firstTreeRoleCount (jetKernelOneStepInputRole a.selection
          (fun i j => jetKernelOneStepColorRepresentative (a.color i j))) .external := rfl
    simp only [sourceRGRawColorContraction, sourceRGRawSector, dite_eq_left hExt, hin, hpair,
      jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    exact congrArg (fun u : ℂ => (Equiv.Perm.sign σ : ℂ) *
      (jetKernelOneStepDatumNormalization a.family * u))
      (vacuumPlanarSpatial_choice_contraction_restrict a.family g.value input V (α ∘ σ) (x ∘ σ))
  simp_rw [hc]
  exact vacuumPlanarSpatial_canonicalDatum_polynomial a C b w v cfg

end TiltedIsing.Impl.RG.Packet3

