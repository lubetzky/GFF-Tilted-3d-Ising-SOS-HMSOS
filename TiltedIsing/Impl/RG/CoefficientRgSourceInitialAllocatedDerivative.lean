-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialMass
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # The allocated Taylor derivative of an initial child -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Topology
open scoped ENNReal NNReal

/-- The ordered filtering of directions enumerates the fibre of a child.
It keeps distinct source labels even when they represent the same edge. -/
private theorem sourceAllocatedDirections_exists_enumeration
    {I : Type*} [DecidableEq I] {m : ℕ} (owner : Fin m → I) (i : I) :
    ∃ k : ℕ, ∃ l : Fin k ≃ {j : Fin m // owner j = i},
      ∀ {X : Type} (v : Fin m → X), sourceAllocatedDirections owner v i =
        List.ofFn (fun j => v (l j).val) := by
  let L := (List.finRange m).filter (fun j => decide (owner j = i))
  have hmem (j : Fin m) : j ∈ L ↔ owner j = i := by simp [L]
  let get (k : Fin L.length) : {j : Fin m // owner j = i} :=
    ⟨L.get k, (hmem _).mp (List.get_mem _ _)⟩
  have hdup : L.Nodup := (List.nodup_finRange m).filter _
  have hInj : Function.Injective get := fun _ _ h => hdup.injective_get (congrArg Subtype.val h)
  have hSurj : Function.Surjective get := by
    intro j
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((hmem _).mpr j.property)
    exact ⟨k, Subtype.ext hk⟩
  let E := Equiv.ofBijective get ⟨hInj, hSurj⟩
  refine ⟨L.length, E, fun {X} v => ?_⟩
  have hfilter (ls : List (Fin m)) :
      ls.filterMap (fun j => if owner j = i then some (v j) else none) =
        (ls.filter (fun j => decide (owner j = i))).map v := by
    induction ls with
    | nil => rfl
    | cons j ls ih => by_cases hj : owner j = i <;> simp [hj, ih]
  rw [sourceAllocatedDirections, List.ofFn_eq_map, List.filterMap_map]
  change (List.finRange m).filterMap (fun j => if owner j = i then some (v j) else none) = _
  rw [hfilter]
  exact (List.ofFn_getElem_eq_map L v).symm

/-- At scale zero the allocated derivative on the original finite source
support is the ordinary or marked child used in the mixed-channel bound,
times the factorial of its allocated source count. The support may
contain other edges and the labels may repeat (§5.5.1 [`sec:bulk-sources`]). -/
theorem sourceRGInitialAllocatedDerivative_eq_factorial_mul
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hNorm : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {I : Type} [DecidableEq I] (marked : Finset I) {m : ℕ}
    (owner : Fin m → I) (hOwner : ∀ i, i ∈ marked ↔ ∃ j, owner j = i)
    {F : Finset CoefficientRgEdge} (e : Fin m → F) (i : I) :
    ∃ k : ℕ, ∃ labels : Fin k ≃ {j : Fin m // owner j = i},
      ∀ {f : ℕ} (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ) (mask : (Fin f → JetLeg) → Prop),
        let U := sourceRGSampledSourceFreeInput D g H V 0
        let A (t : CoefficientRgFiniteSource F) :=
          if mask α then
            if i ∈ marked then coefficientRgFirstStepSourceField w D.shell.p t f α x
            else U.value f α x
          else 0
        sourceDirectionalDerivative (sourceAllocatedDirections owner
          (fun j => Pi.single (e j) (1 : ℂ)) i) A 0 =
          (k.factorial : ℂ) * sourceRGMixedInitialChild w U mask α x
            (fun j => (e (labels j).val).val) := by
  obtain ⟨k, labels, hList⟩ := sourceAllocatedDirections_exists_enumeration owner i
  refine ⟨k, labels, ?_⟩
  intro f α x mask U A
  rw [hList]
  have hk : k = 0 ↔ i ∉ marked := by
    constructor
    · intro h hi
      obtain ⟨j, hj⟩ := (hOwner i).mp hi
      have jj : Fin k := labels.symm ⟨j, hj⟩
      have hlt := jj.isLt
      omega
    · intro h
      by_contra hK
      let j := labels ⟨0, Nat.pos_of_ne_zero hK⟩
      exact h ((hOwner i).mpr ⟨j.val, j.property⟩)
  by_cases hMask : mask α
  · by_cases hi : i ∈ marked
    · have hK : k ≠ 0 := fun h => (hk.mp h) hi
      let G (E : Finset CoefficientRgEdge) (t : CoefficientRgFiniteSource E) :=
        coefficientRgFirstStepSourceField w D.shell.p t f α x
      have hA : A = G F := by funext t; simp [A, G, hMask, hi]
      have hAna : AnalyticAt ℂ (G F) 0 :=
        coefficientRgFirstStepSourceField_analyticAt_of_markedNorm w a c ρ hρ hNorm D.shell.p F f α x
      rw [hA, sourceDirectionalDerivative_ofFn hAna]
      let E (j : Fin k) := e (labels j).val
      let S := coefficientRgSourceTupleSupport (fun j => (E j).val)
      have hSF : S ⊆ F := by
        intro edge h
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        exact (E j).property
      let E₀ (j : Fin k) : S := ⟨(E j).val, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
      obtain ⟨δ, hδ, hBall⟩ := hAna.exists_ball_analyticOnNhd
      have hext (B : CoefficientRgFiniteSource S) :
          G S B = G F (coefficientRgSourceExtendTo S F B) := by
        have h := coefficientRgFirstStepSourcePart_eq_of_extension w B
          (coefficientRgSourceExtendTo S F B) (coefficientRgSourceExtendTo_zeroExtension hSF B)
        simp only [G, coefficientRgFirstStepSourceField, h]
      have hCoef : coefficientRgSourceTupleReadout G (fun j => (E j).val) =
          coefficientRgSourceTaylorReadout (G F) E :=
        coefficientRgSourceTaylorReadout_eq_of_extension (coefficientRgSourceExtendTo S F)
          Metric.isOpen_ball (Metric.mem_ball_self hδ) hBall.contDiffOn_of_completeSpace
          (Eventually.of_forall hext) E₀ E (fun j => coefficientRgSourceExtendTo_single hSF (E₀ j))
      simp only [sourceRGMixedInitialChild, hMask, hK, ite_true, ite_false]
      change _ = (k.factorial : ℂ) * coefficientRgSourceTupleReadout G (fun j => (E j).val)
      rw [hCoef, coefficientRgSourceTaylorReadout, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_mul]
    · have hz := hk.mpr hi
      subst k
      simp [A, hMask, hi, sourceRGMixedInitialChild, sourceDirectionalDerivative]
  · have hA : A = fun _ => 0 := by funext t; simp [A, hMask]
    rw [hA, sourceDirectionalDerivative_ofFn analyticAt_const]
    simp [sourceRGMixedInitialChild, hMask]

/-- The first running scalar's Taylor coefficient is a sum over the
mixed children of the physical allocation bound. The field and arity
normalizations and every allocated source factorial remain explicit
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningVacuumTerm_zero_taylorReadout_eq_mixedChildren_of_markedNorm
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hNorm : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    {F : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → F) :
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
      ∀ i, i ∈ M.val ↔ ∃ j, owner j = i)
    let U := sourceRGSampledSourceFreeInput D g H V 0
    ∃ count : S → Fin (r + 1) → ℕ,
      ∃ labels : ∀ (owner : S) (i : Fin (r + 1)),
        Fin (count owner i) ≃ {j : Fin m // owner.val j = i},
      ∀ z : Fin (q + q) → JetLeg × (ℤ × ℤ),
        let y := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
          (fun i => (Fin.cast d.vacuum i).elim0)
        let C := jetKernelOneStepCovariance (sourceRGPairing D g 0).value z
        let B := ∑ S' ∈ wickSpanningTrees (V := Fin (r + 1)),
          ∑ h ∈ compatibleContractionHistories S'.toList d.family.blackVertex d.family.whiteVertex,
            renormalizedVertexBBFChannel d.family C S' h
        coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D g H V
            (coefficientRgFirstStepSourceField w D.shell.p) 0 A ⟨r, d, M, z⟩) e =
          ((m.factorial : ℂ)⁻¹) * (((r + 1).factorial : ℂ)⁻¹ *
            (jetKernelOneStepDatumNormalization d.family * B)) *
            ∑ owner : S, ∏ i,
              ((count owner i).factorial : ℂ) *
                sourceRGMixedInitialChild w U (d.mask i)
                  (fun j => (y ((d.family.words i).get j)).1)
                  (fun j => (y ((d.family.words i).get j)).2)
                  (fun j => (e (labels owner i j).val).val) := by
  intro q S U
  have h i (owner : S) := sourceRGInitialAllocatedDerivative_eq_factorial_mul D g H V w a c ρ
    hρ hNorm M.val owner.val (Finset.mem_filter.mp owner.property).2 e i
  choose count labels hDerivative using fun (owner : S) i => h i owner
  refine ⟨count, labels, ?_⟩
  intro z y C B
  rw [sourceRGRunningVacuumTerm_taylorReadout_eq_sourceAllocations D g H V
    (coefficientRgFirstStepSourceField w D.shell.p) (coefficientRgFirstStepSourceField_zero w _ F)
    0 ⟨r, d, M, z⟩ e
    (sourceRGSourceFieldDifference_zeroScale_analyticAt_of_markedNorm D g H V w a c ρ hρ hNorm)]
  rw [← Finset.sum_coe_sort S]
  apply congrArg (fun z : ℂ =>
    ((m.factorial : ℂ)⁻¹) * (((r + 1).factorial : ℂ)⁻¹ *
      (jetKernelOneStepDatumNormalization d.family * B)) * z)
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ M.val <;>
    simpa only [sourceRGRawMaskedInput, sourceRGSourceFieldDifference, sourceRGSourceFreeInput,
      hi, ite_true, ite_false] using
      hDerivative owner i
        (fun j => (y ((d.family.words i).get j)).1)
        (fun j => (y ((d.family.words i).get j)).2) (d.mask i)

end TiltedIsing.Impl.RG

end
