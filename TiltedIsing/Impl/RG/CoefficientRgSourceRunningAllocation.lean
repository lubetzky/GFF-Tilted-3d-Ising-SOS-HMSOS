-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumChannels
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! # Ordered source allocations of a signed vacuum row -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Apply directional derivatives in the listed order, keeping each
occurrence, including repeated directions. -/
@[expose] noncomputable def sourceDirectionalDerivative : List X → (X → ℂ) → X → ℂ
  | [], f => f
  | v :: vs, f => fun x => fderiv ℂ (sourceDirectionalDerivative vs f) x v

/-- The subsequence of source directions assigned to one child, in
the original order. -/
@[expose] def sourceAllocatedDirections {I : Type*} [DecidableEq I]
    {m : ℕ} (owner : Fin m → I) (v : Fin m → X) (i : I) : List X :=
  (List.ofFn fun j => (owner j, v j)).filterMap (fun a => if a.1 = i then some a.2 else none)

private theorem sourceDirectionalDerivative_analyticAt (vs : List X)
    {f : X → ℂ} {x : X} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (sourceDirectionalDerivative vs f) x := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp ih.fderiv

private theorem sourceDirectionalDerivative_ofFn {f : X → ℂ} {x : X}
    (hf : AnalyticAt ℂ f x) (m : ℕ) (v : Fin m → X) :
    sourceDirectionalDerivative (List.ofFn v) f x = iteratedFDeriv ℂ m f x v := by
  induction m generalizing x with
  | zero => simp [sourceDirectionalDerivative]
  | succ m ih =>
    rw [List.ofFn_succ, sourceDirectionalDerivative]
    change fderiv ℂ (sourceDirectionalDerivative (List.ofFn (Fin.tail v)) f) x (v 0) = _
    have hEq : sourceDirectionalDerivative (List.ofFn (Fin.tail v)) f =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℂ m f y (Fin.tail v) :=
      hf.eventually_analyticAt.mono (fun y hy => ih hy (Fin.tail v))
    rw [hEq.fderiv_eq]
    have hDiff := ((hf.contDiffAt : ContDiffAt ℂ (m + 1 : ℕ) f x).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self m))
    exact (hDiff.iteratedFDeriv_succ_apply_left' (m := v)).symm

private theorem sourceDirectionalDerivative_product {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → X → ℂ) {x : X} (hf : ∀ i, AnalyticAt ℂ (f i) x)
    (m : ℕ) (v : Fin m → X) :
    sourceDirectionalDerivative (List.ofFn v) (fun y => ∏ i, f i y) x =
      ∑ owner : Fin m → I,
        ∏ i, sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (f i) x := by
  classical
  induction m generalizing x with
  | zero => simp [sourceDirectionalDerivative, sourceAllocatedDirections]
  | succ m ih =>
    let g (owner : Fin m → I) (i : I) :=
      sourceDirectionalDerivative (sourceAllocatedDirections owner (Fin.tail v) i) (f i)
    have hg (owner : Fin m → I) (i : I) : AnalyticAt ℂ (g owner i) x :=
      sourceDirectionalDerivative_analyticAt _ (hf i)
    have he : sourceDirectionalDerivative (List.ofFn (Fin.tail v)) (fun y => ∏ i, f i y) =ᶠ[𝓝 x]
        fun y => ∑ owner : Fin m → I, ∏ i, g owner i y := by
      filter_upwards [Filter.eventually_all.mpr (fun i => (hf i).eventually_analyticAt)] with y hy
      exact ih hy (Fin.tail v)
    rw [List.ofFn_succ, sourceDirectionalDerivative]
    change fderiv ℂ (sourceDirectionalDerivative (List.ofFn (Fin.tail v))
      (fun y => ∏ i, f i y)) x (v 0) = _
    rw [he.fderiv_eq,
      fderiv_fun_sum (fun owner _ =>
        (Finset.univ.analyticAt_fun_prod (fun i _ => hg owner i)).differentiableAt)]
    simp only [sum_apply]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => I)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro owner _
    rw [fderiv_finsetProd (fun i _ => (hg owner i).differentiableAt)]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have hDir (i : I) : sourceAllocatedDirections (Fin.cons a owner) v i =
        if a = i then v 0 :: sourceAllocatedDirections owner (Fin.tail v) i
        else sourceAllocatedDirections owner (Fin.tail v) i := by
      by_cases h : a = i <;> simp [sourceAllocatedDirections, List.ofFn_succ, Fin.tail, h]
    rw [← Finset.prod_erase_mul _ _ ha]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, hDir, ite_eq_right (Finset.ne_of_mem_erase hi).symm, g]
    · simp [Fin.consEquiv, hDir, sourceDirectionalDerivative, g]

/-- A labeled Taylor readout of a finite product is the sum over the
owners of the source labels with one global order factorial. This
applies to each channel before summing internal positions (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem iteratedFDeriv_prod_eq_sourceAllocations {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → X → ℂ) {x : X} (hf : ∀ i, AnalyticAt ℂ (f i) x)
    (m : ℕ) (v : Fin m → X) :
    iteratedFDeriv ℂ m (fun y => ∏ i, f i y) x v =
      ∑ owner : Fin m → I,
        ∏ i, sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (f i) x := by
  rw [← sourceDirectionalDerivative_ofFn
    (Finset.univ.analyticAt_fun_prod (fun i _ => hf i)) m v]
  exact sourceDirectionalDerivative_product f hf m v

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
private theorem sourceAllocatedDirections_eq_nil_iff {I : Type*} [DecidableEq I]
    {m : ℕ} (owner : Fin m → I) (v : Fin m → X) (i : I) :
    sourceAllocatedDirections owner v i = [] ↔ ∀ k, owner k ≠ i := by
  rw [sourceAllocatedDirections, List.filterMap_eq_nil_iff]
  constructor
  · intro h k hk
    have hmem : (owner k, v k) ∈ List.ofFn (fun j => (owner j, v j)) :=
      List.mem_ofFn.mpr ⟨k, rfl⟩
    simpa [hk] using h _ hmem
  · intro h p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    simp [h k]

private theorem sourceDirectionalDerivative_const_of_ne_nil (vs : List X) (hvs : vs ≠ [])
    (c : ℂ) : sourceDirectionalDerivative vs (fun _ => c) = fun _ => 0 := by
  induction vs with
  | nil => exact (hvs rfl).elim
  | cons v vs ih =>
    obtain ⟨z, hz⟩ : ∃ z : ℂ, sourceDirectionalDerivative vs (fun _ => c) = fun _ => z := by
      by_cases h : vs = []
      · exact ⟨c, h ▸ rfl⟩
      · exact ⟨0, ih h⟩
    funext x
    rw [sourceDirectionalDerivative, hz]
    simp

/-- If marked children vanish at zero and unmarked children are
constant, only allocations whose image is the set of marked children
contribute to the product Taylor coefficient. -/
theorem sourceAllocation_product_sum_eq_filtered {I : Type*} [Fintype I] [DecidableEq I]
    (marked : Finset I) (f : I → X → ℂ)
    (hMarked : ∀ i ∈ marked, f i 0 = 0)
    (hUnmarked : ∀ i ∉ marked, ∃ c : ℂ, f i = fun _ => c)
    {m : ℕ} (v : Fin m → X) :
    (∑ owner : Fin m → I,
        ∏ i, sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (f i) 0) =
      ∑ owner ∈ Finset.univ.filter (fun owner : Fin m → I => ∀ i, i ∈ marked ↔ ∃ k, owner k = i),
        ∏ i, sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (f i) 0 := by
  symm
  apply Finset.sum_filter_of_ne
  intro owner _ hProduct i
  constructor
  · intro hi
    by_contra hMissing
    have hEmpty := (sourceAllocatedDirections_eq_nil_iff owner v i).mpr
      (fun k hk => hMissing ⟨k, hk⟩)
    apply hProduct
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [hEmpty, sourceDirectionalDerivative, hMarked i hi])
  · rintro ⟨k, hk⟩
    by_contra hi
    obtain ⟨c, hc⟩ := hUnmarked i hi
    have hNonempty : sourceAllocatedDirections owner v i ≠ [] :=
      fun h => (sourceAllocatedDirections_eq_nil_iff owner v i).mp h k hk
    apply hProduct
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [hc, sourceDirectionalDerivative_const_of_ne_nil _ hNonempty])

/-- At a signed running vacuum row, distribute the ordered sources
among the actual masked children. The allowed allocations use exactly
the marked children. The shell channel and the field and branching
normalizations stay outside the allocation sum (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningVacuumTerm_taylorReadout_eq_sourceAllocations
    (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (h₀ : δ₀ 0 = fun _ _ _ => 0) (j : ℕ)
    (u : SourceRGRunningVacuumIndex) {m : ℕ} (e : Fin m → F) :
    let ⟨r, d, M, z⟩ := u
    let y := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let V (i : Fin (r + 1)) (A : CoefficientRgFiniteSource F) :=
      sourceRGRawMaskedInput d.family d.mask (fun k =>
        if k ∈ M.val then sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
        else (sourceRGSourceFreeInput D shells H V₀ j).value) i
        (fun k => (y ((d.family.words i).get k)).1) (fun k => (y ((d.family.words i).get k)).2)
    let C := jetKernelOneStepCovariance (sourceRGPairing D shells j).value z
    let B := ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
      ∑ c ∈ compatibleContractionHistories S.toList d.family.blackVertex d.family.whiteVertex,
        renormalizedVertexBBFChannel d.family C S c
    (∀ n a x, AnalyticAt ℂ
      (fun A => sourceRGSourceFieldDifference D shells H V₀ δ₀ j A n a x) 0) →
    coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u) e =
      ((m.factorial : ℂ)⁻¹) * (((r + 1).factorial : ℂ)⁻¹ *
        (jetKernelOneStepDatumNormalization d.family * B)) *
        ∑ owner ∈ Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
          ∀ i, i ∈ M.val ↔ ∃ k, owner k = i), ∏ i,
          sourceDirectionalDerivative
            (sourceAllocatedDirections owner (fun k => Pi.single (e k) (1 : ℂ)) i) (V i) 0 := by
  classical
  rcases u with ⟨r, d, M, z⟩
  intro hSourced
  let y := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
    (fun i => (Fin.cast d.vacuum i).elim0)
  let V (i : Fin (r + 1)) (A : CoefficientRgFiniteSource F) :=
    sourceRGRawMaskedInput d.family d.mask (fun k =>
      if k ∈ M.val then sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
      else (sourceRGSourceFreeInput D shells H V₀ j).value) i
      (fun k => (y ((d.family.words i).get k)).1) (fun k => (y ((d.family.words i).get k)).2)
  let C := jetKernelOneStepCovariance (sourceRGPairing D shells j).value z
  let B := ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
    ∑ c ∈ compatibleContractionHistories S.toList d.family.blackVertex d.family.whiteVertex,
      renormalizedVertexBBFChannel d.family C S c
  have hV (i : Fin (r + 1)) : AnalyticAt ℂ (V i) 0 := by
    dsimp only [V, sourceRGRawMaskedInput]
    split_ifs
    · exact hSourced _ _ _
    · exact analyticAt_const
    · exact analyticAt_const
  have hMarked (i : Fin (r + 1)) (hi : i ∈ M.val) : V i 0 = 0 := by
    simp [V, sourceRGRawMaskedInput, hi, sourceRGSourceFieldDifference_zero D shells H V₀ δ₀ h₀ j]
  have hUnmarked (i : Fin (r + 1)) (hi : i ∉ M.val) : ∃ c : ℂ, V i = fun _ => c := by
    refine ⟨V i 0, ?_⟩
    funext A
    simp [V, sourceRGRawMaskedInput, hi]
  let a := (((r + 1).factorial : ℂ)⁻¹ * (jetKernelOneStepDatumNormalization d.family * B))
  have hRow : (fun A : CoefficientRgFiniteSource F =>
      sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A ⟨r, d, M, z⟩) =
      fun A => a • (∏ i, V i A) := by
    funext A
    rw [sourceRGRunningVacuumTerm_eq_bbfChannels]
    change _ * (_ * ((∏ i, V i A) * B)) = a * ∏ i, V i A
    dsimp only [a]
    ring
  unfold coefficientRgSourceTaylorReadout
  rw [hRow, iteratedFDeriv_const_smul_apply'
    (Finset.univ.analyticAt_fun_prod (fun i _ => hV i)).contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  rw [iteratedFDeriv_prod_eq_sourceAllocations _ hV]
  have hSum := sourceAllocation_product_sum_eq_filtered M.val V hMarked hUnmarked
    (fun k => Pi.single (e k) (1 : ℂ))
  refine (congrArg (fun t : ℂ => ((m.factorial : ℂ)⁻¹) * (a * t)) hSum).trans ?_
  rw [← mul_assoc]
  apply congrArg (fun t : ℂ => ((m.factorial : ℂ)⁻¹) * a * t)
  apply Finset.sum_congr
  · exact Finset.filter_congr_decidable _ _ _
  · intro owner _
    rfl

/-- The scale-zero child hypothesis of the ordered allocation formula
comes from the positive marked norm of the tied first-step field
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGSourceFieldDifference_zeroScale_analyticAt_of_markedNorm
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm kernel a c ρ < ⊤) {F : Finset CoefficientRgEdge}
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    AnalyticAt ℂ (fun A : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField kernel D.shell.p) 0 A n α x) 0 :=
  coefficientRgFirstStepSourceField_analyticAt_of_markedNorm kernel a c ρ hρ h
    D.shell.p F n α x

end TiltedIsing.Impl.RG

end
