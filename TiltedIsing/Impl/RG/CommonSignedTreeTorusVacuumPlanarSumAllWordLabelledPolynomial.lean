-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledMap
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Finite polynomials with independently labelled source directions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

/-- Pulling the source back along a continuous linear map acts on
each labelled direction by that map. -/
theorem allWordLabelledJet_compLinear
    {X Y B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (L : X →L[ℂ] Y) (x : X) (m : ℕ) (v : Fin m → X) (f : Y → B)
    (hf : AnalyticAt ℂ f (L x)) :
    allWordLabelledJet x m v (f ∘ L) = allWordLabelledJet (L x) m (L ∘ v) f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    let D (t : Y) := fderiv ℂ f t (L (v (Fin.last m)))
    have hD : AnalyticAt ℂ D (L x) :=
      ((ContinuousLinearMap.apply ℂ B (L (v (Fin.last m)))).analyticAt _).comp hf.fderiv
    have hev : (fun t => fderiv ℂ (f ∘ L) t (v (Fin.last m))) =ᶠ[𝓝 x] D ∘ L := by
      filter_upwards [L.continuous.continuousAt.eventually hf.eventually_analyticAt] with t ht
      rw [fderiv_comp t ht.differentiableAt L.differentiableAt, L.fderiv]
      rfl
    apply TrivSqZeroExt.ext
    · exact ih (Fin.init v) f hf
    · change allWordLabelledJet x m (Fin.init v)
          (fun t => fderiv ℂ (f ∘ L) t (v (Fin.last m))) = _
      exact (allWordLabelledJet_congr x m (Fin.init v) _ _ hev).trans
        (ih (Fin.init v) D hD)

/-- The distinguished coordinate directions remember the labels
independently of whether two occurrences mark the same physical edge. -/
noncomputable def allWordCoordinateDirection (m : ℕ) (j : Fin m) : Fin m → ℂ :=
  Pi.single j 1

private noncomputable def initLinear (m : ℕ) :
    (Fin (m+1) → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i : Fin m => ContinuousLinearMap.proj i.castSucc

private noncomputable def lastLinear (m : ℕ) : (Fin (m+1) → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (Fin.last m)

private noncomputable def snocZeroLinear (m : ℕ) :
    (Fin m → ℂ) →L[ℂ] (Fin (m+1) → ℂ) :=
  ContinuousLinearMap.pi fun i => Fin.lastCases 0 (fun j => ContinuousLinearMap.proj j) i

private theorem initLinear_apply (m : ℕ) (t : Fin (m+1) → ℂ) :
    initLinear m t = Fin.init t := rfl

private theorem snocZeroLinear_apply (m : ℕ) (t : Fin m → ℂ) :
    snocZeroLinear m t = Fin.snoc t 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocZeroLinear]
  · simp [snocZeroLinear]

private theorem snocZeroLinear_direction (m : ℕ) (j : Fin m) :
    snocZeroLinear m (allWordCoordinateDirection m j) =
      allWordCoordinateDirection (m+1) j.castSucc := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [snocZeroLinear_apply,allWordCoordinateDirection,Pi.single_eq_of_ne]
  · by_cases h : k = j
    · subst k
      simp [snocZeroLinear_apply,allWordCoordinateDirection]
    · simp [snocZeroLinear_apply,allWordCoordinateDirection,Pi.single_eq_of_ne,h]

private theorem initLinear_lastDirection (m : ℕ) :
    initLinear m (allWordCoordinateDirection (m+1) (Fin.last m)) = 0 := by
  ext i
  simp [initLinear_apply,Fin.init,allWordCoordinateDirection,Pi.single_eq_of_ne]

/-- Finite realization of a coefficient table in independent source
coordinates. The two branches omit and include the last label. -/
@[expose] noncomputable def allWordLabelledPolynomial
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] :
    (m : ℕ) → AllWordLabelledJet B m → (Fin m → ℂ) → B
  | 0, z, _ => z
  | m+1, z, t =>
    let z' : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := z
    allWordLabelledPolynomial m z'.fst (Fin.init t) +
      t (Fin.last m) • allWordLabelledPolynomial m z'.snd (Fin.init t)

/-- Every finite labelled coefficient table is realized by an
analytic square-free source polynomial. -/
theorem allWordLabelledPolynomial_analyticAt
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (m : ℕ) (z : AllWordLabelledJet B m) (t : Fin m → ℂ) :
    AnalyticAt ℂ (allWordLabelledPolynomial m z) t := by
  induction m with
  | zero =>
    change AnalyticAt ℂ (fun _ : Fin 0 → ℂ => (z : B)) t
    exact analyticAt_const
  | succ m ih =>
    let z' : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := z
    exact ((ih z'.fst (initLinear m t)).comp ((initLinear m).analyticAt t)).add
      (((lastLinear m).analyticAt t).smul
        ((ih z'.snd (initLinear m t)).comp ((initLinear m).analyticAt t)))

private theorem allWordLabelledPolynomial_fderiv_last
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (m : ℕ) (z : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m))
    (t : Fin (m+1) → ℂ) :
    fderiv ℂ (allWordLabelledPolynomial (m+1) z) t
      (allWordCoordinateDirection (m+1) (Fin.last m)) =
        allWordLabelledPolynomial m z.snd (initLinear m t) := by
  let L := initLinear m
  let P := allWordLabelledPolynomial m z.fst
  let Q := allWordLabelledPolynomial m z.snd
  have hP := (allWordLabelledPolynomial_analyticAt m z.fst (L t)).differentiableAt.hasFDerivAt
  have hQ := (allWordLabelledPolynomial_analyticAt m z.snd (L t)).differentiableAt.hasFDerivAt
  have h := (hP.comp t L.hasFDerivAt).add
    ((lastLinear m).hasFDerivAt.smul (hQ.comp t L.hasFDerivAt))
  let z' : AllWordLabelledJet B (m+1) := z
  have h' : HasFDerivAt (allWordLabelledPolynomial (m+1) z') _ t := h
  have hf := congrArg (fun d : (Fin (m+1) → ℂ) →L[ℂ] B =>
    d (allWordCoordinateDirection (m+1) (Fin.last m))) h'.fderiv
  change fderiv ℂ (allWordLabelledPolynomial (m+1) z') t
    (allWordCoordinateDirection (m+1) (Fin.last m)) = _
  refine hf.trans ?_
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,L,initLinear_lastDirection,
    map_zero,smul_zero,zero_add]
  simp [lastLinear,allWordCoordinateDirection]

/-- In the canonical labelled directions the polynomial recovers
the entire original coefficient table, including the empty subword. -/
theorem allWordLabelledJet_polynomial
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (m : ℕ) (z : AllWordLabelledJet B m) :
    allWordLabelledJet 0 m (allWordCoordinateDirection m) (allWordLabelledPolynomial m z) = z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let z' : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := z
    let L := snocZeroLinear m
    let P := allWordLabelledPolynomial (m+1) z
    let Q (t : Fin (m+1) → ℂ) :=
      fderiv ℂ P t (allWordCoordinateDirection (m+1) (Fin.last m))
    have hDir : L ∘ allWordCoordinateDirection m = Fin.init (allWordCoordinateDirection (m+1)) :=
      funext (snocZeroLinear_direction m)
    have h₀ : L 0 = 0 := map_zero _
    have hP : AnalyticAt ℂ P (L 0) := allWordLabelledPolynomial_analyticAt _ _ _
    have hQ : AnalyticAt ℂ Q (L 0) :=
      ((ContinuousLinearMap.apply ℂ B (allWordCoordinateDirection (m+1) (Fin.last m))).analyticAt _).comp hP.fderiv
    have hPf : P ∘ L = allWordLabelledPolynomial m z'.fst := by
      funext t
      simp [P,allWordLabelledPolynomial,L,z',snocZeroLinear_apply]
    have hQf : Q ∘ L = allWordLabelledPolynomial m z'.snd := by
      funext t
      have h := allWordLabelledPolynomial_fderiv_last m z' (L t)
      simpa only [Function.comp_apply,Q,P,L,z',initLinear_apply,snocZeroLinear_apply,Fin.init_snoc] using h
    apply TrivSqZeroExt.ext
    · have h := allWordLabelledJet_compLinear L 0 m (allWordCoordinateDirection m) P hP
      rw [h₀,hDir,hPf,ih] at h
      exact h.symm
    · have h := allWordLabelledJet_compLinear L 0 m (allWordCoordinateDirection m) Q hQ
      rw [h₀,hDir,hQf,ih] at h
      exact h.symm

end TiltedIsing.Impl.RG.Packet3

