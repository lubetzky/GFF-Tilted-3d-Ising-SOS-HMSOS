-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Square-zero source directions at arbitrary labelled order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology RightActions

/-- The coefficient algebra at `m` square-zero directions. Each
extension keeps the two coefficients for the absence and the presence
of its last direction. Labels remain distinct even at repeated edges. -/
@[expose] def AllWordLabelledJet (B : Type*) : ℕ → Type _
  | 0 => B
  | m+1 => TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m)

noncomputable instance allWordLabelledJetNormedRing (B : Type*) [NormedRing B]
    (m : ℕ) : NormedRing (AllWordLabelledJet B m) := by
  induction m with
  | zero => exact inferInstanceAs (NormedRing B)
  | succ m ih =>
    letI allWordJetPreviousRing : NormedRing (AllWordLabelledJet B m) := ih
    exact inferInstanceAs (NormedRing (TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m)))

/-- The two coefficients in the last direction are the jet of the
original function and the jet of its directional derivative. -/
@[expose] noncomputable def allWordLabelledJet
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (x : X) : (m : ℕ) → (Fin m → X) → (X → B) → AllWordLabelledJet B m
  | 0, _, f => f x
  | m+1, v, f =>
    ⟨allWordLabelledJet x m (Fin.init v) f,
      allWordLabelledJet x m (Fin.init v) (fun t => fderiv ℂ f t (v (Fin.last m)))⟩

/-- Every labelled coefficient depends only on the source germ. -/
theorem allWordLabelledJet_congr
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (x : X) (m : ℕ) (v : Fin m → X) (f g : X → B) (h : f =ᶠ[𝓝 x] g) :
    allWordLabelledJet x m v f = allWordLabelledJet x m v g := by
  induction m generalizing f g with
  | zero => exact h.eq_of_nhds
  | succ m ih =>
    apply TrivSqZeroExt.ext
    · exact ih (Fin.init v) f g h
    · apply ih (Fin.init v)
      exact (h.fderiv (𝕜 := ℂ)).mono fun _ ht => DFunLike.congr_fun ht _

/-- Adding analytic source functions adds every labelled coefficient. -/
theorem allWordLabelledJet_add
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (x : X) (m : ℕ) (v : Fin m → X) (f g : X → B)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    allWordLabelledJet x m v (fun t => f t + g t) =
      allWordLabelledJet x m v f + allWordLabelledJet x m v g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    let u := v (Fin.last m)
    let df (t : X) := fderiv ℂ f t u
    let dg (t : X) := fderiv ℂ g t u
    have hf' : AnalyticAt ℂ df x := ((ContinuousLinearMap.apply ℂ B u).analyticAt _).comp hf.fderiv
    have hg' : AnalyticAt ℂ dg x := ((ContinuousLinearMap.apply ℂ B u).analyticAt _).comp hg.fderiv
    have he : (fun t => fderiv ℂ (fun z => f z + g z) t u) =ᶠ[𝓝 x] fun t => df t + dg t := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with t ht ht'
      rw [fderiv_fun_add ht.differentiableAt ht'.differentiableAt]
      rfl
    apply TrivSqZeroExt.ext
    · exact ih (Fin.init v) f g hf hg
    · change allWordLabelledJet x m (Fin.init v) (fun t => fderiv ℂ (fun z => f z + g z) t u) =
        allWordLabelledJet x m (Fin.init v) df + allWordLabelledJet x m (Fin.init v) dg
      exact (allWordLabelledJet_congr x m (Fin.init v) _ _ he).trans (ih (Fin.init v) df dg hf' hg')

/-- The positive-order labelled jet preserves a product in the order
of its original factors. Iterating the product rule retains all choices
of a labelled direction assigned to the left or to the right factor. -/
theorem allWordLabelledJet_mul
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (x : X) (m : ℕ) (v : Fin m → X) (f g : X → B)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    allWordLabelledJet x m v (fun t => f t * g t) =
      allWordLabelledJet x m v f * allWordLabelledJet x m v g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    let u := v (Fin.last m)
    let df (t : X) := fderiv ℂ f t u
    let dg (t : X) := fderiv ℂ g t u
    have hf' : AnalyticAt ℂ df x := ((ContinuousLinearMap.apply ℂ B u).analyticAt _).comp hf.fderiv
    have hg' : AnalyticAt ℂ dg x := ((ContinuousLinearMap.apply ℂ B u).analyticAt _).comp hg.fderiv
    have he : (fun t => fderiv ℂ (fun z => f z * g z) t u) =ᶠ[𝓝 x]
        fun t => f t * dg t + df t * g t := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with t ht ht'
      rw [fderiv_fun_mul' ht.differentiableAt ht'.differentiableAt]
      rfl
    apply TrivSqZeroExt.ext
    · exact ih (Fin.init v) f g hf hg
    · change allWordLabelledJet x m (Fin.init v) (fun t => fderiv ℂ (fun z => f z * g z) t u) =
        allWordLabelledJet x m (Fin.init v) f * allWordLabelledJet x m (Fin.init v) dg +
          allWordLabelledJet x m (Fin.init v) df * allWordLabelledJet x m (Fin.init v) g
      rw [allWordLabelledJet_congr x m (Fin.init v) _ _ he,
        allWordLabelledJet_add x m (Fin.init v) (fun t => f t * dg t) (fun t => df t * g t)
          (hf.mul hg') (hf'.mul hg),
        ih (Fin.init v) f dg hf hg', ih (Fin.init v) df g hf' hg]

/-- Read the coefficient selected by the labelled subset mask. -/
@[expose] def AllWordLabelledJet.coeff {B : Type*} :
    (m : ℕ) → (Fin m → Bool) → AllWordLabelledJet B m → B
  | 0, _, z => z
  | m+1, mask, z =>
    let z' : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := z
    coeff m (Fin.init mask) (if mask (Fin.last m) then z'.snd else z'.fst)

/-- Absolute summability on each labelled subset implies summability in
the full multijet algebra at that length. -/
theorem allWordLabelledJet_norm_summable
    {I B : Type*} [NormedRing B] (m : ℕ) (F : I → AllWordLabelledJet B m)
    (h : ∀ mask, Summable (fun i => ‖AllWordLabelledJet.coeff m mask (F i)‖)) :
    Summable (fun i => ‖F i‖) := by
  induction m with
  | zero => exact h (fun _ => false)
  | succ m ih =>
    let G (i : I) : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := F i
    have hf : Summable (fun i => ‖(G i).fst‖) := by
      apply ih
      intro mask
      simpa only [G,AllWordLabelledJet.coeff,Fin.init_snoc,Fin.snoc_last,
        Bool.false_eq_true,ite_false] using h (Fin.snoc mask false)
    have hs : Summable (fun i => ‖(G i).snd‖) := by
      apply ih
      intro mask
      simpa only [G,AllWordLabelledJet.coeff,Fin.init_snoc,Fin.snoc_last,ite_true]
        using h (Fin.snoc mask true)
    change Summable (fun i => ‖G i‖)
    simpa only [TrivSqZeroExt.norm_def] using hf.add hs

/-- The top coefficient contains the full unnormalized derivative in
the original direction order. Normalization by the source factorial
is applied at the connected row readout. -/
theorem allWordLabelledJet_top_eq_iteratedFDeriv
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (x : X) (m : ℕ) (v : Fin m → X) (f : X → B) (hf : AnalyticAt ℂ f x) :
    AllWordLabelledJet.coeff m (fun _ => true) (allWordLabelledJet x m v f) =
      iteratedFDeriv ℂ m f x v := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    let L := ContinuousLinearMap.apply ℂ B (v (Fin.last m))
    let df (t : X) := L (fderiv ℂ f t)
    have hdf : AnalyticAt ℂ df x := (L.analyticAt _).comp hf.fderiv
    have he := L.iteratedFDeriv_comp_left (i := m)
      (hf.fderiv.contDiffAt : ContDiffAt ℂ (m : ℕ) (fderiv ℂ f) x) le_rfl
    change AllWordLabelledJet.coeff m (fun _ => true) (allWordLabelledJet x m (Fin.init v) df) = _
    rw [ih (Fin.init v) df hdf, iteratedFDeriv_succ_apply_right]
    exact congrArg (fun k : ContinuousMultilinearMap ℂ (fun _ : Fin m => X) B => k (Fin.init v)) he

end TiltedIsing.Impl.RG.Packet3

