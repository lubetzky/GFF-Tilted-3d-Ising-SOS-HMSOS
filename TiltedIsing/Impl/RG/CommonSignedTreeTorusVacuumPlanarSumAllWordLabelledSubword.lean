-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Read labelled coefficients in the order of the original word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The number of selected labels. The recursive order is the order
used by the source coefficient algebra. -/
@[expose] def allWordSubwordLength : (m : ℕ) → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m+1, mask =>
    if mask (Fin.last m) then allWordSubwordLength m (Fin.init mask) + 1
    else allWordSubwordLength m (Fin.init mask)

/-- The restriction of a word to the selected labels, in their
original order. -/
@[expose] def allWordSubword {X : Type*} :
    (m : ℕ) → (mask : Fin m → Bool) → (Fin m → X) →
      Fin (allWordSubwordLength m mask) → X
  | 0, _, _ => Fin.elim0
  | m+1, mask, v =>
    if h : mask (Fin.last m) then
      (Fin.snoc (allWordSubword m (Fin.init mask) (Fin.init v)) (v (Fin.last m))) ∘
        Fin.cast (by simp [allWordSubwordLength,h])
    else
      allWordSubword m (Fin.init mask) (Fin.init v) ∘
        Fin.cast (by simp [allWordSubwordLength,h])

/-- Each subword keeps the original input direction associated to
every selected position. -/
theorem allWordSubword_comp {X Y : Type*} (f : X → Y)
    (m : ℕ) (mask : Fin m → Bool) (v : Fin m → X) :
    allWordSubword m mask (f ∘ v) = f ∘ allWordSubword m mask v := by
  induction m with
  | zero =>
    ext i
    exact i.elim0
  | succ m ih =>
    cases h : mask (Fin.last m)
    · simp only [allWordSubword,h,Bool.false_eq_true,dite_false,
        show Fin.init (f ∘ v) = f ∘ Fin.init v from rfl,ih,Function.comp_assoc]
    · simp only [allWordSubword,h,dite_true,
        show Fin.init (f ∘ v) = f ∘ Fin.init v from rfl,ih]
      have hs : Fin.snoc (f ∘ allWordSubword m (Fin.init mask) (Fin.init v)) (f (v (Fin.last m))) =
          f ∘ Fin.snoc (allWordSubword m (Fin.init mask) (Fin.init v)) (v (Fin.last m)) := by
        funext j
        exact Fin.lastCases (by simp) (fun k => by simp) j
      simp only [Function.comp_apply]
      rw [hs,Function.comp_assoc]

private theorem allWordSubword_list_false {X : Type*} (m : ℕ) (v : Fin (m+1) → X)
    (mask : Fin (m+1) → Bool) (h : mask (Fin.last m) = false) :
    List.ofFn (allWordSubword (m+1) mask v) =
      List.ofFn (allWordSubword m (Fin.init mask) (Fin.init v)) := by
  have he (k l : ℕ) (h : k = l) (f : Fin l → X) :
      List.ofFn (f ∘ Fin.cast h) = List.ofFn f := by subst l; rfl
  rw [allWordSubword,dif_neg (by simp [h]),he]

private theorem allWordSubword_list_true {X : Type*} (m : ℕ) (v : Fin (m+1) → X)
    (mask : Fin (m+1) → Bool) (h : mask (Fin.last m) = true) :
    List.ofFn (allWordSubword (m+1) mask v) =
      List.ofFn (allWordSubword m (Fin.init mask) (Fin.init v)) ++ [v (Fin.last m)] := by
  have he (k l : ℕ) (h : k = l) (f : Fin l → X) :
      List.ofFn (f ∘ Fin.cast h) = List.ofFn f := by subst l; rfl
  rw [allWordSubword,dif_pos h,he,List.ofFn_succ',List.concat_eq_append]
  simp only [Fin.snoc_last,Fin.snoc_castSucc]

/-- The selected word is the filter of the original labelled positions. -/
theorem allWordSubword_filterMap {X : Type*} (m : ℕ) (v : Fin m → X)
    (mask : Fin m → Bool) :
    List.ofFn (allWordSubword m mask v) =
      (List.ofFn fun i => (mask i,v i)).filterMap
        (fun t => if t.1 then some t.2 else none) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv_rhs => rw [List.ofFn_succ',List.concat_eq_append,List.filterMap_append]
    change List.ofFn (allWordSubword (m+1) mask v) =
      ((List.ofFn fun i => (Fin.init mask i, Fin.init v i)).filterMap
        (fun t => if t.1 then some t.2 else none)) ++
      ([(mask (Fin.last m),v (Fin.last m))].filterMap
        (fun t => if t.1 then some t.2 else none))
    rw [← ih (Fin.init v) (Fin.init mask)]
    cases h : mask (Fin.last m)
    · rw [allWordSubword_list_false m v mask h]
      simp only [h,Bool.false_eq_true,ite_false,
        List.filterMap_cons,List.filterMap_nil,List.append_nil]
    · rw [allWordSubword_list_true m v mask h]
      simp only [h,ite_true,List.filterMap_cons,List.filterMap_nil]

/-- Choosing all labels recovers the original ordered word. -/
theorem allWordSubword_all {X : Type*} (m : ℕ) (v : Fin m → X) :
    List.ofFn (allWordSubword m (fun _ => true) v) = List.ofFn v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [allWordSubword_list_true m v _ rfl]
    change List.ofFn (allWordSubword m (fun _ => true) (Fin.init v)) ++ [v (Fin.last m)] = _
    rw [ih (Fin.init v),List.ofFn_succ',List.concat_eq_append]
    rfl

/-- A sublist is obtained from a labelled subset, even if the
entries of the original list coincide. -/
theorem allWordSubword_exists_of_sublist {X : Type*} (m : ℕ) (v : Fin m → X)
    (u : List X) (h : u.Sublist (List.ofFn v)) :
    ∃ mask, List.ofFn (allWordSubword m mask v) = u := by
  induction m generalizing u with
  | zero =>
    have hu : u = [] := List.sublist_nil.mp (by simpa only [List.ofFn_zero] using h)
    exact ⟨fun _ => false,hu.symm⟩
  | succ m ih =>
    rw [List.ofFn_succ',List.concat_eq_append] at h
    obtain ⟨u₀,u₁,rfl,h₀,h₁⟩ := List.sublist_append_iff.mp h
    obtain ⟨mask,hm⟩ := ih (Fin.init v) u₀ h₀
    rcases List.sublist_singleton.mp h₁ with rfl | rfl
    · refine ⟨Fin.snoc mask false,?_⟩
      rw [allWordSubword_list_false m v _ (Fin.snoc_last _ _),Fin.init_snoc,List.append_nil,hm]
    · refine ⟨Fin.snoc mask true,?_⟩
      rw [allWordSubword_list_true m v _ (Fin.snoc_last _ _),Fin.init_snoc,hm]

/-- Form the coefficient table by assigning a value to each labelled
subset. Its entries can depend on both the chosen subword and the
original labels. -/
@[expose] def allWordLabelledTable {B : Type*} :
    (m : ℕ) → ((Fin m → Bool) → B) → AllWordLabelledJet B m
  | 0, c => c (fun _ => false)
  | m+1, c =>
    ⟨allWordLabelledTable m (fun mask => c (Fin.snoc mask false)),
      allWordLabelledTable m (fun mask => c (Fin.snoc mask true))⟩

/-- Every labelled table entry is read at its specified mask. -/
theorem allWordLabelledTable_coeff {B : Type*} (m : ℕ)
    (c : (Fin m → Bool) → B) (mask : Fin m → Bool) :
    AllWordLabelledJet.coeff m mask (allWordLabelledTable m c) = c mask := by
  induction m with
  | zero =>
    have h : (fun _ : Fin 0 => false) = mask := funext fun i => i.elim0
    exact congrArg c h
  | succ m ih =>
    have h (b : Bool) (hb : mask (Fin.last m) = b) :
        Fin.snoc (Fin.init mask) b = mask := by rw [← hb,Fin.snoc_init_self]
    cases hb : mask (Fin.last m)
    · simp only [AllWordLabelledJet.coeff,allWordLabelledTable,hb,Bool.false_eq_true,
        ite_false,TrivSqZeroExt.fst_mk,ih,h false hb]
    · simp only [AllWordLabelledJet.coeff,allWordLabelledTable,hb,ite_true,TrivSqZeroExt.snd_mk,ih,h true hb]

/-- Every coordinate of the labelled jet is the unnormalized
derivative along the selected ordered word. -/
theorem allWordLabelledJet_coeff_eq_iteratedFDeriv
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (x : X) (m : ℕ) (v : Fin m → X) (mask : Fin m → Bool) (f : X → B)
    (hf : AnalyticAt ℂ f x) :
    AllWordLabelledJet.coeff m mask (allWordLabelledJet x m v f) =
      iteratedFDeriv ℂ (allWordSubwordLength m mask) f x (allWordSubword m mask v) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    let k := allWordSubwordLength m (Fin.init mask)
    let u := allWordSubword m (Fin.init mask) (Fin.init v)
    let L := ContinuousLinearMap.apply ℂ B (v (Fin.last m))
    let df (t : X) := L (fderiv ℂ f t)
    have hdf : AnalyticAt ℂ df x := (L.analyticAt _).comp hf.fderiv
    have he (j l : ℕ) (h : j = l) (u : Fin l → X) :
        iteratedFDeriv ℂ j f x (u ∘ Fin.cast h) = iteratedFDeriv ℂ l f x u := by
      subst l
      rfl
    cases hb : mask (Fin.last m)
    · rw [allWordSubword,dif_neg (by simp [hb]),he]
      simpa only [AllWordLabelledJet.coeff,allWordLabelledJet,hb,Bool.false_eq_true,
        ite_false,TrivSqZeroExt.fst_mk] using ih (Fin.init v) (Fin.init mask) f hf
    · rw [allWordSubword,dif_pos hb,he]
      have hDer := L.iteratedFDeriv_comp_left (i := k)
        (hf.fderiv.contDiffAt : ContDiffAt ℂ (k : ℕ) (fderiv ℂ f) x) le_rfl
      have h := ih (Fin.init v) (Fin.init mask) df hdf
      simp only [AllWordLabelledJet.coeff,allWordLabelledJet,hb,ite_true,TrivSqZeroExt.snd_mk]
      change AllWordLabelledJet.coeff m (Fin.init mask)
        (allWordLabelledJet x m (Fin.init v) df) = iteratedFDeriv ℂ (k+1) f x
          (Fin.snoc u (v (Fin.last m)))
      rw [h,iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
      exact congrArg (fun G : ContinuousMultilinearMap ℂ (fun _ : Fin k => X) B => G u) hDer

/-- The labelled coordinates determine the coefficient table. -/
theorem allWordLabelledJet_ext {B : Type*} (m : ℕ) {a b : AllWordLabelledJet B m}
    (h : ∀ mask, AllWordLabelledJet.coeff m mask a = AllWordLabelledJet.coeff m mask b) :
    a = b := by
  induction m with
  | zero => exact h (fun _ => false)
  | succ m ih =>
    apply TrivSqZeroExt.ext
    · apply ih
      intro mask
      simpa only [AllWordLabelledJet.coeff,Fin.snoc_last,Fin.init_snoc,
        Bool.false_eq_true,ite_false] using h (Fin.snoc mask false)
    · apply ih
      intro mask
      simpa only [AllWordLabelledJet.coeff,Fin.snoc_last,Fin.init_snoc,ite_true]
        using h (Fin.snoc mask true)

/-- A signed sum in each labelled coordinate gives one signed sum in
the coefficient algebra. -/
theorem allWordLabelledJet_hasSum_of_coeff
    {I B : Type*} [NormedRing B] (m : ℕ) (a : I → AllWordLabelledJet B m)
    (b : AllWordLabelledJet B m)
    (h : ∀ mask, HasSum (fun i => AllWordLabelledJet.coeff m mask (a i))
      (AllWordLabelledJet.coeff m mask b)) :
    HasSum a b := by
  induction m with
  | zero => exact h (fun _ => false)
  | succ m ih =>
    let A (i : I) : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := a i
    let B₀ : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := b
    have hf : HasSum (fun i => (A i).fst) B₀.fst := by
      apply ih
      intro mask
      simpa only [A,B₀,AllWordLabelledJet.coeff,Fin.snoc_last,Fin.init_snoc,
        Bool.false_eq_true,ite_false] using h (Fin.snoc mask false)
    have hs : HasSum (fun i => (A i).snd) B₀.snd := by
      apply ih
      intro mask
      simpa only [A,B₀,AllWordLabelledJet.coeff,Fin.snoc_last,Fin.init_snoc,ite_true]
        using h (Fin.snoc mask true)
    have he (z : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m)) :
        TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr z.snd = z := by
      apply TrivSqZeroExt.ext <;> simp
    have hs' : HasSum A B₀ := by
      simpa only [he] using (TrivSqZeroExt.hasSum_inl _ hf).add (TrivSqZeroExt.hasSum_inr _ hs)
    exact hs'

end TiltedIsing.Impl.RG.Packet3

