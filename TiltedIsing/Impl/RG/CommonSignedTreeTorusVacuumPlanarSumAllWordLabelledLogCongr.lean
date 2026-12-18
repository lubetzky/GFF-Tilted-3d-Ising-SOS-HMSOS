-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledJet
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBasedLogLimit
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn

/-! # Based logarithms determined by the labelled subword coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

private theorem allWord_listOfFn_sublist_of_orderEmbedding
    {X : Type*} {k n : ℕ} (e : Fin k ↪o Fin n) (v : Fin n → X) :
    (List.ofFn (v ∘ e)).Sublist (List.ofFn v) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let a : Fin (List.ofFn (v ∘ e)).length ≃o Fin k := Fin.castOrderIso List.length_ofFn
  let b : Fin n ≃o Fin (List.ofFn v).length := Fin.castOrderIso List.length_ofFn.symm
  refine ⟨(a.toOrderEmbedding.trans e).trans b.toOrderEmbedding,?_⟩
  intro i
  simp only [List.get_ofFn, RelEmbedding.trans_apply, Function.comp_apply]
  change v (e (Fin.cast List.length_ofFn i)) =
    v (Fin.cast List.length_ofFn (Fin.cast List.length_ofFn.symm (e (Fin.cast List.length_ofFn i))))
  rw [Fin.cast_cast,Fin.cast_eq_self]

private theorem allWord_sourceDirectionalDerivative_append
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u v : List X) (f : X → ℂ) :
    sourceDirectionalDerivative (u ++ v) f =
      sourceDirectionalDerivative u (sourceDirectionalDerivative v f) := by
  induction u with
  | nil => rfl
  | cons t u ih => simp only [List.cons_append,sourceDirectionalDerivative,ih]

private theorem allWord_subword_has_labelledCoefficient
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (m : ℕ) (v : Fin m → X) (u : List X) (h : u.Sublist (List.ofFn v)) :
    ∃ mask : Fin m → Bool, ∀ f : X → ℂ,
      AllWordLabelledJet.coeff m mask (allWordLabelledJet x m v f) =
        sourceDirectionalDerivative u f x := by
  induction m generalizing u with
  | zero =>
    have hu : u = [] := List.sublist_nil.mp (by simpa only [List.ofFn_zero] using h)
    subst u
    exact ⟨fun _ => false,fun _ => rfl⟩
  | succ m ih =>
    have h' : u.Sublist (List.ofFn (Fin.init v) ++ [v (Fin.last m)]) := by
      rw [List.ofFn_succ',List.concat_eq_append] at h
      exact h
    obtain ⟨u₀,u₁,rfl,h₀,h₁⟩ := List.sublist_append_iff.mp h'
    obtain ⟨mask,hm⟩ := ih (Fin.init v) u₀ h₀
    rcases List.sublist_singleton.mp h₁ with rfl | rfl
    · refine ⟨Fin.snoc mask false,?_⟩
      intro f
      simpa only [AllWordLabelledJet.coeff,allWordLabelledJet,Fin.snoc_last,Fin.init_snoc,
        Bool.false_eq_true,ite_false,List.append_nil,TrivSqZeroExt.fst_mk] using hm f
    · refine ⟨Fin.snoc mask true,?_⟩
      intro f
      let df (t : X) := fderiv ℂ f t (v (Fin.last m))
      have he := allWord_sourceDirectionalDerivative_append u₀ [v (Fin.last m)] f
      rw [he]
      simpa only [AllWordLabelledJet.coeff,allWordLabelledJet,Fin.snoc_last,Fin.init_snoc,
        ite_true,sourceDirectionalDerivative,df,TrivSqZeroExt.snd_mk] using hm df

/-- Equal full labelled jets give equal based-log derivatives in the
whole word. Each partition block of the higher chain rule is read on
the same labelled subset on the two sides. -/
theorem allWord_basedLog_iteratedFDeriv_eq_of_labelledJet_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (m : ℕ) (v : Fin m → X) (f g : X → ℂ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (h₀ : g x ≠ 0)
    (h : allWordLabelledJet x m v f = allWordLabelledJet x m v g) :
    iteratedFDeriv ℂ m (fun t => Complex.log (f t / f x)) x v =
      iteratedFDeriv ℂ m (fun t => Complex.log (g t / g x)) x v := by
  have hSub (u : List X) (hu : u.Sublist (List.ofFn v)) :
      sourceDirectionalDerivative u f x = sourceDirectionalDerivative u g x := by
    obtain ⟨mask,hm⟩ := allWord_subword_has_labelledCoefficient x m v u hu
    exact (hm f).symm.trans ((congrArg (AllWordLabelledJet.coeff m mask) h).trans (hm g))
  have hValue : f x = g x := hSub [] (List.nil_sublist _)
  have hBlock (c : OrderedFinpartition m) (j : Fin c.length) :
      iteratedFDeriv ℂ (c.partSize j) f x (v ∘ c.emb j) =
        iteratedFDeriv ℂ (c.partSize j) g x (v ∘ c.emb j) := by
    rw [← sourceDirectionalDerivative_ofFn hf, ← sourceDirectionalDerivative_ofFn hg]
    exact hSub _ (allWord_listOfFn_sublist_of_orderEmbedding (OrderEmbedding.ofStrictMono (c.emb j) (c.emb_strictMono j)) v)
  have hValue' : Tendsto (fun _ : Unit => f x) (pure ()) (𝓝 (g x)) := by
    rw [hValue]
    exact tendsto_const_nhds
  have hLimit := allWord_basedLog_iteratedFDeriv_tendsto_of_subwords
    (l := pure ()) (fun _ : Unit => f) g (Eventually.of_forall fun _ => hf)
    hg h₀ hValue' m v (fun c j => by
      rw [hBlock c j]
      exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds hLimit

end TiltedIsing.Impl.RG.Packet3

