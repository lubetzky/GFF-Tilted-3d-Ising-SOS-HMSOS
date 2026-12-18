-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Labelled derivatives of the based logarithm through exhaustion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

/-- Each block in the higher chain rule keeps the labels in their
original relative order. Convergence of the derivatives on those
blocks suffices for convergence of the composed word derivative. -/
theorem allWord_iteratedFDeriv_comp_tendsto_of_subwords
    {ι X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {l : Filter ι} {x : X} (f : ι → X → Y) (F : X → Y) (g : Y → Z)
    (hf : ∀ᶠ i in l, AnalyticAt ℂ (f i) x) (hF : AnalyticAt ℂ F x)
    (hg : AnalyticAt ℂ g (F x))
    (hValue : Tendsto (fun i => f i x) l (𝓝 (F x)))
    (n : ℕ) (v : Fin n → X)
    (hSub : ∀ (c : OrderedFinpartition n) (j : Fin c.length),
      Tendsto (fun i => iteratedFDeriv ℂ (c.partSize j) (f i) x (v ∘ c.emb j)) l
        (𝓝 (iteratedFDeriv ℂ (c.partSize j) F x (v ∘ c.emb j)))) :
    Tendsto (fun i => iteratedFDeriv ℂ n (g ∘ f i) x v) l
      (𝓝 (iteratedFDeriv ℂ n (g ∘ F) x v)) := by
  let part (H : X → Y) (c : OrderedFinpartition n) :=
    iteratedFDeriv ℂ c.length g (H x)
      (fun j => iteratedFDeriv ℂ (c.partSize j) H x (v ∘ c.emb j))
  have hPart (c : OrderedFinpartition n) :
      Tendsto (fun i => part (f i) c) l (𝓝 (part F c)) := by
    have hDg : ContDiffAt ℂ ⊤ g (F x) := hg.contDiffAt
    have hOuter := (hDg.continuousAt_iteratedFDeriv (k := c.length) le_top).tendsto.comp hValue
    have hInner : Tendsto
        (fun i j => iteratedFDeriv ℂ (c.partSize j) (f i) x (v ∘ c.emb j)) l
        (𝓝 (fun j => iteratedFDeriv ℂ (c.partSize j) F x (v ∘ c.emb j))) :=
      tendsto_pi_nhds.mpr (hSub c)
    exact (continuous_eval.tendsto _).comp (hOuter.prodMk_nhds hInner)
  have hFormula (H : X → Y) (hH : AnalyticAt ℂ H x) (hgH : AnalyticAt ℂ g (H x)) :
      iteratedFDeriv ℂ n (g ∘ H) x v = ∑ c : OrderedFinpartition n, part H c := by
    have hd : ContDiffAt ℂ ⊤ H x := hH.contDiffAt
    have he : ContDiffAt ℂ ⊤ g (H x) := hgH.contDiffAt
    rw [iteratedFDeriv_comp he hd le_top]
    simp only [FormalMultilinearSeries.taylorComp, sum_apply,
      FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
      OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, part]
  rw [hFormula F hF hg]
  refine (tendsto_finsetSum Finset.univ (fun c _ => hPart c)).congr' ?_
  filter_upwards [hf, hValue.eventually hg.eventually_analyticAt] with i hi hgi
  exact (hFormula (f i) hi hgi).symm

/-- At a nonzero finite-window normalization, convergence of the value
and the derivatives on the labelled subwords passes through the based
logarithm at every positive length. The normalization may vary with
the window and uses that window's own value at the centre. -/
theorem allWord_basedLog_iteratedFDeriv_tendsto_of_subwords
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {l : Filter ι} {x : X} (f : ι → X → ℂ) (F : X → ℂ)
    (hf : ∀ᶠ i in l, AnalyticAt ℂ (f i) x) (hF : AnalyticAt ℂ F x)
    (h₀ : F x ≠ 0) (hValue : Tendsto (fun i => f i x) l (𝓝 (F x)))
    (n : ℕ) (v : Fin n → X)
    (hSub : ∀ (c : OrderedFinpartition n) (j : Fin c.length),
      Tendsto (fun i => iteratedFDeriv ℂ (c.partSize j) (f i) x (v ∘ c.emb j)) l
        (𝓝 (iteratedFDeriv ℂ (c.partSize j) F x (v ∘ c.emb j)))) :
    Tendsto (fun i => iteratedFDeriv ℂ n (fun t => Complex.log (f i t / f i x)) x v) l
      (𝓝 (iteratedFDeriv ℂ n (fun t => Complex.log (F t / F x)) x v)) := by
  let pair (H : X → ℂ) (t : X) := (H t,H x)
  let logRatio (z : ℂ × ℂ) := Complex.log (z.1 / z.2)
  have hLog : AnalyticAt ℂ logRatio (pair F x) := by
    have ha : AnalyticAt ℂ (fun z : ℂ × ℂ => z.1 / z.2) (pair F x) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).div
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _) h₀
    apply ha.clog
    simpa only [pair, div_self h₀] using Complex.one_mem_slitPlane
  have hPair (H : X → ℂ) (hh : AnalyticAt ℂ H x) :
      AnalyticAt ℂ (pair H) x :=
    hh.prod analyticAt_const
  have hDeriv (H : X → ℂ) (hh : AnalyticAt ℂ H x) (k : ℕ) (hk : 0 < k)
      (u : Fin k → X) :
      iteratedFDeriv ℂ k (pair H) x u = (iteratedFDeriv ℂ k H x u,0) := by
    have hHd : ContDiffAt ℂ ⊤ H x := hh.contDiffAt
    have hconst : ContDiffAt ℂ ⊤ (fun _ : X => H x) x := contDiffAt_const
    unfold pair
    rw [iteratedFDeriv_prodMk hHd hconst le_top, iteratedFDeriv_const_of_ne hk.ne']
    rfl
  have hSub' (c : OrderedFinpartition n) (j : Fin c.length) :
      Tendsto (fun i => iteratedFDeriv ℂ (c.partSize j) (pair (f i)) x (v ∘ c.emb j)) l
        (𝓝 (iteratedFDeriv ℂ (c.partSize j) (pair F) x (v ∘ c.emb j))) := by
    rw [hDeriv F hF _ (c.partSize_pos j)]
    refine ((hSub c j).prodMk_nhds tendsto_const_nhds).congr' ?_
    filter_upwards [hf] with i hi
    exact (hDeriv (f i) hi _ (c.partSize_pos j) _).symm
  exact allWord_iteratedFDeriv_comp_tendsto_of_subwords (fun i => pair (f i)) (pair F)
    logRatio (hf.mono (fun i hi => hPair (f i) hi)) (hPair F hF) hLog
    (hValue.prodMk_nhds hValue) n v hSub'

end TiltedIsing.Impl.RG.Packet3

