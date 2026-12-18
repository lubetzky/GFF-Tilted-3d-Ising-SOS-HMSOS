-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilDatumReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksColorDerivative
public import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-! # Signed differential of a datum with joint primitive variations -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- Differentiating the actual selected signed Wick datum replaces each
ordered child in turn and adds the covariance derivative. The latter
uses the signed tree-line and Gram-cofactor insertions. This is the
single-vertex derivative used in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem exists_hasFDerivAt_signedPencilDatum
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ))
    (hd : 0 < d) {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (R : ℝ) (hR : 0 < R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E)
    (θ : E → ℂ) (K : E → Fin (r + 1) → JetKernelFiniteInputSpace p Q)
    (hθ : DifferentiableOn ℂ θ U) (hK : DifferentiableOn ℂ K U)
    (x : E) (dθ : E →L[ℂ] ℂ) (dK : E →L[ℂ] (Fin (r + 1) → JetKernelFiniteInputSpace p Q))
    (hx : θ x = 0) (hdθ : HasFDerivAt θ dθ x) (hdK : HasFDerivAt K dK x) :
    let P := coefficientRgPretrimParameters
      { Q with ρ := Q.ρ * R, rho_pos := mul_pos Q.rho_pos hR }
    ∃ (F : E → JetKernelTreeFullSpace p P) (dF : E →L[ℂ] JetKernelTreeFullSpace p P),
      DifferentiableOn ℂ F U ∧ HasFDerivAt F dF x ∧
      (∀ y, (F y).val = jetPropagatorMarkNormalizedDatum a g dg (fun i => (K y i).val) 1 (θ y)) ∧
      ∀ v (n : ℕ) (α : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → ℤ × ℤ),
        (dF v).val.value (n + 2) α y =
          dθ v * signedCovarianceDatumCoefficient a g dg Q.s cΓ
            (fun i => (K x i).val) (n + 2) α y +
          (∑ i, S.vertexNormalized Q a 1 (Function.update (K x) i (dK v i))).value (n + 2) α y := by
  classical
  intro P
  let I := Fin (r + 1) → JetKernelFiniteInputSpace p Q
  obtain ⟨G, hG, hGval⟩ := exists_differentiableOn_pencilDatum_with_degreeWeight Q S T hd a 1 one_ne_zero R hR
    (Set.univ : Set (ℂ × I)) Prod.fst Prod.snd differentiable_fst.differentiableOn
    differentiable_snd.differentiableOn
  have hg : Differentiable ℂ G := differentiableOn_univ.mp hG
  let L := fderiv ℂ G (0, K x)
  have hL : HasFDerivAt G L (0, K x) := (hg (0, K x)).hasFDerivAt
  let F := fun y => G (θ y, K y)
  let dF := L.comp (dθ.prod dK)
  have hF : HasFDerivAt F dF x := by
    have hp := hdθ.prodMk hdK
    have hL' : HasFDerivAt G L (θ x, K x) := hx.symm ▸ hL
    exact hL'.comp x hp
  refine ⟨F, dF, hg.comp_differentiableOn (hθ.prodMk hK), hF,
    fun y => hGval (θ y, K y), ?_⟩
  intro v n α y
  let ev := jetKernelTreeFullCoefficientCLM (p := p) P n α y
  have ht : HasDerivAt (fun t : ℂ => G (t, K x)) (L (1, 0)) 0 := by
    exact hL.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const 0 (K x)))
  have hcov := normalizedDatum_hasDerivAt_signedCovarianceCoefficient a g dg Q.κ Q.ρ Q.s
    c₁ cΓ d S T hd Q.rho_pos (fun i => (K x i).val) (fun i => (K x i).property) (n + 2) α y
  have hcov' : HasDerivAt (fun t : ℂ => ev (G (t, K x)))
      (signedCovarianceDatumCoefficient a g dg Q.s cΓ
        (fun i => (K x i).val) (n + 2) α y) 0 := by
    convert hcov using 1
    funext t
    exact congrArg (fun V : JetKernel p => V.value (n + 2) α y) (hGval (t, K x))
  have hcovEq := (ev.hasFDerivAt.comp_hasDerivAt 0 ht).unique hcov'
  have hpartial : HasFDerivAt (fun z : E => G (0, K z))
      (L.comp ((0 : E →L[ℂ] ℂ).prod dK)) x :=
    hL.comp x ((hasFDerivAt_const (0 : ℂ) x).prodMk hdK)
  obtain ⟨M, hM⟩ := exists_continuousFullDatum_with_degreeWeight Q S a 1 one_ne_zero R hR
  let B := fun z => M (K z)
  let dB := (M.linearDeriv (K x)).comp dK
  have hB : HasFDerivAt B dB x := (M.hasFDerivAt (x := K x)).comp x hdK
  have hdB (v : E) : (dB v).val =
      ∑ i, S.vertexNormalized Q a 1 (Function.update (K x) i (dK v i)) := by
    change (M.linearDeriv (K x) (dK v)).val = _
    rw [ContinuousMultilinearMap.linearDeriv_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl (fun i _ => hM _)
  have hBG : B = fun z => G (0, K z) := by
    funext z
    apply Subtype.ext
    change (M (K z)).val = _
    rw [hM, hGval (0, K z), S.vertexNormalized_apply]
    unfold jetPropagatorMarkNormalizedDatum
    have hv : (g.perturb dg 0).value = g.value := by
      funext l m
      change g.value l m + 0 * dg.value l m = g.value l m
      simp
    have he : g.perturb dg 0 = g := by
      generalize g.perturb dg 0 = g' at hv ⊢
      cases g'
      cases g
      cases hv
      rfl
    rw [he]
  rw [hBG] at hB
  have hbEq := hpartial.unique hB
  have hsplit : (dθ v, dK v) = dθ v • ((1 : ℂ), (0 : I)) + (0, dK v) := by
    ext <;> simp
  change ev (L (dθ v, dK v)) = _
  rw [hsplit, map_add, map_smul, map_add, map_smul, hcovEq]
  have he : L (0, dK v) = dB v := congrArg (fun M : E →L[ℂ] JetKernelTreeFullSpace p P => M v) hbEq
  rw [he]
  change _ * _ + (dB v).val.value (n + 2) α y = _
  rw [hdB]

end TiltedIsing.Impl.RG.Packet3
