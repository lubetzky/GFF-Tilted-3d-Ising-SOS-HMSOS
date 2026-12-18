-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.JetKernelUntrimmedSeries
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCanonicalTest
import TiltedIsing.Impl.RG.JetKernelInputEvaluation
import TiltedIsing.Impl.Tetris.CompatibleFamily
import Mathlib.Tactic

/-! # Summation over the ordered prepared children of a branching fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal Topology

private theorem hasSum_apply_child_sums {n : ℕ} {I : Fin n → Type}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F)
    (V : ∀ i, I i → E) (hV : ∀ i, Summable fun a => ‖V i a‖) :
    let P (a : ∀ i, I i) := M (fun i => V i (a i))
    Summable (fun a => ‖P a‖) ∧ HasSum P (M fun i => ∑' a, V i a) := by
  classical
  intro P
  let A (i : Fin n) (a : I i) := ENNReal.ofReal ‖V i a‖
  have hm : (∑' a : ∀ i, I i, ENNReal.ofReal ‖P a‖) < ⊤ := by
    calc
      _ ≤ ∑' a : ∀ i, I i, ENNReal.ofReal ‖M‖ * ∏ i, A i (a i) := by
        apply ENNReal.tsum_le_tsum
        intro a
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg (V i (a i))),
          ← ENNReal.ofReal_mul (norm_nonneg M)]
        exact ENNReal.ofReal_le_ofReal (M.le_opNorm _)
      _ = ENNReal.ofReal ‖M‖ * ∏ i, ∑' a, A i a := by
        rw [ENNReal.tsum_mul_left, TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.prod_lt_top (fun i _ => (hV i).tsum_ofReal_lt_top))
  have hs : Summable (fun a => ‖P a‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.summable_toReal (ne_of_lt hm)
  refine ⟨hs, ?_⟩
  let balls (t : ∀ i, Finset (I i)) := Fintype.piFinset t
  have hballs : Tendsto balls atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro s
    refine ⟨fun i => s.image (fun a => a i), fun t ht a ha => ?_⟩
    exact Fintype.mem_piFinset.mpr (fun i => ht i (Finset.mem_image_of_mem _ ha))
  have hcoord (i : Fin n) : Tendsto (fun t : ∀ i, Finset (I i) => t i) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro s
    refine ⟨Function.update (fun j => ∅) i s, fun t ht => ?_⟩
    simpa only [Function.update_self] using ht i
  have hchildren : Tendsto (fun t : ∀ i, Finset (I i) => fun i => ∑ a ∈ t i, V i a)
      atTop (𝓝 (fun i => ∑' a, V i a)) := tendsto_pi_nhds.mpr (fun i =>
        (hV i).of_norm.hasSum.comp (hcoord i))
  have hf : Tendsto (fun t : ∀ i, Finset (I i) => ∑ a ∈ balls t, P a)
      atTop (𝓝 (M fun i => ∑' a, V i a)) := by
    convert (M.cont.tendsto _).comp hchildren using 1
    funext t
    exact (M.toMultilinearMap.map_sum_finset V t).symm
  have he := tendsto_nhds_unique (hs.of_norm.hasSum.comp hballs) hf
  exact he ▸ hs.of_norm.hasSum

private theorem lowForm_hasSum_of_inputChart {p : Fin 2 → ℝ × ℝ} {I : Type}
    (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (Y : I → JetKernelFiniteInputSpace p Q) (hAbs : Summable fun i => ‖Y i‖)
    {X : JetKernelFiniteInputSpace p Q} (hSum : HasSum Y X)
    {L : ℝ} (n : ℕ) (φ : JetLowFamily L (n + 2)) (hφ : φ.SummableFirst) :
    HasSum (fun i => (Y i).val.lowForm n φ) (X.val.lowForm n φ) := by
  have hY : (∑' i, (Y i).val.normAt Q.κ Q.ρ Q.s) < ⊤ := by
    simp_rw [jetKernelFiniteInputSpace_norm_eq Q]
    exact hAbs.tsum_ofReal_lt_top
  have hform := GMT17NativeShell.lowForm_sectorMass_bound (fun i => (Y i).val)
    hκ Q.rho_pos Q.scale_pos hY n φ hφ
  have hout : JetKernel.tsum (fun i => (Y i).val) = X.val := by
    rw [← jetKernelInputChart_tsum_kernel Q Y hAbs, hSum.tsum_eq]
  have H := hform.of_norm.hasSum
  rwa [← JetKernel.lowForm_tsum_of_norms _ hκ Q.rho_pos Q.scale_pos hY n φ hφ, hout] at H

private theorem lowForm_hasSum_of_multilinear_chart
    {p : Fin 2 → ℝ × ℝ} {Q Q' : JetKernelTreeNormParameters} {s : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin s => JetKernelFiniteInputSpace p Q)
      (JetKernelFiniteInputSpace p Q'))
    (F : (Fin s → JetKernel p) → JetKernel p)
    (hM : ∀ X : Fin s → JetKernelFiniteInputSpace p Q, (M X).val = F (fun i => (X i).val))
    (hκ : 0 ≤ Q'.κ) {I : Fin s → Type} (K : ∀ i, I i → JetKernel p)
    (hK : ∀ i, (∑' v, (K i v).normAt Q.κ Q.ρ Q.s) < ⊤)
    {L : ℝ} (n : ℕ) (φ : JetLowFamily L (n + 2)) (hφ : φ.SummableFirst) :
    HasSum (fun u : ∀ i, I i => (F (fun i => K i (u i))).lowForm n φ)
      ((F fun i => JetKernel.tsum (K i)).lowForm n φ) := by
  let V (i : Fin s) (v : I i) : JetKernelFiniteInputSpace p Q :=
    ⟨K i v, (ENNReal.le_tsum v).trans_lt (hK i)⟩
  have hV (i : Fin s) : Summable fun v => ‖V i v‖ := by
    change Summable (fun v => ((K i v).normAt Q.κ Q.ρ Q.s).toReal)
    exact ENNReal.summable_toReal (ne_of_lt (hK i))
  let Y (u : ∀ i, I i) : JetKernelFiniteInputSpace p Q' := M (fun i => V i (u i))
  have hChart : Summable (fun u => ‖Y u‖) ∧ HasSum Y (M fun i => ∑' v, V i v) :=
    hasSum_apply_child_sums M V hV
  have hchild (i : Fin s) : (∑' v, V i v).val = JetKernel.tsum (K i) :=
    jetKernelInputChart_tsum_kernel Q (V i) (hV i)
  have H := lowForm_hasSum_of_inputChart Q' hκ Y hChart.1 hChart.2 n φ hφ
  have hX : (M (fun i => ∑' v, V i v)).val = F (fun i => JetKernel.tsum (K i)) :=
    (hM _).trans (congrArg F (funext hchild))
  rw [hX] at H
  exact H.congr_fun (fun u => congrArg (fun W => W.lowForm n φ) (hM (fun i => V i (u i))).symm)

private theorem branchFibre_vertex_at_one
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (k : ℕ) (a : JetKernelOneStepColorDatum (k + 2))
    (X : Fin (k + 2) → JetKernelFiniteInputSpace p Q) :
    let M := S.vertexUntrimmedContinuous Q hκ 0 1 (by norm_num) (by simp)
      (by simpa using hreserve) (r := k + 1) (by omega) a
    (M X).val = (JetKernel.oneStepColorContraction g (k + 2) a (fun i => (X i).val)).smul
      (((k + 2).factorial : ℂ)⁻¹) := by
  intro M
  change S.vertexNormalized Q a 1 X = _
  rw [S.vertexNormalized_apply]
  apply JetKernel.ext_value
  funext m α x
  simp only [JetKernel.normalize, inv_one, one_pow, one_mul]

private theorem branchFibre_hasSum_oneDatum_of_childMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (k : ℕ) (a : JetKernelOneStepColorDatum (k + 2))
    {I : Fin (k + 2) → Type} (K : ∀ i, I i → JetKernel p)
    (hK : ∀ i, (∑' v, (K i v).normAt Q.κ Q.ρ Q.s) < ⊤)
    {L : ℝ} (n : ℕ) (φ : JetLowFamily L (n + 2)) (hφ : φ.SummableFirst) :
    let f (V : Fin (k + 2) → JetKernel p) := (JetKernel.oneStepColorContraction g
      (k + 2) a V).smul (((k + 2).factorial : ℂ)⁻¹)
    HasSum (fun u : ∀ i, I i => (f (fun i => K i (u i))).lowForm n φ)
      ((f fun i => JetKernel.tsum (K i)).lowForm n φ) := by
  intro f
  let M := S.vertexUntrimmedContinuous Q hκ 0 1 (by norm_num) (by simp)
    (by simpa using hreserve) (r := k + 1) (by omega) a
  have hM (X : Fin (k + 2) → JetKernelFiniteInputSpace p Q) :
      (M X).val = f (fun i => (X i).val) := branchFibre_vertex_at_one Q S hκ hreserve k a X
  exact lowForm_hasSum_of_multilinear_chart M f hM hκ K hK n φ hφ

end TiltedIsing.Impl.Reference.GMT17Printed
