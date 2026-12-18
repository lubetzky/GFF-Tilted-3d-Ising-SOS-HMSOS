-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CanonicalShortWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedTaylorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOrdinaryTrim
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOrdinaryTrim
import TiltedIsing.Impl.RG.JetKernelOrderedAbsoluteSums
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic

/-! # Joint exhaustion of the ordinary quadratic sample in an ordered test -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter
open scoped Topology

/-- The quadratic Taylor summand at its original input and sampled output.
The derivative-sector test precedes evaluation at the output. -/
@[expose] noncomputable def physicalT3OrdinaryQuadraticSample [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (K : Raw) (a : Fin 2 → JetLeg)
    (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) (xy : Pt × Pt) : ℂ :=
  if (∑ i, (b i).order) < 2 ∧ m.order = 2 - ∑ i, (b i).order ∧
      (a 0).2 = b 0 ∧ (a 1).2.val = (b 1).val + m.val then
    K 2 (fun i => ((a i).1, b i)) ![0, xy.1] * jetTaylorMonomial xy.1 m *
      (m.order.factorial : ℂ) * jetTaylorSampling D k m.order xy.1 xy.2
  else 0

private theorem ordinaryQuadraticSample_summable [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 2 → JetLeg) (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex)
    (test : Pt → ℂ) {M : ℝ} (hM : 0 ≤ M) (htest : ∀ y, ‖test y‖ ≤ M) :
    Summable (fun xy : Pt × Pt => ‖physicalT3OrdinaryQuadraticSample D k K.value a b m xy *
      test xy.2‖) := by
  let A (x : Pt) := K.value 2 (fun i => ((a i).1, b i)) ![0, x] *
    jetTaylorMonomial x m * (m.order.factorial : ℂ)
  have hA : Summable (fun x => ‖A x‖) := by
    simpa only [A, norm_mul] using
      (hK.quadratic_monomial_summable hκ hρ hs (fun i => ((a i).1, b i)) m).mul_right
        ‖(m.order.factorial : ℂ)‖
  unfold physicalT3OrdinaryQuadraticSample
  split
  · exact jetTaylorSampling_joint_summable D k m.order hd A hA test M hM htest
  · simp only [zero_mul, norm_zero]
    exact summable_zero

private theorem ordinaryQuadraticSample_cutoff_eq [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (K : Raw) (a : Fin 2 → JetLeg)
    (ha : jetIrrelevantWord a ∧ jetWordOrder a = 2) (W : Finset Pt) (y : Pt) :
    physicalT3PlaneOrdinaryTrimRelative ⟨W, ∅⟩ D k K 1 a (jetQuadraticRelativeEquiv.symm y) =
      ∑ b, ∑ m, ∑ x ∈ W, physicalT3OrdinaryQuadraticSample D k K a b m (x, y) := by
  simp only [physicalT3PlaneOrdinaryTrimRelative, ite_eq_left ha, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_coe_sort W]
  apply Finset.sum_congr rfl
  intro x _
  simp only [quadraticTerm, PhysicalT3PlaneLinearTerm.eval, physicalT3OrdinaryQuadraticSample]
  change (if _ then _ else _) * _ = _
  have hy : (jetQuadraticRelativeEquiv.symm y).val 1 = y := rfl
  rw [hy]
  split_ifs with h
  · ring
  · exact zero_mul _

/-- The independently truncated input and sample positions of the actual
ordinary Taylor coefficient may exhaust jointly inside any bounded ordered
output test. The joint absolute series retains the input derivative word and
Taylor order before either position is summed. -/
theorem physicalT3_ordinaryQuadraticSampleReadout_tendsto_of_finiteAt [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 2 → JetLeg) (test : Pt → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (htest : ∀ y, ‖test y‖ ≤ M) :
    Tendsto (fun W : Finset Pt × Finset Pt =>
      ∑ y ∈ W.2, physicalT3PlaneOrdinaryTrimRelative ⟨W.1, ∅⟩ D k K.value 1 a
        (jetQuadraticRelativeEquiv.symm y) * test y)
      atTop (𝓝 (∑' y, K.trimRelativeCoefficients D k 1 a (jetQuadraticRelativeEquiv.symm y) *
        test y)) := by
  by_cases ha : jetIrrelevantWord a ∧ jetWordOrder a = 2
  · let row (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) (xy : Pt × Pt) :=
      physicalT3OrdinaryQuadraticSample D k K.value a b m xy * test xy.2
    have hrow (b) (m) : Summable (row b m) :=
      (ordinaryQuadraticSample_summable K hK hκ hρ hs D k hd a b m test hM htest).of_norm
    have hfinite (W : Finset Pt × Finset Pt) :
        (∑ y ∈ W.2, physicalT3PlaneOrdinaryTrimRelative ⟨W.1, ∅⟩ D k K.value 1 a
          (jetQuadraticRelativeEquiv.symm y) * test y) =
        ∑ b, ∑ m, ∑ xy ∈ W.1 ×ˢ W.2, row b m xy := by
      simp only [ordinaryQuadraticSample_cutoff_eq D k K.value a ha, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_product, Finset.sum_comm]
    have hcoeff (y : Pt) :
        K.trimRelativeCoefficients D k 1 a (jetQuadraticRelativeEquiv.symm y) * test y =
          ∑ b, ∑ m, ∑' x, row b m (x, y) := by
      simp only [JetKernel.trimRelativeCoefficients, ite_eq_left ha, JetKernel.quadraticTrimCoefficient,
        Finset.sum_mul, row, physicalT3OrdinaryQuadraticSample]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro m _
      have hy : (jetQuadraticRelativeEquiv.symm y).val 1 = y := rfl
      rw [hy]
      split_ifs <;> simp only [tsum_zero, zero_mul, tsum_mul_right]
    have hy (b) (m) : Summable (fun y => ∑' x, row b m (x, y)) :=
      (hrow b m).prod_symm.prod
    have htotal :
        (∑' y, K.trimRelativeCoefficients D k 1 a (jetQuadraticRelativeEquiv.symm y) * test y) =
          ∑ b, ∑ m, ∑' xy, row b m xy := by
      simp only [hcoeff, Summable.tsum_finsetSum (fun b _ =>
        summable_sum (s := Finset.univ) (fun m _ => hy b m)),
        Summable.tsum_finsetSum (fun m _ => hy _ m)]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro m _
      exact ((hrow b m).prod_symm.tsum_prod).symm.trans
        ((Equiv.prodComm Pt Pt).tsum_eq (row b m))
    simp only [hfinite, htotal]
    exact tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun m _ =>
      (hrow b m).hasSum.comp tendsto_finsetProd_atTop
  · simp only [physicalT3PlaneOrdinaryTrimRelative, JetKernel.trimRelativeCoefficients,
      ite_eq_right ha, zero_mul, Finset.sum_const_zero, tsum_zero]
    exact tendsto_const_nhds

end TiltedIsing.Impl.RG.Packet3

