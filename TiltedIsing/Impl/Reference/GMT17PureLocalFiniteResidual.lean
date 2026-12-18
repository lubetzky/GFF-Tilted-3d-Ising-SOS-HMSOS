-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBetaEstimate

/-!
# Finite-volume local remainder and residual

For the finite-volume comparison, split the subtraction at the
limiting jets into the remainder at the finite readouts and a local
polynomial whose coefficients are differences of finite and limiting
readouts. The readout construction is in GMT20 Eq. (6.37) and Appendix B
(arXiv:1904.07526), as used in §5.4.1 [`sec:infrared-scales`].
-/

@[expose] public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock

variable (c0 : ℝ)

/-- Componentwise difference of the three local readouts. -/
def localValuesDifference (r s : LocalValues) : LocalValues :=
  ⟨r.nu - s.nu, r.grad - s.grad, r.quartic - s.quartic⟩

/-- Reinsert local readouts as an external polynomial. -/
noncomputable def localValuesPolynomial (L : ℝ) (r : LocalValues) : Alg (irDim c0 L) :=
  localQuadratic c0 L r.nu r.grad + r.quartic • localQuartic c0 L

/-- Finite readouts commute with subtraction. -/
theorem finiteLocalValues_sub (L : ℝ) (V W : Alg (irDim c0 L)) :
    finiteLocalValues c0 L (V - W) =
      localValuesDifference (finiteLocalValues c0 L V) (finiteLocalValues c0 L W) := by
  have he : V - W = V + (-1 : ℂ) • W := by rw [neg_smul, one_smul, sub_eq_add_neg]
  rw [he]
  simp only [finiteLocalValues, localValuesDifference, twoPointKernel_add_smul,
    quarticKernel_add_smul]
  congr 1
  · funext w
    simp only [Pi.sub_apply]
    ring
  · funext w
    simp only [Pi.sub_apply]
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  · ring

/-- The interpolating polynomial is linear in the readouts. -/
theorem localValuesPolynomial_difference (L : ℝ) (r s : LocalValues) :
    localValuesPolynomial c0 L (localValuesDifference r s) =
      localValuesPolynomial c0 L r - localValuesPolynomial c0 L s := by
  simp only [localValuesPolynomial, localValuesDifference, sub_smul]
  have hq : localQuadratic c0 L (r.nu - s.nu) (r.grad - s.grad) =
      localQuadratic c0 L r.nu r.grad - localQuadratic c0 L s.nu s.grad := by
    unfold localQuadratic
    rw [← smul_sub]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← sub_smul, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
    have he :
        r.nu w - s.nu w +
            ((adaptedMode L n).1 : ℂ) * ((r.grad w).1 - (s.grad w).1) +
            ((adaptedMode L n).2 : ℂ) * ((r.grad w).2 - (s.grad w).2) =
          (r.nu w + ((adaptedMode L n).1 : ℂ) * (r.grad w).1 +
            ((adaptedMode L n).2 : ℂ) * (r.grad w).2) -
          (s.nu w + ((adaptedMode L n).1 : ℂ) * (s.grad w).1 +
            ((adaptedMode L n).2 : ℂ) * (s.grad w).2) := by ring
    rw [he]
  rw [hq]
  abel

/-- The remainder at the finite-volume readouts has zero jets when the four sample modes
are present. -/
theorem finiteLocalValues_finiteRemainder {L : ℝ} (hL : 0 < L) (V : Alg (irDim c0 L))
    (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) :
    finiteLocalValues c0 L (V - localValuesPolynomial c0 L (finiteLocalValues c0 L V)) =
      ⟨0, 0, 0⟩ := by
  rw [finiteLocalValues_sub]
  set r := finiteLocalValues c0 L V
  have hr : finiteLocalValues c0 L (localValuesPolynomial c0 L r) = r :=
    finiteLocalValues_local c0 hL r.nu r.grad r.quartic h00 h10 h01 h11
  rw [hr]
  cases r
  simp [localValuesDifference]

/-- Exact decomposition of the subtraction at the limiting jets. -/
theorem sub_localValuesPolynomial_limit_eq (V : (L : ℝ) → Alg (irDim c0 L)) (L : ℝ) :
    V L - localValuesPolynomial c0 L (limitLocalValues c0 V) =
      (V L - localValuesPolynomial c0 L (finiteLocalValues c0 L (V L))) +
        localValuesPolynomial c0 L
          (localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)) := by
  rw [localValuesPolynomial_difference]
  abel

/-- At each fixed step with convergent readouts, the finite-minus-limiting local coefficients
tend to zero. -/
theorem tendsto_localValuesDifference_of_converge (V : (L : ℝ) → Alg (irDim c0 L))
    (hV : LocalValuesConverge c0 V) :
    let r L := localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)
    (∀ w, Tendsto (fun L => (r L).nu w) atTop (𝓝 0)) ∧
    (∀ w, Tendsto (fun L => ((r L).grad w).1) atTop (𝓝 0)) ∧
    (∀ w, Tendsto (fun L => ((r L).grad w).2) atTop (𝓝 0)) ∧
    Tendsto (fun L => (r L).quartic) atTop (𝓝 0) := by
  have hlim {f : ℝ → ℂ} (hf : ∃ z, Tendsto f atTop (𝓝 z)) :
      Tendsto (fun L => f L - limUnder atTop f) atTop (𝓝 0) := by
    obtain ⟨z, hz⟩ := hf
    rw [hz.limUnder_eq]
    simpa only [sub_self] using hz.sub (tendsto_const_nhds (x := z))
  exact ⟨fun w => hlim (hV.1 w), fun w => hlim (hV.2.1 w),
    fun w => hlim (hV.2.2.1 w), hlim hV.2.2.2⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
