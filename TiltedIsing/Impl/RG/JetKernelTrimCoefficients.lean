-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelAntisymmetrize
public import TiltedIsing.Impl.RG.JetKernelSamplingKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Ordered coefficients of the sampling Taylor remainders

§5.4.1 [`sec:infrared-scales`].
All inputs below are the unpinned kernel, evaluated in relative coordinates.
The freely translated anchor is restored by its Fermi character when the
ordered coefficients are assembled. A cutoff occurs only inside a remainder.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The two-coordinate Taylor monomial, including its multi-factorial. -/
@[expose] noncomputable def jetTaylorMonomial (z : ℤ × ℤ) (m : JetMultiIndex) : ℂ :=
  ∏ e : Fin 2, (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ) ^ m.val e /
    (Nat.factorial (m.val e) : ℂ)

/-- Sampling inside the first or second integral Taylor remainder.
For r=2 the factor 2 is supplied separately by the multi-index coefficient. -/
@[expose] noncomputable def jetTaylorSampling (D : InfraredShellData) (k r : ℕ)
    (z y : ℤ × ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ((1 - t) ^ (r - 1) : ℝ) •
    JetSamplingKernel.kernel D k
      (t • rgIntegerDisplacement z - rgIntegerDisplacement y)

/-- A positive-order Taylor monomial vanishes at a coincident pair.
This is the exact mechanism behind R applied to local endpoints. -/
theorem jetTaylorMonomial_zero (m : JetMultiIndex) (hm : 0 < m.order) :
    jetTaylorMonomial 0 m = 0 := by
  have he : ∃ e : Fin 2, m.val e ≠ 0 := by
    by_contra h
    push_neg at h
    simp [JetMultiIndex.order, h] at hm
  obtain ⟨e, he⟩ := he
  unfold jetTaylorMonomial
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  simp [rgIntegerDisplacement, jetMomentumCoordinate, zero_pow he]

/-- The statement at zero anchor, for every ordered same-flavor
quadratic word. Both orientations are retained before exterior projection.
The target jet is obtained by adding the remainder multi-index to leg two. -/
@[expose] noncomputable def JetKernel.quadraticTrimCoefficient
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (a : Fin 2 → JetLeg) (y : ℤ × ℤ) : ℂ :=
  ∑ b : Fin 2 → JetMultiIndex, ∑ m : JetMultiIndex,
    if (∑ i, (b i).order) < 2 ∧
        m.order = 2 - ∑ i, (b i).order ∧
        (a 0).2 = b 0 ∧ (a 1).2.val = (b 1).val + m.val then
      ∑' z : ℤ × ℤ,
        K.value 2 (fun i => ((a i).1, b i)) ![0, z] * jetTaylorMonomial z m *
          (Nat.factorial m.order : ℂ) * jetTaylorSampling D k m.order z y
    else 0

/-- A quartic telescope term. Occurrences preceding j have already
collapsed to the anchor; those following j keep their input positions. -/
@[expose] noncomputable def jetQuarticTelescopeSupport
    (j : Fin 3) (x : Fin 4 → ℤ × ℤ) (z : RGAnchoredPositionTuple 3) : Prop :=
  (∀ i : Fin 4, i.val < j.succ.val → x i = 0) ∧
    (∀ i : Fin 4, j.succ.val < i.val → x i = z.val i)

/-- The three one-leg interpolations of the quartic case, at zero anchor. The same
ordered formula is used on repeated labels; exterior projection removes
the diagonal local term, giving the repeated-label (Pauli) case. -/
@[expose] noncomputable def JetKernel.quarticTrimCoefficient
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) : ℂ :=
  ∑ j : Fin 3, ∑ e : Fin 2,
    if (∀ i : Fin 4, (a i).2 = if i = j.succ then JetMultiIndex.unit e
        else JetMultiIndex.zero) then
      ∑' z : RGAnchoredPositionTuple 3,
        if jetQuarticTelescopeSupport j x z then
          K.value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x j.succ)
        else 0
    else 0

/-- The quartic input coefficients all vanish on an irrelevant kernel.
Thus a carry does not acquire a new sampling factor. -/
theorem JetKernel.IsIrrelevant.quarticTrimCoefficient_eq_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsIrrelevant)
    (D : InfraredShellData) (k : ℕ) (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    K.quarticTrimCoefficient D k a x = 0 := by
  have hz (z : RGAnchoredPositionTuple 3) :
      K.value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val = 0 := by
    apply hK.2.2
    simp [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  simp [JetKernel.quarticTrimCoefficient, hz]

/-- The quadratic input coefficients all vanish on an irrelevant
kernel, including the sectors with a derivative on the first leg. -/
theorem JetKernel.IsIrrelevant.quadraticTrimCoefficient_eq_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsIrrelevant)
    (D : InfraredShellData) (k : ℕ) (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    K.quadraticTrimCoefficient D k a y = 0 := by
  unfold quadraticTrimCoefficient
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro m _
  split_ifs with h
  · have hz (z : ℤ × ℤ) : K.value 2 (fun i => ((a i).1, b i)) ![0, z] = 0 :=
      hK.2.1 (fun i => ((a i).1, b i)) (by exact h.1) _
    simp only [hz, zero_mul, tsum_zero]
  · rfl

/-- The two sampling Taylor remainders vanish on on-site kernels before sampling.
The positive Taylor monomial is the vanishing factor. -/
theorem JetKernel.IsOnsite.quadraticTrimCoefficient_eq_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsOnsite)
    (D : InfraredShellData) (k : ℕ) (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    K.quadraticTrimCoefficient D k a y = 0 := by
  unfold quadraticTrimCoefficient
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro m _
  split_ifs with h
  · trans ∑' _z : ℤ × ℤ, (0 : ℂ)
    · apply tsum_congr
      intro z
      by_cases hz : z = 0
      · subst z
        rw [jetTaylorMonomial_zero m (by omega), mul_zero, zero_mul, zero_mul]
      · have hh : K.value 2 (fun i => ((a i).1, b i)) ![0, z] = 0 := by
          apply hK
          intro he
          have he' := he 1 0
          simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.head_cons] at he'
          exact hz he'
        rw [hh, zero_mul, zero_mul, zero_mul]
    · exact tsum_zero
  · rfl

/-- Every quartic telescope term vanishes on an on-site kernel,
including repeated-label sectors. -/
theorem JetKernel.IsOnsite.quarticTrimCoefficient_eq_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsOnsite)
    (D : InfraredShellData) (k : ℕ) (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    K.quarticTrimCoefficient D k a x = 0 := by
  unfold quarticTrimCoefficient
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro e _
  split_ifs
  · trans ∑' _z : RGAnchoredPositionTuple 3, (0 : ℂ)
    · apply tsum_congr
      intro z
      split_ifs
      · by_cases hd : ∀ i l, z.val i = z.val l
        · have hz : z.val j.succ = 0 := (hd j.succ 0).trans z.property
          have hm : 0 < (JetMultiIndex.unit e).order := by
            fin_cases e <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
          rw [hz, jetTaylorMonomial_zero _ hm, mul_zero, zero_mul]
        · rw [hK _ _ _ hd, zero_mul, zero_mul]
      · rfl
    · exact tsum_zero
  · rfl

end TiltedIsing.Impl.RG
