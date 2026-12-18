-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarFibre
import Mathlib.Tactic

/-! # Signed connected orders of the actual periodized planar successor -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- At arity one the planar row contains the uncontracted word and
the canonical self-contractions. Higher arities each carry their
original connected factorial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_planarRawOrder
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel) :
    ℕ → SourceRGRawKernel
  | 0 => fun n a x => V n a x + ∑' z : JetKernelOneStepCanonicalSelfIndex,
      sourceRGRawColorContraction g 1 z.datum (fun _ => V) n a x
  | r + 1 => fun n a x => ∑' d : JetKernelOneStepColorDatum (r + 2),
      (Nat.factorial (r + 2) : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) d (fun _ => V) n a x

theorem hmsosSampledShell_planarRawOrder_tsum_eq_gaussianStep
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : Summable fun r => hmsosSampledShell_planarRawOrder g V (r + 1) n a x) :
    (∑' r, hmsosSampledShell_planarRawOrder g V r n a x) = sourceRGRawGaussianStep g V n a x := by
  let row (r : ℕ) := hmsosSampledShell_planarRawOrder g V r n a x
  change (∑' r, row r) = _
  calc
    _ = row 0 + ∑' r, row (r + 1) := tsum_eq_zero_add' (f := row) h
    _ = _ := by simp only [row, hmsosSampledShell_planarRawOrder, sourceRGRawGaussianStep]

set_option backward.isDefEq.respectTransparency false in
/-- The actual signed periodized planar successor is the sum of its
connected-order projections, including all planar input degrees.
Absolute convergence on the output fibre justifies both orders of
summation (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixed_planarWord_succ_eq_orderSum
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ))
    (χ : (Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) → ℂ)
    (q : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ]) :
    let δ := sourceRGSourceFieldDifference D shells H V₀
      (coefficientRgFirstStepSourceField kernel D.shell.p) j A
    let O := (sourceRGSourceFreeInput D shells H V₀ j).value
    let F := hmsosSampledShell_projectRunningWord Γ ⁻¹' {q}
    let f (r : ℕ) (V : SourceRGRawKernel) (z : F) :=
      hmsosSampledShell_planarRawOrder (sourceRGPairing D shells j) V r z.val.1.val
        (fun i => (z.val.2 i).1) (fun i => (z.val.2 i).2)
    let row (r : ℕ) (z : F) :=
      χ z.val * (z.val.1.val.factorial : ℂ)⁻¹ *
        (H.normalization j)⁻¹ ^ (z.val.1.val / 2) *
        (f r (sourceRGRawAdd O δ) z - f r O z)
    (∀ z, Summable (fun r => f r (sourceRGRawAdd O δ) z) ∧ Summable (fun r => f r O z)) →
    Summable (fun p : F × ℕ => ‖row p.2 p.1‖) →
    hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel (j + 1) A Γ χ q =
      ∑' r, ∑' z : F, row r z := by
  intro δ O F f row hs hrow
  unfold hmsosSampledFiniteMixed_planarWord
  have hswap := Summable.tsum_comm (f := fun (z : F) (r : ℕ) => row r z) hrow.of_norm
  refine Eq.trans (tsum_congr (fun z : F => ?_)) hswap.symm
  have he (V : SourceRGRawKernel) (hV : Summable (fun r => f r V z)) :
      (∑' r, f r V z) = sourceRGRawGaussianStep (sourceRGPairing D shells j) V z.val.1.val
        (fun i => (z.val.2 i).1) (fun i => (z.val.2 i).2) :=
    hmsosSampledShell_planarRawOrder_tsum_eq_gaussianStep _ _ _ _ _ ((summable_nat_add_iff 1).mpr hV)
  have hsum : (∑' r, row r z) =
      χ z.val * (z.val.1.val.factorial : ℂ)⁻¹ * (H.normalization j)⁻¹ ^ (z.val.1.val / 2) *
        ((∑' r, f r (sourceRGRawAdd O δ) z) - ∑' r, f r O z) := by
    dsimp only [row]
    rw [tsum_mul_left, (hs z).1.tsum_sub (hs z).2]
  rw [hsum, he _ (hs z).1, he _ (hs z).2, sourceRGSourceFieldDifference]
  simp only [sourceRGRawNormalize, sourceRGRawSub, O, δ, mul_assoc]

end TiltedIsing.Impl.Transfer

end
