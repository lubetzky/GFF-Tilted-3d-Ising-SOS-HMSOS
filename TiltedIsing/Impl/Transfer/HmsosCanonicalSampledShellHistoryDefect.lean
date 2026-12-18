-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellCommonHistory
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalResidual
import Mathlib.Tactic

/-! # Splitting the signed sampled-shell defect on the common lift -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped InnerProductSpace

/-- On the common lifted history only the zero additional image can
contribute to the planar row. Split the signed comparison into its
residual, incoming-endpoint, and nonzero source-image contributions.
The splitting uses absolute convergence of the endpoint and tree
product itself, including when a residual determinant vanishes
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_historyDefect_eq_of_commonLifts
    {X Y : Type*} (zeroImage : Y)
    (T : X × Y → ℂ) (U V L I : X → ℂ) (J zT zP : ℂ)
    (hT : Summable (fun p => ‖T p‖)) (hTsum : HasSum T zT)
    (hzero : ∀ x, T (x, zeroImage) = U x * (L x * J))
    (hU : Summable (fun x => ‖U x * L x‖)) (hI : ∀ x, ‖I x‖ ≤ 1)
    (hP : Summable (fun x => ‖V x * (L x * I x)‖))
    (hPsum : HasSum (fun x => V x * (L x * I x)) zP) :
    let residual (x : X) := U x * (L x * (J - I x))
    let incoming (x : X) := (U x - V x) * (L x * I x)
    let images (p : {p : X × Y // p.2 ≠ zeroImage}) := T p.val
    Summable (fun x => ‖residual x‖) ∧ Summable (fun x => ‖incoming x‖) ∧
      Summable (fun p => ‖images p‖) ∧
      zT - zP = (∑' x, residual x) + (∑' x, incoming x) + ∑' p, images p := by
  classical
  intro residual incoming images
  let zeroRow (p : X × Y) := if p.2 = zeroImage then T p else 0
  let finiteRow (x : X) := T (x, zeroImage)
  let intermediate (x : X) := U x * (L x * I x)
  let planar (x : X) := V x * (L x * I x)
  have hz : Summable (fun x => ‖finiteRow x‖) :=
    hT.comp_injective (fun _ _ h => congrArg Prod.fst h)
  have hi : Summable (fun x => ‖intermediate x‖) :=
    hU.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => by
      rw [show intermediate x = (U x * L x) * I x by dsimp [intermediate]; ring, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hI x))
  have hzR : Summable (fun p => ‖zeroRow p‖) :=
    hT.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
      by_cases hp : p.2 = zeroImage <;> simp [zeroRow, hp]
  have hts : (∑' p, zeroRow p) = ∑' x, finiteRow x := by
    rw [hzR.of_norm.tsum_prod]
    apply tsum_congr
    intro x
    rw [tsum_eq_single zeroImage]
    · simp [zeroRow, finiteRow]
    · intro y hy
      simp [zeroRow, hy]
  have himages : Summable (fun p => ‖images p‖) := hT.comp_injective Subtype.val_injective
  have hsplit : zT = (∑' x, finiteRow x) + ∑' p, images p := by
    let S : Set (X × Y) := {p | p.2 = zeroImage}
    have hzS : (∑' p : S, T p.val) = ∑' p, zeroRow p := by
      rw [tsum_subtype]
      congr 1
    have h := hT.of_norm.tsum_subtype_add_tsum_subtype_compl S
    rw [hTsum.tsum_eq, hzS, hts] at h
    exact h.symm
  have hr (x : X) : residual x = finiteRow x - intermediate x := by
    rw [show finiteRow x = T (x, zeroImage) from rfl, hzero]
    dsimp only [residual, intermediate]
    ring
  have hn (x : X) : incoming x = intermediate x - planar x := by
    dsimp only [incoming, intermediate, planar]
    ring
  have hs (f g : X → ℂ) (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun x => ‖g x‖)) :
      Summable (fun x => ‖f x - g x‖) :=
    (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  refine ⟨(hs finiteRow intermediate hz hi).congr (fun x => congrArg norm (hr x).symm),
    (hs intermediate planar hi hP).congr (fun x => congrArg norm (hn x).symm), himages, ?_⟩
  have hp' : Summable planar := hP.of_norm
  rw [tsum_congr hr, tsum_congr hn, hz.of_norm.tsum_sub hi.of_norm, hi.of_norm.tsum_sub hp']
  rw [hsplit, ← hPsum.tsum_eq]
  abel

/-- A nonzero source image in the actual Wick history is paid by
the endpoint and line reserve. The residual block uses the
quotient Gram vectors in this branch. In particular, the bound
applies when its determinant is zero (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceImageHistory_le_of_quotientGram
    (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ)
    {b N c s : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hshape : ∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u))
    (hc : 0 ≤ c) (hs : 0 ≤ s)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (δ : Fin (r + 1) → Γ) (hroot : δ root = 0)
    (v : Fin (r + 1)) (hv : δ v ≠ 0) (j : Fin (m v)) (k : Fin (m root))
    (hsrc : ‖rgIntegerDisplacement (src v j - src root k)‖ ≤ b * N / (2 * Real.sqrt 2))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : Fin q → H) (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (coeff : ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    let J (i j : Fin q) := ⟪A i, B j⟫_ℂ
    let I := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex J t h.2.val).det
    let images (i : Fin (r + 1)) (u : Fin (m i)) := src i u + (δ i).val
    ‖coeff * (contractionCovarianceProduct C h.2.val * I)‖ ≤
      Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2)))) *
        (‖coeff‖ * ‖contractionCovarianceProduct C h.2.val‖ *
          hmsosSampledShell_liftWeight a h z m images c s) := by
  intro J I images
  have hI : ‖I‖ ≤ 1 := wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex
    h.2.val A B hA hB
  have hres : 1 ≤ Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2)))) *
      hmsosSampledShell_liftWeight a h z m images c s :=
    hmsosSampledShell_sourceImage_reserve_of_nonzero Γ P hb hN hshape hc hs
      a h root z m src δ hroot v hv j k hsrc
  let M := ‖coeff‖ * ‖contractionCovarianceProduct C h.2.val‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    _ = M * ‖I‖ := by simp only [M, norm_mul, mul_assoc]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hI hM
    _ ≤ _ := (mul_le_mul_of_nonneg_left hres hM).trans_eq (by ring)

end TiltedIsing.Impl.Transfer

end
