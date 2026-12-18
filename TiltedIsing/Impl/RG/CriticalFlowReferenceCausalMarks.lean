-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceMarkDerivatives
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Chain rule for the finite reference prefixes

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. Differentiating the causal scalar update inserts a
quartic direction and the scalar directions of the already integrated
prefix. The terminal scalar appears only as an output.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The complex pure-reference output is causal in the quartic history,
as well as in its scalar history. -/
theorem criticalComplexCanonicalUnrescaled_pure_congr_quartics
    (D : AdaptedInfraredCutoffData) {l l' : ℕ → ℂ} (z : ℕ → ℂ)
    (j : ℕ) (hl : ∀ k ≤ j, l k = l' k) :
    criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
        (JetKernel.zero D.shell.p) z true j =
      criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l')
        (JetKernel.zero D.shell.p) z true j := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  let g := fun k => sourceRGShellPairing D (criticalComplexShells D z true k)
  let G := jetKernelCanonicalIntegration g
  let V := JetKernel.zero D.shell.p
  let H (b : ℕ → ℂ) : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨fun _ => 0 / (2 : ℂ), fun _ _ => 0, b k⟩,
      fun k => if k < j then 1 + z (k + 1) else 1⟩
  have hh (k : ℕ) (hk : k ≤ j) : (H l).localCoefficients k = (H l').localCoefficients k := by
    simp only [H, hl k hk]
  have hi : G.irrelevantFlow D.shell (H l) V j = G.irrelevantFlow D.shell (H l') V j :=
    canonicalIrrelevantFlow_congr_prefix D.shell V j (fun _ _ => rfl)
      (fun k hk => hh k hk.le) (fun _ _ => rfl)
  change G.integration j (G.flowInput D.shell (H l) V j) =
    G.integration j (G.flowInput D.shell (H l') V j)
  simp only [JetKernelIntegration.flowInput, hh j le_rfl, hi]

/-- Extend finite complex coordinates for the implementation of the causal
flow. The reference readout at this shell is independent of the extension. -/
@[expose] def criticalExtendComplexPrefix {j : ℕ} (a : Fin (j + 1) → ℂ) (k : ℕ) : ℂ :=
  if h : k < j + 1 then a ⟨k, h⟩ else 0

/-- The scalar normalization update on the finite complex polydisc. -/
@[expose] noncomputable def criticalComplexPrefixScalar
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (u : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) : ℂ :=
  criticalComplexPrescribedScalar D (criticalExtendComplexPrefix u.1)
    (criticalExtendComplexPrefix u.2) j

/-- The finite function is the actual scalar update along the causal recurrence. -/
theorem criticalComplexScalarHistory_succ_eq_prefix
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) (j : ℕ) :
    let z := criticalComplexScalarHistory D l
    z (j + 1) = criticalComplexPrefixScalar D j (fun i => l i, fun i => z i) := by
  intro z
  have hs : z (j + 1) = criticalComplexPrescribedScalar D l z j :=
    criticalComplexScalarHistory_eq_prescribedScalar D l j
  rw [hs]
  have hprefix (u : ℕ → ℂ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendComplexPrefix (j := j) (fun i => u i.val) k = u k := by
    simp only [criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  simp only [criticalComplexPrefixScalar, criticalComplexPrescribedScalar]
  rw [criticalComplexCanonicalUnrescaled_congr_prefix D (criticalComplexPureHistory l)
    (JetKernel.zero D.shell.p) true j (fun k hk => (hprefix z k hk).symm)]
  rw [criticalComplexCanonicalUnrescaled_pure_congr_quartics D _ j
    (fun k hk => (hprefix l k hk).symm)]

/-- The derivative of one causal update is the prefix differential
applied to the input quartic mark and the earlier scalar marks. -/
theorem criticalComplexScalarHistory_hasDerivAt_succ_of_prefix
    (D : AdaptedInfraredCutoffData) (l : ℂ → ℕ → ℂ) (j : ℕ) (x : ℂ)
    (dl dz : Fin (j + 1) → ℂ)
    (M : ((Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) →L[ℂ] ℂ)
    (hM : HasFDerivAt (criticalComplexPrefixScalar D j) M
      (fun i => l x i, fun i => criticalComplexScalarHistory D (l x) i))
    (hl : ∀ i : Fin (j + 1), HasDerivAt (fun y => l y i) (dl i) x)
    (hz : ∀ i : Fin (j + 1),
      HasDerivAt (fun y => criticalComplexScalarHistory D (l y) i) (dz i) x) :
    HasDerivAt (fun y => criticalComplexScalarHistory D (l y) (j + 1)) (M (dl, dz)) x := by
  have hql : HasDerivAt (fun y (i : Fin (j + 1)) => l y i) dl x :=
    hasDerivAt_pi.mpr hl
  have hqz : HasDerivAt (fun y (i : Fin (j + 1)) => criticalComplexScalarHistory D (l y) i) dz x :=
    hasDerivAt_pi.mpr hz
  have h := hM.comp_hasDerivAt x (hql.prodMk hqz)
  convert h using 1
  funext y
  exact criticalComplexScalarHistory_succ_eq_prefix D (l y) j

/-- The scalar response in one quartic coordinate decomposes into its
direct mark and the scalar-ratio marks of the finite input prefix. -/
theorem criticalComplexPrefixScalar_mark_norm_le_of_coordinate_bounds
    {j : ℕ} (k : Fin (j + 1)) (dz : Fin (j + 1) → ℂ)
    (M : ((Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) →L[ℂ] ℂ)
    (A : ℝ) (B : Fin (j + 1) → ℝ)
    (hq : ‖M (Pi.single k 1, 0)‖ ≤ A)
    (hz : ∀ i, ‖M (0, Pi.single i 1)‖ ≤ B i) :
    ‖M (Pi.single k 1, dz)‖ ≤ A + ∑ i, B i * ‖dz i‖ := by
  classical
  have he : (0, dz) = ∑ i : Fin (j + 1),
      dz i • ((0 : Fin (j + 1) → ℂ), Pi.single i (1 : ℂ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext i
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hM : M (Pi.single k 1, dz) = M (Pi.single k 1, 0) +
      ∑ i, dz i * M (0, Pi.single i 1) := by
    let q : Fin (j + 1) → ℂ := Pi.single k 1
    change M (q, dz) = M (q, 0) + _
    have hsplit : (q, dz) =
        (q, (0 : Fin (j + 1) → ℂ)) + ((0 : Fin (j + 1) → ℂ), dz) := by simp
    rw [hsplit, map_add, he, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hM]
  refine (norm_add_le _ _).trans (add_le_add hq ((norm_sum_le _ _).trans ?_))
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hz i) (norm_nonneg _)

end TiltedIsing.Impl.RG
