-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
public import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries

import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

/-! # Transport of an action differential through the fixed Taylor trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- A bound for the sampled Taylor trim gives a continuous linear map
on the two actual full kernel norm spaces. -/
theorem jetFixedTrim_exists_clm_of_normBound [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (P Q : JetKernelTreeNormParameters) (hQ : 0 < Q.κ)
    (D : InfraredShellData) (k : ℕ) (hvalid : JetSamplingKernel.Valid D k)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ V : JetKernel p, (V.trim D k).normAt P.κ P.ρ P.s ≤ ENNReal.ofReal C * V.normAt Q.κ Q.ρ Q.s) :
    ∃ L : JetKernelTreeFullSpace p Q →L[ℂ] JetKernelTreeFullSpace p P, ∀ V, (L V).val = V.val.trim D k := by
  have hfin (V : JetKernelTreeFullSpace p Q) : (V.val.trim D k).FiniteAt P.κ P.ρ P.s :=
    (hbound V.val).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top V.property)
  let tr (V : JetKernelTreeFullSpace p Q) : JetKernelTreeFullSpace p P := ⟨V.val.trim D k, hfin V⟩
  have hadd (V W : JetKernelTreeFullSpace p Q) : tr (V + W) = tr V + tr W := by
    apply Subtype.ext
    change (V.val.add W.val).trim D k = (V.val.trim D k).add (W.val.trim D k)
    exact JetKernel.trim_add_of_finiteAt (κ := Q.κ) (ρ := Q.ρ) (s := Q.s) V.property W.property
      hQ Q.rho_pos Q.scale_pos D k hvalid
  have hsmul (c : ℂ) (V : JetKernelTreeFullSpace p Q) : tr (c • V) = c • tr V := by
    apply Subtype.ext
    change (V.val.smul c).trim D k = (V.val.trim D k).smul c
    exact JetKernel.trim_smul V.val c D k
  let T : JetKernelTreeFullSpace p Q →ₗ[ℂ] JetKernelTreeFullSpace p P :=
    { toFun := tr, map_add' := hadd, map_smul' := hsmul }
  have hnorm (V : JetKernelTreeFullSpace p Q) : ‖T V‖ ≤ C * ‖V‖ := by
    change ((V.val.trim D k).normAt P.κ P.ρ P.s).toReal ≤ C * (V.val.normAt Q.κ Q.ρ Q.s).toReal
    have hfinite : ENNReal.ofReal C * V.val.normAt Q.κ Q.ρ Q.s ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top V.property).ne
    refine (ENNReal.toReal_mono hfinite (hbound V.val)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  exact ⟨T.mkContinuous C hnorm, fun _ => rfl⟩

/-- The actual Taylor remainder is continuous and complex linear between
the two output norm charts at the same shell. The input chart has the
spatial reserve needed by the sampled trim. -/
theorem KernelChart.taylorRem_exists_clm
    (D : KernelChart) (hD : D.loc = .taylor) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (j : ℕ) {b : ℝ} (hb : 0 < b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, hb, hs⟩
        ∃ L : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p P,
          ∀ V, (L V).val = D.rem (j + 1) V.val := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, hrem⟩ := D.taylorRem_sum_of_mass hD A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap j b hb s hs Q P
  obtain ⟨C, hC, hrem⟩ := hrem κ hκ hκcap
  have hC' : 0 ≤ C := zero_le_one.trans hC
  let empty : KernelRoots D.p := ⟨Empty, Empty.elim, Empty.elim⟩
  have hempty : (∑' i, (empty.term i).normAt (Real.sqrt 2 * κ) b s) < ⊤ := by
    simp [empty]
  have hBound := (hrem j b hb empty hempty).2.1
  have hv : @JetSamplingKernel.Valid D.sampler D.shell (j + 1) := by
    rw [hS, hSh]
    exact jetF54SamplingKernel_valid A (j + 1)
  have htrim (V : JetKernel D.p) : D.rem (j + 1) V = V.trim D.shell (j + 1) := by
    unfold KernelChart.rem
    rw [hD]
  have hbnd (V : JetKernel D.p) : (V.trim D.shell (j + 1)).normAt P.κ P.ρ P.s ≤
      ENNReal.ofReal C * V.normAt Q.κ Q.ρ Q.s := by
    rw [← htrim]
    exact hBound V
  obtain ⟨L, hL⟩ := jetFixedTrim_exists_clm_of_normBound P Q (mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ)
    D.shell (j + 1) hv C hC' hbnd
  exact ⟨L, fun V => (hL V).trans (htrim V.val).symm⟩

/-- An action differential and its signed evaluation on a direction
transport to the actual fixed Taylor remainder. The summands are trimmed
one by one by the same linear map as the total action. -/
theorem KernelChart.taylorRem_hasFDerivAt_of_actionDerivative
    (D : KernelChart) (hD : D.loc = .taylor) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (j : ℕ) {b : ℝ} (hb : 0 < b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, hb, hs⟩
        ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : Type}
          (B : E → JetKernelTreeFullSpace D.p Q) (dB : E →L[ℂ] JetKernelTreeFullSpace D.p Q)
          (x : E) (M : I → E → JetKernelTreeFullSpace D.p Q),
          HasFDerivAt B dB x → (∀ v : E, HasSum (fun a => M a v) (dB v)) →
          ∃ (F : E → JetKernelTreeFullSpace D.p P) (dF : E →L[ℂ] JetKernelTreeFullSpace D.p P)
            (N : I → E → JetKernelTreeFullSpace D.p P),
            (∀ y, (F y).val = D.rem (j + 1) (B y).val) ∧
            (∀ a v, (N a v).val = D.rem (j + 1) (M a v).val) ∧
            HasFDerivAt F dF x ∧ ∀ v, HasSum (fun a => N a v) (dF v) := by
  obtain ⟨cap, hcap, hL⟩ := D.taylorRem_exists_clm hD A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap j b hb s hs Q P E _ _ I B dB x M hd hm
  obtain ⟨L, hL⟩ := hL hκ hκcap j hb
  exact ⟨fun y => L (B y), L.comp dB, fun a v => L (M a v),
    fun y => hL (B y), fun a v => hL (M a v), L.hasFDerivAt.comp x hd, fun v => L.hasSum (hm v)⟩

end TiltedIsing.Impl.RG.Packet3
