-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPairlessRawSum
public import TiltedIsing.Impl.Transfer.WitnessGridChartSelfIndex
import Mathlib.Tactic

/-! # Carry and proper unary terms of the finite correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer
open scoped Classical

/-- A finite complete-word cutoff splits the unary signed correction into
one exterior carry and the original proper self-contractions. The latter
are reindexed by the actual bulk self carrier, preserving the colour datum. -/
theorem vacuumPlanarSpatial_correctionUnary_eq_carry_add_self
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceRGRawKernel) (d k : ℕ) (hk : Even (k + 2)) (hCut : k + 2 ≤ 2 * d)
    (α : Fin (k + 2) → JetLeg) (x : Fin (k + 2) → ℤ × ℤ) :
    let e := hmsosSampledShell_retainedColorDatumEquiv (Nat.succ_pos 0) d (k + 2)
    let I := HmsosSampledShellRetainedColorIndex d 1 (k + 2)
    let Self := {z : JetKernelOneStepCanonicalSelfIndex //
      (∀ i, z.datum.degree i + 2 ≤ 2 * d) ∧ z.datum.external = k + 2}
    (∑ i : I, sourceRGRawColorContraction g 1 (e i).val (fun _ => U) (k + 2) α x) =
      jetKernelOneStepAlternating (U (k + 2)) α x +
        ∑' z : Self, sourceRGRawColorContraction g 1 z.val.datum (fun _ => U) (k + 2) α x := by
  classical
  intro e I Self
  let q (z : JetKernelOneStepColorDatum 1) :=
    (∀ i, z.degree i + 2 ≤ 2 * d) ∧ z.external = k + 2
  let row (z : JetKernelOneStepColorDatum 1) :=
    sourceRGRawColorContraction g 1 z (fun _ => U) (k + 2) α x
  let p₀ (i : I) := ¬ 0 < (e i).val.pairs
  let Pos := {i : I // 0 < (e i).val.pairs}
  let Aux := {i : {z : JetKernelOneStepColorDatum 1 // 0 < z.pairs} // q i.val}
  let eo : Pos ≃ Aux :=
    { toFun := fun i => ⟨⟨(e i.val).val,i.property⟩, (e i.val).property⟩
      invFun := fun i => ⟨e.symm ⟨i.val.val,i.property⟩, by
        simpa only [Equiv.apply_symm_apply] using i.val.property⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.val)
      right_inv := by
        intro i
        apply Subtype.ext
        apply Subtype.ext
        change (e (e.symm ⟨i.val.val,i.property⟩)).val = i.val.val
        exact congrArg Subtype.val (e.apply_symm_apply ⟨i.val.val,i.property⟩) }
  let es : Self ≃ Aux := witnessGridCanonicalSelfEquiv.subtypeEquiv
    (fun z => by simp only [q, witnessGridCanonicalSelfEquiv_apply])
  have hpart :
      (∑ i : I, row (e i).val) =
        (∑ i : {i : I // p₀ i}, row (e i.val).val) +
          ∑ i : Pos, row (e i.val).val := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p₀]
    congr 1
    · exact Finset.sum_subtype (Finset.univ.filter p₀) (fun i => by simp)
        (fun i => row (e i).val)
    · exact Finset.sum_subtype (Finset.univ.filter (fun i => ¬ p₀ i))
        (fun i => by simp [p₀]) (fun i => row (e i).val)
  rw [hpart, hmsosSampledShell_pairlessRawColorSum_eq_alternating g U d k hk hCut α x]
  congr 1
  let f (a : Aux) := row a.val.val
  have ho : ∑' i : Pos, f (eo i) = ∑' i : Aux, f i := eo.tsum_eq f
  have hs : ∑' i : Self, f (es i) = ∑' i : Aux, f i := es.tsum_eq f
  have hh := ho.trans hs.symm
  rw [tsum_fintype] at hh
  refine hh.trans ?_
  apply tsum_congr
  intro z
  exact congrArg row (witnessGridCanonicalSelfEquiv_apply z.val)

/-- For an alternating input, the carry of the complete retained
one-child sector is the input coefficient itself. -/
theorem vacuumPlanarSpatial_correctionCarry_eq
    {n : ℕ} (U : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (hU : ∀ σ : Equiv.Perm (Fin n),
      U (α ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * U α x) :
    jetKernelOneStepAlternating U α x = U α x := by
  classical
  have hterm (σ : Equiv.Perm (Fin n)) :
      (Equiv.Perm.sign σ : ℂ) * U (α ∘ σ) (x ∘ σ) = U α x := by
    have hsign : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hU σ, ← mul_assoc, hsign, one_mul]
  unfold jetKernelOneStepAlternating
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

end TiltedIsing.Impl.RG.Packet3

