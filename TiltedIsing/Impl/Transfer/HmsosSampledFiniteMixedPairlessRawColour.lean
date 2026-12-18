-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedRetainedSelf
public import TiltedIsing.Impl.Transfer.WitnessGridChartPairless
import all TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.Transfer.WitnessGridChartSelfIndex

/-! # The pairless signed planar colour at fixed complete degree -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

private theorem sampledMixed_alt_signedPerm {L X : Type*} {n : ℕ}
    (F : (Fin n → L) → (Fin n → X) → ℂ) (π : Equiv.Perm (Fin n))
    (a : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating (fun b y => (π.sign : ℂ) * F (b ∘ π) (y ∘ π)) a x =
      jetKernelOneStepAlternating F a x := by
  unfold jetKernelOneStepAlternating
  apply congrArg (((n.factorial : ℂ)⁻¹) * ·)
  let T (σ : Equiv.Perm (Fin n)) := (σ.sign : ℂ) * F (a ∘ σ) (x ∘ σ)
  have h (σ : Equiv.Perm (Fin n)) :
      (σ.sign : ℂ) * ((π.sign : ℂ) * F ((a ∘ σ) ∘ π) ((x ∘ σ) ∘ π)) = T (σ * π) := by
    unfold T
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_assoc]
    rfl
  exact (Finset.sum_congr rfl (fun σ _ => h σ)).trans
    (Equiv.sum_comp (Equiv.mulRight π) T)

private theorem sampledMixed_pairless_alternating
    {L X : Type*} {q n : ℕ} (h₀ : q = 0) (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (he : Even n) (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin 1) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (hLen : (a.words 0).length = n) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternatingContraction a g K α x =
      jetKernelOneStepAlternating (fun b y => K 0 (b ∘ Fin.cast hLen) (y ∘ Fin.cast hLen)) α x := by
  subst q
  let E := finCongr (Nat.zero_add n)
  let π : Equiv.Perm (Fin n) := (E.symm.trans (witnessGridUnaryPermutation a)).trans E
  have hsign : Equiv.Perm.sign π = Equiv.Perm.sign (witnessGridUnaryPermutation a) :=
    Equiv.Perm.sign_symm_trans_trans _ _
  have hSlot (j : Fin (a.words 0).length) :
      Fin.cast (Nat.zero_add n) ((a.words 0).get j) = π (Fin.cast hLen j) := by
    change Fin.cast (Nat.zero_add n) ((a.words 0).get j) =
      Fin.cast (Nat.zero_add n) (witnessGridUnaryPermutation a (E.symm (Fin.cast hLen j)))
    rw [witnessGridUnaryPermutation_apply]
    rfl
  let F (b : Fin n → L) (y : Fin n → X) := K 0 (b ∘ Fin.cast hLen) (y ∘ Fin.cast hLen)
  have h (b : Fin n → L) (y : Fin n → X) :
      jetKernelOneStepNormalizedContraction a g K b y =
        (π.sign : ℂ) * F (b ∘ π) (y ∘ π) := by
    rw [witnessGrid_zeroPairNormalizedContraction a he, ← hsign]
    apply congrArg ((π.sign : ℂ) * ·)
    apply congrArg₂ (K 0) <;> exact funext (fun j => congrArg _ (hSlot j))
  change jetKernelOneStepAlternating (jetKernelOneStepNormalizedContraction a g K) α x =
    jetKernelOneStepAlternating F α x
  rw [show jetKernelOneStepNormalizedContraction a g K =
    fun b y => (π.sign : ℂ) * F (b ∘ π) (y ∘ π) from funext fun b => funext (h b)]
  exact sampledMixed_alt_signedPerm F π α x

/-- The pairless raw colour contraction is the exterior average
of the original raw input restricted to that complete colour.
This holds for the finitely supported source kernel by itself
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_rawPairlessColor_eq_masked
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (t : JetKernelOneStepColorDatum 1) (h₀ : t.pairs = 0)
    (n : ℕ) (hn : t.external = n) (hLen : t.degree 0 + 2 = n)
    (V : SourceRGRawKernel) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawColorContraction g 1 t (fun _ => V) n α x =
      jetKernelOneStepAlternating
        (fun a y => if jetKernelOneStepWordColorMask (t.color 0) (a ∘ Fin.cast hLen) then V n a y else 0) α x := by
  subst n
  let n := t.external
  have hn₀ : Even t.external := hLen ▸ t.even 0
  let hl := (t.length 0).trans hLen
  have hDegree (l : ℕ) (hh : l = n) (a : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
      V l (a ∘ Fin.cast hh) (y ∘ Fin.cast hh) = V n a y := by
    subst l
    rfl
  have hMask (a : Fin n → JetLeg) :
      t.mask 0 (a ∘ Fin.cast hl) ↔ jetKernelOneStepWordColorMask (t.color 0) (a ∘ Fin.cast hLen) := by
    have hh := t.mask_original 0 (a ∘ Fin.cast hLen)
    have hc : (fun j => ((a ∘ Fin.cast hLen) (Fin.cast (t.length 0) j))) = a ∘ Fin.cast hl := by
      funext j
      change a (Fin.cast hLen (Fin.cast (t.length 0) j)) = a (Fin.cast hl j)
      exact congrArg a (Fin.ext rfl)
    rw [hc] at hh
    exact hh
  let G := jetKernelOneStepAlternatingContraction t.family g.value
    (sourceRGRawMaskedInput t.family t.mask (fun _ => V))
  have hAt : sourceRGRawColorContraction g 1 t (fun _ => V) t.external α x = G α x := by
    change sourceRGRawSector G t.external α x = _
    exact dite_eq_left rfl
  have hPair := sampledMixed_pairless_alternating (q := t.pairs) (n := t.external)
    h₀ t.family hn₀ g.value (sourceRGRawMaskedInput t.family t.mask (fun _ => V)) hl α x
  refine hAt.trans (hPair.trans ?_)
  apply congrArg (fun F => jetKernelOneStepAlternating F α x)
  funext a y
  unfold sourceRGRawMaskedInput
  exact if_congr (hMask a) (hDegree _ hl a y) rfl

end TiltedIsing.Impl.Transfer

end
