-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeTrimSeries
import Mathlib.Tactic

/-!
# Trimming commutes with a normal infinite tree sum
 Joint weighted Taylor
summability, including both derivative orders and the quartic mask,
justifies the infinite interchange on the actual kernel carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Restoration of the character and exterior projection commute with
an absolutely summable relative coefficient family. -/
theorem jetKernelTree_ofRelative_tsum {I : Type*} (p : Fin 2 → ℝ × ℝ)
    (f : I → (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (hf : ∀ n a x, Summable (fun i => f i n a x)) :
    (∀ n a x, Summable (fun i => (JetKernel.ofRelative p (f i)).value n a x)) ∧
      JetKernel.ofRelative p (fun n a x => ∑' i, f i n a x) =
        JetKernel.tsum (fun i => JetKernel.ofRelative p (f i)) := by
  have hs (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      Summable (fun i => jetRestoreRelative p (f i) n a x) := by
    cases n with
    | zero => simp only [jetRestoreRelative]; exact summable_zero
    | succ n =>
      simp only [jetRestoreRelative]
      split_ifs
      · exact (hf n a _).mul_right _
      · exact summable_zero
  have he (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      jetRestoreRelative p (fun n a x => ∑' i, f i n a x) n a x =
        ∑' i, jetRestoreRelative p (f i) n a x := by
    cases n with
    | zero => simp [jetRestoreRelative]
    | succ n =>
      simp only [jetRestoreRelative]
      split_ifs
      · exact tsum_mul_right.symm
      · simp
  have hanti (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      Summable (fun i => (JetKernel.ofRelative p (f i)).value n a x) := by
    change Summable (fun i => (n.factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
        jetRestoreRelative p (f i) n (a ∘ π) (x ∘ π))
    have hm (π : Equiv.Perm (Fin n)) : Summable (fun i =>
        (Equiv.Perm.sign π : ℂ) * jetRestoreRelative p (f i) n (a ∘ π) (x ∘ π)) :=
      (hs n (a ∘ π) (x ∘ π)).mul_left (Equiv.Perm.sign π : ℂ)
    have hsum : Summable (fun i => ∑ π : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π : ℂ) * jetRestoreRelative p (f i) n (a ∘ π) (x ∘ π)) :=
      summable_sum (fun π _ => hm π)
    exact hsum.mul_left ((n.factorial : ℂ)⁻¹)
  refine ⟨hanti, ?_⟩
  apply JetKernel.ext_value
  funext n a x
  change (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    (Equiv.Perm.sign π : ℂ) * jetRestoreRelative p (fun n a x => ∑' i, f i n a x)
      n (a ∘ π) (x ∘ π) = ∑' i, (n.factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
          jetRestoreRelative p (f i) n (a ∘ π) (x ∘ π)
  rw [tsum_mul_left, Summable.tsum_finsetSum
    (fun (π : Equiv.Perm (Fin n)) _ =>
      (hs n (a ∘ π) (x ∘ π)).mul_left (Equiv.Perm.sign π : ℂ))]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [he, tsum_mul_left]

set_option backward.isDefEq.respectTransparency false in
/-- The actual infinite trimming identity. The hypothesis is the
positive total norm at one scale, not a signed-sum identity or a
termwise convergence assumption. The target scale remains the original
shell index k throughout. -/
theorem jetKernelTree_trim_tsum_of_sum_normAt_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1) :
    (JetKernel.tsum K).trim D k = JetKernel.tsum (fun i => (K i).trim D k) := by
  have hrel (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      Summable (fun i => (K i).trimRelativeCoefficients D k n a x) ∧
        (JetKernel.tsum K).trimRelativeCoefficients D k n a x =
          ∑' i, (K i).trimRelativeCoefficients D k n a x := by
    rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
    · exact ⟨summable_zero, tsum_zero.symm⟩
    · split_ifs
      · exact jetKernelTree_quadraticTrimCoefficient_tsum K κ ρ s hκ hρ hs hK D k hd a _
      · exact ⟨summable_zero, tsum_zero.symm⟩
    · exact ⟨summable_zero, tsum_zero.symm⟩
    · split_ifs
      · exact jetKernelTree_quarticTrimCoefficient_tsum K κ ρ s hκ hρ hs hK D k hd a _
      · exact ⟨summable_zero, tsum_zero.symm⟩
    · exact ⟨summable_zero, tsum_zero.symm⟩
  obtain ⟨hrem, herem⟩ := jetKernelTree_ofRelative_tsum p
    (fun i => (K i).trimRelativeCoefficients D k) (fun n a x => (hrel n a x).1)
  have hret (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      Summable (fun i => (K i).retainIrrelevant.value n a x) := by
    change Summable (fun i => if jetIrrelevantWord a then (K i).value n a x else 0)
    split_ifs
    · rcases n with _ | _ | n
      · have hz : ∀ i, (K i).value 0 a x = 0 := fun i => (K i).support 0 a (by omega) x
        simp only [hz]; exact summable_zero
      · have hz : ∀ i, (K i).value 1 a x = 0 := fun i => (K i).support 1 a (by omega) x
        simp only [hz]; exact summable_zero
      · exact JetKernel.coefficient_summable_of_sum_normAt_lt_top K κ ρ s hρ hs hK n a x
    · exact summable_zero
  have hfun : (JetKernel.tsum K).trimRelativeCoefficients D k =
      fun n a x => ∑' i, (K i).trimRelativeCoefficients D k n a x := by
    funext n a x
    exact (hrel n a x).2
  unfold JetKernel.trim
  rw [hfun, herem]
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then ∑' i, (K i).value n a x else 0) +
    (∑' i, (JetKernel.ofRelative p ((K i).trimRelativeCoefficients D k)).value n a x) =
    ∑' i, ((K i).retainIrrelevant.value n a x +
      (JetKernel.ofRelative p ((K i).trimRelativeCoefficients D k)).value n a x)
  rw [(hret n a x).tsum_add (hrem n a x)]
  congr 1
  change (if jetIrrelevantWord a then ∑' i, (K i).value n a x else 0) =
    ∑' i, if jetIrrelevantWord a then (K i).value n a x else 0
  split_ifs <;> simp

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTree_ofRelative_tsum`

```lean
theorem jetKernelTree_ofRelative_tsum {I : Type*} (p : Fin 2 → ℝ × ℝ)
    (f : I → (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (hf : ∀ n a x, Summable (fun i => f i n a x)) :
    (∀ n a x, Summable (fun i => (JetKernel.ofRelative p (f i)).value n a x)) ∧
      JetKernel.ofRelative p (fun n a x => ∑' i, f i n a x) =
        JetKernel.tsum (fun i => JetKernel.ofRelative p (f i))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_trim_tsum_of_sum_normAt_lt_top`

```lean
theorem jetKernelTree_trim_tsum_of_sum_normAt_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1) :
    (JetKernel.tsum K).trim D k = JetKernel.tsum (fun i => (K i).trim D k)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
