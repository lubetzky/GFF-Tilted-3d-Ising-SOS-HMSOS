-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelRelativeReconstruction
public import TiltedIsing.Impl.RG.JetKernelLocalReadout
import Mathlib.Tactic

/-! # Uniqueness of the exterior quartic diagonal

§5.4.1 [`sec:infrared-scales`]. A quartic
zero-jet diagonal has only its canonical exterior coefficient. Repeated
labels vanish pointwise before any norm or momentum restriction.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Trivial-character canonical quartic coefficients are independent
of their common anchor. -/
theorem JetKernel.quartic_diagonal_anchor
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (z : ℤ × ℤ) :
    K.value 4 jetQuarticWord (fun _ => z) = K.value 4 jetQuarticWord 0 := by
  have ht := K.translate 4 jetQuarticWord 0 z
  simpa only [Pi.zero_apply, zero_add, jetQuarticWord_momentum,
    renormalizedLatticeCharacter, sourceMomentumDot, Prod.fst_zero, Prod.snd_zero,
    zero_mul, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using ht

/-- Every alternating on-site quartic with zero derivative labels is
exactly the canonical local quartic. This includes repeated flavor words. -/
theorem JetKernel.quartic_onsite_eq
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (hsite : K.IsOnsite)
    (hdegree : ∀ n, n ≠ 4 → ∀ a x, K.value n a x = 0)
    (hjet : ∀ (a : Fin 4 → JetLeg), (∃ i, (a i).2 ≠ JetMultiIndex.zero) → ∀ x, K.value 4 a x = 0) :
    K = jetLocalQuartic p (K.value 4 jetQuarticWord 0) := by
  let L := jetLocalQuartic p (K.value 4 jetQuarticWord 0)
  have hLdegree (n : ℕ) (hn : n ≠ 4) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : L.value n a x = 0 := by
    simp only [L, jetLocalQuartic, JetKernel.onsite, dif_neg hn]
  have hLjet (a : Fin 4 → JetLeg) (ha : ∃ i, (a i).2 ≠ JetMultiIndex.zero) (x) : L.value 4 a x = 0 := by
    rw [show L = jetLocalQuartic p (K.value 4 jetQuarticWord 0) from rfl,
      jetLocalQuartic, JetKernel.onsite_value]
    split_ifs
    · have hz : jetWordDelta jetQuarticWord a = 0 := by
        by_contra hz
        obtain ⟨π, hπ⟩ := jetWordDelta_nonzero jetQuarticWord a hz
        obtain ⟨i, hi⟩ := ha
        have hh := congrArg (fun b : Fin 4 → JetLeg => (b (π.symm i)).2) hπ
        apply hi
        simpa only [Function.comp_apply, π.apply_symm_apply, jetQuarticWord] using hh
      rw [hz, mul_zero]
    · rfl
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : n = 4
  · subst n
    by_cases hx : ∀ i j, x i = x j
    · have hex : x = fun _ => x 0 := by funext i; exact hx i 0
      rw [hex]
      by_cases hj : ∃ i, (a i).2 ≠ JetMultiIndex.zero
      · rw [hjet a hj, hLjet a hj]
      · have hzero : ∀ i, (a i).2 = JetMultiIndex.zero := by simpa only [not_exists, ne_eq, not_not] using hj
        by_cases ha : Function.Injective (fun i => (a i).1)
        · let π : Equiv.Perm (Fin 4) := Equiv.ofBijective (fun i => (a i).1)
            ⟨ha, Finite.surjective_of_injective ha⟩
          have hword : jetQuarticWord ∘ π = a := by
            funext i
            apply Prod.ext
            · rfl
            · exact (hzero i).symm
          have hK := K.antisymmetric 4 jetQuarticWord (fun _ => x 0) π
          have hL := L.antisymmetric 4 jetQuarticWord (fun _ => x 0) π
          rw [hword] at hK hL
          change K.value 4 a (fun _ => x 0) = _ at hK
          change L.value 4 a (fun _ => x 0) = _ at hL
          rw [hK, hL, K.quartic_diagonal_anchor, L.quartic_diagonal_anchor]
          congr 1
          exact (jetLocalQuartic_canonical p (K.value 4 jetQuarticWord 0) 0).symm
        · obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp ha
          have he : a i = a j := Prod.ext heq ((hzero i).trans (hzero j).symm)
          rw [K.value_eq_zero_of_repeated 4 a (fun _ => x 0) i j hij he rfl,
            L.value_eq_zero_of_repeated 4 a (fun _ => x 0) i j hij he rfl]
    · rw [hsite 4 a x hx, (jetLocalQuartic_isOnsite p _ ) 4 a x hx]
  · rw [hdegree n hn, hLdegree n hn]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.quartic_diagonal_anchor`

```lean
theorem JetKernel.quartic_diagonal_anchor
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (z: ℤ × ℤ):
 K.value 4 jetQuarticWord (fun _ => z) = K.value 4 jetQuarticWord 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quartic_onsite_eq`

```lean
theorem JetKernel.quartic_onsite_eq
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p)
 (hsite: K.IsOnsite)
 (hdegree: ∀ n, n ≠ 4 → ∀ a x, K.value n a x = 0)
 (hjet: ∀ (a: Fin 4 → JetLeg), (∃ i, (a i).2 ≠ JetMultiIndex.zero) → ∀ x, K.value 4 a x = 0):
 K = jetLocalQuartic p (K.value 4 jetQuarticWord 0)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
