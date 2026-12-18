-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveAssembly
public import TiltedIsing.Impl.RG.JetKernelNormSummability
import Mathlib.Tactic

/-! # Pinned masked input masses

 Pivots are actual occurrences and can be any leg of an
input. Re-pinning translates all positions and leaves labels and their
color mask unchanged.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Exact re-pinning of a complete position tuple, without a permutation
of its labels or a change of its color sector. -/
@[expose] def jetKernelOneStepRepinEquiv {n : ℕ} (i j : Fin n) :
    {x : Fin n → ℤ × ℤ // x i = 0} ≃ {x : Fin n → ℤ × ℤ // x j = 0} where
  toFun x := ⟨fun k => x.val k - x.val j, sub_self _⟩
  invFun x := ⟨fun k => x.val k - x.val i, sub_self _⟩
  left_inv x := by
    apply Subtype.ext
    funext k
    simp only [x.property]
    abel
  right_inv x := by
    apply Subtype.ext
    funext k
    simp only [x.property]
    abel

/-- Diameter weights are unchanged when an actual occurrence is
chosen as the anchor. -/
theorem jetKernelOneStep_repin_weight {n : ℕ} (κ s : ℝ)
    (x : Fin n → ℤ × ℤ) (j : Fin n) :
    jetPositionWeight κ s (fun k => x k - x j) = jetPositionWeight κ s x := by
  simp only [sub_eq_add_neg, jetPositionWeight, jetPositionDiameter_translate]

/-- A masked sector has the same pinned mass at every leg index.
The color mask is unchanged; no permutation count is incurred. -/
theorem JetKernel.masked_mass_repin {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) (pin : Fin (n + 2))
    (mask : (Fin (n + 2) → JetLeg) → Prop) :
    (∑' α : Fin (n + 2) → JetLeg,
      ∑' x : {x : Fin (n + 2) → ℤ × ℤ // x pin = 0},
        ENNReal.ofReal (‖if mask α then K.value (n + 2) α x.val else 0‖ *
          (s ^ jetWordOrder α * jetPositionWeight κ s x.val))) =
      ∑' α : Fin (n + 2) → JetLeg,
        if mask α then K.sectorNorm κ s (n + 1) α else 0 := by
  apply tsum_congr
  intro α
  by_cases hm : mask α
  · simp only [hm, ite_true]
    rw [K.sectorNorm_eq_at κ s (n + 1) α 0]
    simp only [add_zero]
    change (∑' x : {x : Fin (n + 2) → ℤ × ℤ // x pin = 0},
      ENNReal.ofReal (‖K.value (n + 2) α x.val‖ *
        (s ^ jetWordOrder α * jetPositionWeight κ s x.val))) =
      ∑' x : {x : Fin (n + 2) → ℤ × ℤ // x 0 = 0},
        ENNReal.ofReal (‖K.value (n + 2) α x.val‖ *
          (s ^ jetWordOrder α * jetPositionWeight κ s x.val))
    rw [← (jetKernelOneStepRepinEquiv pin 0).tsum_eq]
    apply tsum_congr
    intro x
    have ht := K.translate (n + 2) α x.val (-x.val 0)
    have hn : ‖K.value (n + 2) α (fun k => x.val k - x.val 0)‖ =
        ‖K.value (n + 2) α x.val‖ := by
      simpa only [sub_eq_add_neg, norm_mul, renormalizedLatticeCharacter_norm, mul_one] using
        congrArg norm ht
    change _ = ENNReal.ofReal (‖K.value _ α (fun k => x.val k - x.val 0)‖ *
      (s ^ jetWordOrder α * jetPositionWeight κ s (fun k => x.val k - x.val 0)))
    rw [hn, jetKernelOneStep_repin_weight]
  · simp only [hm, ite_false, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero]

/-- Joint labelled configurations split into labels and positions,
without identifying repeated physical labels or positions. -/
@[expose] def jetKernelOneStepLabelPositionEquiv {L X : Type*} [Zero X]
    {n : ℕ} (pin : Fin n) :
    {y : Fin n → L × X // (y pin).2 = 0} ≃
      ((Fin n → L) × {x : Fin n → X // x pin = 0}) where
  toFun y := (fun j => (y.val j).1, ⟨fun j => (y.val j).2, y.property⟩)
  invFun y := ⟨fun j => (y.1 j, y.2.val j), y.2.property⟩
  left_inv y := by
    apply Subtype.ext
    funext j
    rfl
  right_inv y := rfl

/-- The input mass of a whole color sector, retaining its exact degree
factorial and its full derivative-label sum. -/
@[expose] noncomputable def JetKernel.maskedDegreeNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ)
    (mask : (Fin (n + 2) → JetLeg) → Prop) : ENNReal :=
  (Nat.factorial (n + 2) : ENNReal)⁻¹ *
    ∑' α : Fin (n + 2) → JetLeg, if mask α then K.sectorNorm κ s (n + 1) α else 0

/-- Masking only restricts the original input's label sum. -/
theorem JetKernel.maskedDegreeNorm_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ)
    (mask : (Fin (n + 2) → JetLeg) → Prop) :
    K.maskedDegreeNorm κ s n mask ≤ K.degreeNorm κ s n := by
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro α
  split_ifs <;> simp

/-- The literal scaled, masked input mass in the primitive datum is
its color-sector degree norm times the exact area/scalar/factorial
factor. This identity includes infinite masses. -/
theorem JetKernel.masked_joint_mass {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (hs : 0 ≤ s) (n : ℕ)
    (pin : Fin (n + 2)) (c : ℂ)
    (mask : (Fin (n + 2) → JetLeg) → Prop) :
    (∑' y : {y : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pin).2 = 0},
      ENNReal.ofReal (((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
        ‖if mask (fun j => (y.val j).1) then
          c * (K.rescaleJets s).value (n + 2)
            (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖)) =
      ENNReal.ofReal ((s ^ 2)⁻¹ * ‖c‖) *
        ((Nat.factorial (n + 2) : ENNReal) * K.maskedDegreeNorm κ s n mask) := by
  rw [← (jetKernelOneStepLabelPositionEquiv (L := JetLeg) (X := ℤ × ℤ) pin).symm.tsum_eq]
  rw [ENNReal.tsum_prod']
  have he (α : Fin (n + 2) → JetLeg)
      (x : {x : Fin (n + 2) → ℤ × ℤ // x pin = 0}) :
      ENNReal.ofReal (((s ^ 2)⁻¹ * jetPositionWeight κ s x.val) *
        ‖if mask α then c * (K.rescaleJets s).value (n + 2) α x.val else 0‖) =
      ENNReal.ofReal ((s ^ 2)⁻¹ * ‖c‖) *
        ENNReal.ofReal (‖if mask α then K.value (n + 2) α x.val else 0‖ *
          (s ^ jetWordOrder α * jetPositionWeight κ s x.val)) := by
    split_ifs
    · simp only [JetKernel.rescaleJets, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hs]
      rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (norm_nonneg c))]
      congr 1
      ring
    · simp
  change (∑' α : Fin (n + 2) → JetLeg,
    ∑' x : {x : Fin (n + 2) → ℤ × ℤ // x pin = 0}, ENNReal.ofReal (((s ^ 2)⁻¹ * jetPositionWeight κ s x.val) *
    ‖if mask α then c * (K.rescaleJets s).value (n + 2) α x.val else 0‖)) = _
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [K.masked_mass_repin]
  unfold maskedDegreeNorm
  rw [← mul_assoc (Nat.factorial (n + 2) : ENNReal), ENNReal.mul_inv_cancel]
  · simp
  · exact_mod_cast Nat.factorial_ne_zero (n + 2)
  · simp

/-- Finite input norm supplies the literal real input series and its
exact mass; no summability premise is added to the primitive datum's
consumer. The color restriction and the choice of pivot are arbitrary. -/
theorem JetKernel.FiniteAt.masked_joint_summable_and_eq
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (pin : Fin (n + 2)) (c : ℂ)
    (mask : (Fin (n + 2) → JetLeg) → Prop) :
    let F := fun y : {y : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pin).2 = 0} =>
      ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
        ‖if mask (fun j => (y.val j).1) then c * (K.rescaleJets s).value (n + 2)
          (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖
    Summable F ∧ (∑' y, F y) =
      ((s ^ 2)⁻¹ * ‖c‖) * (n + 2).factorial * (K.maskedDegreeNorm κ s n mask).toReal := by
  dsimp only
  let F := fun y : {y : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pin).2 = 0} =>
    ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
      ‖if mask (fun j => (y.val j).1) then c * (K.rescaleJets s).value (n + 2)
        (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖
  have hF (y) : 0 ≤ F y :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le) (norm_nonneg _)
  have hmass := K.masked_joint_mass κ s hs.le n pin c mask
  have hm : K.maskedDegreeNorm κ s n mask < ⊤ :=
    lt_of_le_of_lt (K.maskedDegreeNorm_le κ s n mask) (hK.degreeNorm_lt_top hρ hs n)
  have ht : (∑' y, ENNReal.ofReal (F y)) ≠ ⊤ := by
    rw [hmass]
    finiteness
  have hsum : Summable F := by
    have hh := ENNReal.summable_toReal ht
    simpa only [ENNReal.toReal_ofReal (hF _)] using hh
  refine ⟨hsum, ?_⟩
  have hh := ENNReal.tsum_toReal_eq (fun y => ENNReal.ofReal_ne_top (r := F y))
  simp only [ENNReal.toReal_ofReal (hF _)] at hh
  rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (norm_nonneg c))] at hh
  exact hh.symm.trans (by ring)

/-- The same input-mass identity at the actual complete-word length.
The transport changes only finite index types; no physical field label
or occurrence is discarded. -/
theorem JetKernel.FiniteAt.masked_joint_of_length
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    (f d : ℕ) (hf : f = d + 2) (pin : Fin f) (c : ℂ)
    (mask : (Fin f → JetLeg) → Prop) :
    let F := fun y : {y : Fin f → JetLeg × (ℤ × ℤ) // (y pin).2 = 0} =>
      ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
        ‖if mask (fun j => (y.val j).1) then c * (K.rescaleJets s).value f
          (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖
    Summable F ∧ (∑' y, F y) =
      ((s ^ 2)⁻¹ * ‖c‖) * f.factorial *
        (K.maskedDegreeNorm κ s d (fun α => mask (fun j => α (Fin.cast hf j)))).toReal := by
  subst f
  exact hK.masked_joint_summable_and_eq hρ hs d pin c mask

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelOneStep_repin_weight`

```lean
theorem jetKernelOneStep_repin_weight {n: ℕ} (κ s: ℝ)
 (x: Fin n → ℤ × ℤ) (j: Fin n):
 jetPositionWeight κ s (fun k => x k - x j) = jetPositionWeight κ s x
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `JetKernel.masked_mass_repin`

```lean
theorem JetKernel.masked_mass_repin {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (κ s: ℝ) (n: ℕ) (pin: Fin (n + 2))
 (mask: (Fin (n + 2) → JetLeg) → Prop):
 (∑' α : Fin (n + 2) → JetLeg,
 ∑' x: {x: Fin (n + 2) → ℤ × ℤ // x pin = 0},
 ENNReal.ofReal (‖if mask α then K.value (n + 2) α x.val else 0‖ *
 (s ^ jetWordOrder α * jetPositionWeight κ s x.val))) =
 ∑' α : Fin (n + 2) → JetLeg,
 if mask α then K.sectorNorm κ s (n + 1) α else 0
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `JetKernel.maskedDegreeNorm_le`

```lean
theorem JetKernel.maskedDegreeNorm_le {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (κ s: ℝ) (n: ℕ)
 (mask: (Fin (n + 2) → JetLeg) → Prop):
 K.maskedDegreeNorm κ s n mask ≤ K.degreeNorm κ s n
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `JetKernel.masked_joint_mass`

```lean
theorem JetKernel.masked_joint_mass {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (κ s: ℝ) (hs: 0 ≤ s) (n: ℕ)
 (pin: Fin (n + 2)) (c: ℂ)
 (mask: (Fin (n + 2) → JetLeg) → Prop):
 (∑' y: {y: Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pin).2 = 0},
 ENNReal.ofReal (((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
 ‖if mask (fun j => (y.val j).1) then
 c * (K.rescaleJets s).value (n + 2)
 (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖)) =
 ENNReal.ofReal ((s ^ 2)⁻¹ * ‖c‖) *
 ((Nat.factorial (n + 2): ENNReal) * K.maskedDegreeNorm κ s n mask)
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `JetKernel.FiniteAt.masked_joint_summable_and_eq`

```lean
theorem JetKernel.FiniteAt.masked_joint_summable_and_eq
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs: 0 < s)
 (n: ℕ) (pin: Fin (n + 2)) (c: ℂ)
 (mask: (Fin (n + 2) → JetLeg) → Prop):
 let F := fun y: {y: Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pin).2 = 0} =>
 ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
 ‖if mask (fun j => (y.val j).1) then c * (K.rescaleJets s).value (n + 2)
 (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖
 Summable F ∧ (∑' y, F y) =
 ((s ^ 2)⁻¹ * ‖c‖) * (n + 2).factorial * (K.maskedDegreeNorm κ s n mask).toReal
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `JetKernel.FiniteAt.masked_joint_of_length`

```lean
theorem JetKernel.FiniteAt.masked_joint_of_length
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs: 0 < s)
 (f d: ℕ) (hf: f = d + 2) (pin: Fin f) (c: ℂ)
 (mask: (Fin f → JetLeg) → Prop):
 let F := fun y: {y: Fin f → JetLeg × (ℤ × ℤ) // (y pin).2 = 0} =>
 ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
 ‖if mask (fun j => (y.val j).1) then c * (K.rescaleJets s).value f
 (fun j => (y.val j).1) (fun j => (y.val j).2) else 0‖
 Summable F ∧ (∑' y, F y) =
 ((s ^ 2)⁻¹ * ‖c‖) * f.factorial *
 (K.maskedDegreeNorm κ s d (fun α => mask (fun j => α (Fin.cast hf j)))).toReal
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 
-/
