-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNormSummability
public import TiltedIsing.Impl.RG.JetKernelLowDerivatives
import Mathlib.Tactic

/-!
# The factorial-normalized form on actual low families

§5.4.1 [`sec:infrared-scales`]. Each jet is an actual
iterated directional derivative, in the two coordinate directions.
There is no independent choice of the derivative-labeled test slots.
The summability condition concerns the one low family that supplies
the freely summed anchor. All other low families are bounded by their
finite spectral masses.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Families of low functions, one function per occurrence and field label. -/
abbrev JetLowFamily (R : ℝ) (n : ℕ) := Fin n → (α : Fin 4) → JetLowFunction R α

/-- Coordinate derivatives specified by the derivative multi-index.
The two directions are 1 and i in the real momentum plane ℂ. -/
@[expose] noncomputable def JetLowFunction.jet {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (m : JetMultiIndex) : JetLowFunction R α :=
  φ.iteratedDirectional (List.replicate (m.val 0) 1 ++ List.replicate (m.val 1) Complex.I)

/-- The derivative value on a lattice site, with its actual field label. -/
@[expose] noncomputable def JetLowFamily.jetValue {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (i : Fin n) (a : JetLeg) (x : ℤ × ℤ) : ℂ :=
  ((φ i a.1).jet a.2).value (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ)

/-- All derivative labels of the first family are lattice summable.
Smooth compactly supported interior spectral densities supply this
property; the definition retains exactly the convergence property used
by the position-space form. -/
@[expose] def JetLowFamily.SummableFirst {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) : Prop :=
  ∀ a : JetLeg, Summable (fun x : ℤ × ℤ => ‖φ.jetValue 0 a x‖)

/-- The actual low-family form, including the source's factorial and
the finite sum over every field and derivative label. -/
@[expose] noncomputable def JetKernel.lowForm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) : ℂ :=
  (Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ a : Fin (n + 2) → JetLeg,
    ∑' x : Fin (n + 2) → ℤ × ℤ,
      K.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)

/-- Occurrence permutations act bijectively on words of labels or
positions, retaining repeated entries. -/
@[expose] def jetOccurrencePermute {n : ℕ} {A : Type*} (π : Equiv.Perm (Fin n)) :
    (Fin n → A) ≃ (Fin n → A) where
  toFun a := a ∘ π
  invFun a := a ∘ π.symm
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

/-- Θ is alternating in the low families. Both positions and jet words
are reindexed; antisymmetry is applied before taking absolute values. -/
theorem JetKernel.lowForm_permute {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2))
    (π : Equiv.Perm (Fin (n + 2))) :
    K.lowForm n (fun i => φ (π i)) = (Equiv.Perm.sign π : ℂ) * K.lowForm n φ := by
  have hh (a : Fin (n + 2) → JetLeg) :
      (∑' x : Fin (n + 2) → ℤ × ℤ,
        K.value (n + 2) (a ∘ π) x * ∏ i,
          JetLowFamily.jetValue (fun j => φ (π j)) i ((a ∘ π) i) (x i)) =
      (Equiv.Perm.sign π : ℂ) * ∑' x : Fin (n + 2) → ℤ × ℤ,
        K.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i) := by
    rw [← (jetOccurrencePermute (A := ℤ × ℤ) π).tsum_eq
      (fun x => K.value (n + 2) (a ∘ π) x * ∏ i,
        JetLowFamily.jetValue (fun j => φ (π j)) i ((a ∘ π) i) (x i))]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    change K.value (n + 2) (a ∘ π) (x ∘ π) *
      (∏ i, φ.jetValue (π i) (a (π i)) (x (π i))) = _
    rw [K.antisymmetric]
    have hp := Equiv.prod_comp π (fun i => φ.jetValue i (a i) (x i))
    rw [hp]
    ring
  unfold lowForm
  rw [← (jetOccurrencePermute (A := JetLeg) π).sum_comp
    (fun a => ∑' x : Fin (n + 2) → ℤ × ℤ,
      K.value (n + 2) a x * ∏ i,
        JetLowFamily.jetValue (fun j => φ (π j)) i (a i) (x i))]
  change _ * (∑ a, ∑' x, K.value (n + 2) (a ∘ π) x * ∏ i,
    JetLowFamily.jetValue (fun j => φ (π j)) i ((a ∘ π) i) (x i)) = _
  simp_rw [hh]
  rw [← Finset.mul_sum]
  ring

/-- Absolute convergence of each ordered sector of Θ, obtained from
the norm and the actual derivative low functions. No envelope premise
is imposed on recursively constructed kernels. -/
theorem JetKernel.FiniteAt.lowForm_sector_summable {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) {R : ℝ}
    (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (a : Fin (n + 2) → JetLeg) :
    Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖K.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖) := by
  let M := fun i : Fin (n + 1) =>
    ∫ q, ‖((φ i.succ (a i.succ).1).jet (a i.succ).2).density q‖
      ∂((φ i.succ (a i.succ).1).jet (a i.succ).2).spectralMeasure
  let F := fun x : Fin (n + 2) → ℤ × ℤ =>
    ∏ i : Fin (n + 1), φ.jetValue i.succ (a i.succ) (x i.succ)
  have hF (x : Fin (n + 2) → ℤ × ℤ) : ‖F x‖ ≤ ∏ i, M i := by
    dsimp only [F]
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact ((φ i.succ (a i.succ).1).jet (a i.succ).2).norm_value_le _
  have hh := K.sectorForm_summable (n + 1) a (hK.pinned_summable hκ hρ hs n a)
    (fun x => φ.jetValue 0 (a 0) x) (hφ (a 0)) F (∏ i, M i) hF
  apply hh.congr
  intro x
  rw [Fin.prod_univ_succ]
  dsimp [F]
  congr 1
  ring

/-- Scalar multiplication acts on Θ with the same scalar. -/
theorem JetKernel.lowForm_smul {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (c : ℂ) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) :
    (K.smul c).lowForm n φ = c * K.lowForm n φ := by
  simp only [lowForm, smul, mul_assoc, tsum_mul_left, ← Finset.mul_sum]
  ring

/-- Addition acts on Θ by addition, justified by the absolute
convergence already obtained from both kernel norms. -/
theorem JetKernel.FiniteAt.lowForm_add {p : Fin 2 → ℝ × ℝ}
    {K L : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) {R : ℝ}
    (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) :
    (K.add L).lowForm n φ = K.lowForm n φ + L.lowForm n φ := by
  have hh (a : Fin (n + 2) → JetLeg) :
      (∑' x : Fin (n + 2) → ℤ × ℤ,
        (K.value (n + 2) a x + L.value (n + 2) a x) *
          ∏ i, φ.jetValue i (a i) (x i)) =
      (∑' x : Fin (n + 2) → ℤ × ℤ, K.value (n + 2) a x *
        ∏ i, φ.jetValue i (a i) (x i)) +
      ∑' x : Fin (n + 2) → ℤ × ℤ, L.value (n + 2) a x *
        ∏ i, φ.jetValue i (a i) (x i) := by
    simp only [add_mul]
    exact (hK.lowForm_sector_summable hκ hρ hs n φ hφ a).of_norm.tsum_add
      (hL.lowForm_sector_summable hκ hρ hs n φ hφ a).of_norm
  simp only [lowForm, add, hh, Finset.sum_add_distrib, mul_add]

end TiltedIsing.Impl.RG
