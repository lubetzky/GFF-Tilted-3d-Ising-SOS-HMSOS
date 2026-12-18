-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedChild

/-! # Planar sourced input masses in complete-word colour sectors -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The summand of the planar sourced norm, restricted to one complete
word colour sector. -/
@[expose] noncomputable def planarSourcedJetColorTerm
    {m n : ℕ} (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (b : Fin (n + 2) → Bool) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → ℤ × ℤ) : ℝ :=
  if jetKernelOneStepWordColorMask b a then
    (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial) *
      (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) *
        ‖K n a x‖
  else 0

theorem planarSourcedJetColorTerm_nonneg
    {m n : ℕ} (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (b : Fin (n + 2) → Bool) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → ℤ × ℤ) :
    0 ≤ planarSourcedJetColorTerm e K κ ρ s b a x := by
  unfold planarSourcedJetColorTerm
  split_ifs <;> positivity

/-- The colour sectors partition the planar sourced degree mass exactly.
Summation over the positions of the sources is absent from both sides. -/
theorem planarSourcedJetRowNorm_eq_sum_color
    {m : ℕ} (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows) (κ ρ s : ℝ) :
    planarSourcedJetRowNorm e K 2 κ ρ s =
      ∑' n : ℕ, ∑ b : Fin (n + 2) → Bool,
        ∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s b a x) := by
  unfold planarSourcedJetRowNorm
  apply tsum_congr
  intro n
  simp only [tsum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr
  intro x
  simp [planarSourcedJetColorTerm, jetKernelOneStepWordColorMask_iff, apply_ite]

/-- A finite planar sourced norm supplies a summable real mass on each
complete colour word, with its mass given by the corresponding norm slice. -/
theorem planarSourcedJetColorTerm_hasSum
    {m n : ℕ} (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (hK : planarSourcedJetRowNorm e K 2 κ ρ s < ⊤) (b : Fin (n + 2) → Bool) :
    HasSum (fun y : Fin (n + 2) → JetLeg × (ℤ × ℤ) =>
      planarSourcedJetColorTerm e K κ ρ s b (fun j => (y j).1) (fun j => (y j).2))
      (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s b a x)).toReal := by
  let f (y : (Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)) :=
    planarSourcedJetColorTerm e K κ ρ s b y.1 y.2
  have hsum : (∑' y, ENNReal.ofReal (f y)) =
      ∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s b a x) :=
    ENNReal.tsum_prod'
  have hle : (∑' y, ENNReal.ofReal (f y)) ≤ planarSourcedJetRowNorm e K 2 κ ρ s := by
    rw [hsum, planarSourcedJetRowNorm_eq_sum_color]
    exact (Finset.single_le_sum (f := fun b =>
      ∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s b a x))
      (fun _ _ => bot_le) (Finset.mem_univ b)).trans
      (ENNReal.le_tsum (f := fun k => ∑ b : Fin (k + 2) → Bool,
        ∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s b a x)) n)
  have hf : ∀ y, 0 ≤ f y := fun y =>
    planarSourcedJetColorTerm_nonneg e K κ ρ s hρ hs b y.1 y.2
  have hfs : Summable f := by
    have h := NNReal.summable_coe.mpr
      (ENNReal.summable_toNNReal_of_tsum_ne_top (hle.trans_lt hK).ne)
    simpa only [Function.comp_apply, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (hf _)] using h
  have hF : HasSum f
      (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s b a x)).toReal := by
    rw [← hsum, ← ENNReal.ofReal_tsum_of_nonneg hf hfs, ENNReal.toReal_ofReal (tsum_nonneg hf)]
    exact hfs.hasSum
  let E : (Fin (n + 2) → JetLeg × (ℤ × ℤ)) ≃
      (Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ) :=
    { toFun := fun y => (fun j => (y j).1, fun j => (y j).2)
      invFun := fun y j => (y.1 j, y.2 j)
      left_inv := fun y => by funext j; rfl
      right_inv := fun y => rfl }
  exact E.hasSum_iff.mpr hF

end TiltedIsing.Impl.RG
