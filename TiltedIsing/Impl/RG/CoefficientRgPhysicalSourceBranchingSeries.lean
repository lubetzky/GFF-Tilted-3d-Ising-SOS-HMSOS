-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranching
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryDegreeMass
public import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # Complete-degree series for contracted one-source coefficients -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- At even complete input degree the physical ordinary mass, with its
engineering weight, is exactly the corresponding contribution to the
ordinary endpoint norm (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGChildMassTerm_ordinary_weighted_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {V : JetKernel p} {κ ρ s : ℝ}
    (hV : V.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    (b : ℝ) (n : ℕ) (hn : Even (n + 2)) (pin : Fin (n + 2)) :
    (ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) *
      (∑' z, sourceRGChildMassTerm False pin κ s b V.value z) =
      V.oneStepInputDegreeMass κ ρ s (n + 2) := by
  have hm := (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ hs b n pin).2
  rw [hm, JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have he := jetKernelOneStep_input_engineering (n + 2) hn ρ s hρ hs
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
    ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2))] at he
  push_cast at he
  rw [← he]
  have hf : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- A bound at each complete degree on a one-source branching coefficient
gives an absolutely convergent series over complete degrees, marked slots,
and branching arities. The ordinary endpoint factor is retained after
summation (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceFlowBranchingSeries_of_counted_bound
    {a τ lam B : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hreserve : a + 4 * τ ≤ 1)
    {V K : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n) (hK : ∀ n, 0 ≤ K n)
    (hVs : Summable V) (hKs : Summable K)
    (hsmall : lam * (∑' n, V n) ≤ 1 / 2)
    (F : (r : ℕ) → Fin (r + 2) → (Fin (r + 2) → ℕ) → ℂ)
    (hF : ∀ r i f, ‖F r i f‖ ≤ B *
      (jetKernelOneStepCountedBranching f a τ lam *
        ∏ l, Function.update (fun _ : Fin (r + 2) => V) i K l (f l))) :
    let G (z : Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ) := F z.1 z.2.1 z.2.2
    Summable (fun z => ‖G z‖) ∧
      (∑' z, ‖G z‖) ≤ B * (2 * (lam * (∑' n, V n)) * ∑' n, K n) := by
  intro G
  let M (r : ℕ) (i : Fin (r + 2)) (f : Fin (r + 2) → ℕ) :=
    jetKernelOneStepCountedBranching f a τ lam *
      ∏ l, Function.update (fun _ : Fin (r + 2) => V) i K l (f l)
  have hM (r : ℕ) (i : Fin (r + 2)) : Summable (M r i) := by
    let A := Function.update (fun _ : Fin (r + 2) => V) i K
    have hA (l : Fin (r + 2)) : (∀ n, 0 ≤ A l n) ∧ Summable (A l) := by
      by_cases hl : l = i
      · subst l
        simpa [A] using And.intro hK hKs
      · simpa [A, Function.update_of_ne hl] using And.intro hV hVs
    exact (jetKernelOneStep_counted_branching_norm (by omega) a τ lam ha hτ hlam hreserve
      A (fun l => (hA l).1) (fun l => (hA l).2)).1
  have hMn (r : ℕ) (i : Fin (r + 2)) (f : Fin (r + 2) → ℕ) : 0 ≤ M r i f := by
    apply mul_nonneg
    · unfold jetKernelOneStepCountedBranching
      positivity
    · apply Finset.prod_nonneg
      intro l _
      by_cases hl : l = i
      · subst l
        simpa using hK (f i)
      · simpa [Function.update_of_ne hl] using hV (f l)
  let m (z : Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ) := M z.1 z.2.1 z.2.2
  have hblock (r : ℕ) :
      Summable (fun x : Σ _ : Fin (r + 2), Fin (r + 2) → ℕ => M r x.1 x.2) ∧
        (∑' x : Σ _ : Fin (r + 2), Fin (r + 2) → ℕ, M r x.1 x.2) =
          sourceFlowCountedBranching r a τ lam V K := by
    have hb : Summable (fun z : Σ _ : Fin (r + 2), Fin (r + 2) → ℕ => M r z.1 z.2) :=
      (summable_sigma_of_nonneg
        (fun z : Σ _ : Fin (r + 2), Fin (r + 2) → ℕ => hMn r z.1 z.2)).mpr
        ⟨hM r, Summable.of_finite⟩
    refine ⟨hb, ?_⟩
    calc
      _ = ∑' i : Fin (r + 2), ∑' f, M r i f :=
        Summable.tsum_sigma' (f := fun z : Σ _ : Fin (r + 2), Fin (r + 2) → ℕ =>
          M r z.1 z.2) (hM r) hb
      _ = _ := tsum_fintype (fun i : Fin (r + 2) => ∑' f, M r i f)
  have htotal := sourceFlowCountedBranching_tsum_le_of_reserve ha hτ hlam hreserve
    hV hK hVs hKs hsmall
  have hms : Summable m := (summable_sigma_of_nonneg (fun z : Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ => hMn z.1 z.2.1 z.2.2)).mpr
    ⟨fun r => (hblock r).1, htotal.1.congr fun r => (hblock r).2.symm⟩
  have hmonotone (z : Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ) : ‖G z‖ ≤ B * m z :=
    hF z.1 z.2.1 z.2.2
  have hs := (hms.mul_left B).of_nonneg_of_le (fun z => norm_nonneg (G z)) hmonotone
  refine ⟨hs, (hs.tsum_le_tsum hmonotone (hms.mul_left B)).trans ?_⟩
  have he : (∑' z, m z) = ∑' r, sourceFlowCountedBranching r a τ lam V K := by
    calc
      _ = ∑' r, ∑' z : Σ _ : Fin (r + 2), Fin (r + 2) → ℕ, M r z.1 z.2 :=
        Summable.tsum_sigma' (f := m) (fun r => (hblock r).1) hms
      _ = _ := tsum_congr fun r => (hblock r).2
  rw [tsum_mul_left, he]
  exact mul_le_mul_of_nonneg_left htotal.2 hB

end TiltedIsing.Impl.RG
