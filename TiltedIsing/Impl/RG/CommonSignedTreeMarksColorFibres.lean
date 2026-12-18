-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksColorCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import Mathlib.Tactic

/-! # Finite colour fibres at fixed complete input degrees -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped Classical BigOperators ENNReal

/-- For fixed degrees, retained subsets and colours recover the whole
datum. The same counting argument applies to vacuum and field sectors. -/
theorem correctionColorFibre_card_le
    {r : ℕ} {I : Type*} [Fintype I] (d : Fin r → ℕ)
    (selection : I → (v : Fin r) → Finset (Fin (d v + 2)))
    (color : I → (v : Fin r) → Fin (d v + 2) → Bool)
    (hi : Function.Injective (fun i => (selection i, color i))) :
    Fintype.card I ≤ ∏ v, 4 ^ (d v + 2) := by
  refine (Fintype.card_le_of_injective _ hi).trans_eq ?_
  rw [Fintype.card_prod]
  simp only [Fintype.card_pi, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← mul_pow]; norm_num

/-- The vacuum colour fibre is finite at each complete degree tuple. -/
theorem correctionVacuumColor_fibre {r : ℕ} (d : Fin r → ℕ) :
    ∃ inst : Fintype {i : SourceRGVacuumColorDatum r // i.degree = d},
      @Fintype.card _ inst ≤ ∏ v, 4 ^ (d v + 2) := by
  let I := {i : SourceRGVacuumColorDatum r // i.degree = d}
  let S (i : I) : (v : Fin r) → Finset (Fin (d v + 2)) :=
    i.property ▸ (fun v => (i.val.selection v).val)
  let C (i : I) : (v : Fin r) → Fin (d v + 2) → Bool := i.property ▸ i.val.color
  have hi : Function.Injective (fun i => (S i, C i)) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ h
    apply Subtype.ext
    rcases u with ⟨hr, a, e, A, color, hbalance, hzero, he⟩
    rcases v with ⟨hr', a', e', A', color', hbalance', hzero', he'⟩
    dsimp only at hu hv
    subst a
    subst a'
    have hS : (fun j => (A j).val) = fun j => (A' j).val := congrArg Prod.fst h
    have hC : color = color' := congrArg Prod.snd h
    have h := correctionSelectionData_injective (fun j => d j + 2)
      (a₁ := ⟨e,A⟩) (a₂ := ⟨e',A'⟩) hS
    have hdegree : e = e' := congrArg Sigma.fst h
    subst e'
    have hselection := eq_of_heq (Sigma.mk.inj h).2
    subst A'
    cases hC
    rfl
  letI : Fintype I := Fintype.ofInjective _ hi
  exact ⟨inferInstance, correctionColorFibre_card_le d S C hi⟩

/-- The retained field fibre is finite at each complete degree tuple. -/
theorem correctionFieldColor_fibre {r : ℕ} (d : Fin r → ℕ) :
    ∃ inst : Fintype {i : JetKernelOneStepColorDatum r // i.degree = d},
      @Fintype.card _ inst ≤ ∏ v, 4 ^ (d v + 2) := by
  let I := {i : JetKernelOneStepColorDatum r // i.degree = d}
  let S (i : I) : (v : Fin r) → Finset (Fin (d v + 2)) :=
    i.property ▸ (fun v => (i.val.selection v).val)
  let C (i : I) : (v : Fin r) → Fin (d v + 2) → Bool := i.property ▸ i.val.color
  have hi : Function.Injective (fun i => (S i, C i)) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ h
    apply Subtype.ext
    rcases u with ⟨hr, a, e, A, color, hbalance, hnonconstant, he⟩
    rcases v with ⟨hr', a', e', A', color', hbalance', hnonconstant', he'⟩
    dsimp only at hu hv
    subst a
    subst a'
    have hS : (fun j => (A j).val) = fun j => (A' j).val := congrArg Prod.fst h
    have hC : color = color' := congrArg Prod.snd h
    have h := correctionSelectionData_injective (fun j => d j + 2)
      (a₁ := ⟨e,A⟩) (a₂ := ⟨e',A'⟩) hS
    have hdegree : e = e' := congrArg Sigma.fst h
    subst e'
    have hselection := eq_of_heq (Sigma.mk.inj h).2
    subst A'
    cases hC
    rfl
  letI : Fintype I := Fintype.ofInjective _ hi
  exact ⟨inferInstance, correctionColorFibre_card_le d S C hi⟩

/-- Summing the rows in each fixed-degree colour fibre spends exactly
its allotted cardinality bound. -/
theorem correctionColorFibre_tsum_le
    {I D : Type*} (degree : I → D) (cost : D → ℕ) (hcost : ∀ d, 0 < cost d)
    (row : I → ℝ≥0∞) (bound : D → ℝ≥0∞)
    (hc : ∀ d, ∃ inst : Fintype {i // degree i = d}, @Fintype.card _ inst ≤ cost d)
    (hrow : ∀ i, (cost (degree i) : ℝ≥0∞) * row i ≤ bound (degree i)) :
    (∑' i, row i) ≤ ∑' d, bound d := by
  rw [← ENNReal.tsum_fiberwise row degree]
  refine ENNReal.tsum_le_tsum fun d => ?_
  obtain ⟨F, hF⟩ := hc d
  letI := F
  change (∑' i : {i // degree i = d}, row i.val) ≤ bound d
  have hn : (cost d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hcost d).ne'
  have ht : (cost d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h (i : {i // degree i = d}) : row i.val ≤ bound d / (cost d : ℝ≥0∞) := by
    apply (ENNReal.le_div_iff_mul_le (.inl hn) (.inl ht)).mpr
    simpa only [mul_comm, i.property] using hrow i.val
  calc
    _ = ∑ i : {i // degree i = d}, row i.val := tsum_fintype _
    _ ≤ ∑ _ : {i // degree i = d}, bound d / (cost d : ℝ≥0∞) :=
      Finset.sum_le_sum (fun i _ => h i)
    _ ≤ (cost d : ℝ≥0∞) * (bound d / (cost d : ℝ≥0∞)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) bot_le
    _ = bound d := by
      rw [mul_comm, ENNReal.div_mul_cancel hn ht]

/-- The canonical self indices inherit the field fibre count because
the one-input datum determines the degree and number retained. -/
theorem correctionSelfDatum_injective :
    Function.Injective JetKernelOneStepCanonicalSelfIndex.datum := by
  rintro ⟨f, ⟨c, hc⟩, S, B⟩ ⟨f', ⟨c', hc'⟩, S', B'⟩ h
  have hf : f = f' :=
    congrArg (fun d : JetKernelOneStepColorDatum 1 => d.degree 0) h
  subst f'
  have hret : f-c = f-c' :=
    congrArg (fun d : JetKernelOneStepColorDatum 1 => d.retained 0) h
  have hcc : c = c' := by
    have h₁ := Finset.mem_range.mp hc
    have h₂ := Finset.mem_range.mp hc'
    omega
  subst c'
  let selection (d : JetKernelOneStepColorDatum 1) :
      Σ f : Fin 1 → ℕ, Σ c : Fin 1 → ℕ, JetKernelOneStepSelections (fun j => f j + 2) c :=
    ⟨d.degree, d.retained, d.selection⟩
  have hS : S = S' := by
    have h₁ := eq_of_heq (Sigma.mk.inj (congrArg selection h)).2
    exact eq_of_heq (Sigma.mk.inj h₁).2
  subst S'
  let color (d : JetKernelOneStepColorDatum 1) :
      Σ f : Fin 1 → ℕ, (j : Fin 1) → Fin (f j+2) → Bool :=
    ⟨d.degree, d.color⟩
  have hB : B.val = B'.val :=
    eq_of_heq (Sigma.mk.inj (congrArg color h)).2
  cases Subtype.ext hB
  rfl

end TiltedIsing.Impl.RG.P188
