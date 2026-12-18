-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointQuotientMixedMass
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartDatum
import Mathlib.Tactic

/-! # The mixed spatial bound in the normalized ordinary chart coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
private theorem quotientInput_pinned_normalized
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ s : ℝ) (hs : 0 < s)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ) (i : Fin (r + 1))
    (pivot : Fin (d.family.words i).length) :
    (∑ y : {y : Fin (d.family.words i).length → JetLeg × Q[Γ] // (y pivot).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖((d.degree i + 2).factorial : ℂ)⁻¹ * d.quotientInput Γ τ κ s u i
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖) =
      finiteVolumeJetChartColorMass Γ (u i) (d.degree i) (d.color i) := by
  let ei := finCongr (d.length i)
  let X := JetLeg × Q[Γ]
  let G := {y : Fin (d.degree i + 2) → X // (y (ei pivot)).2 = 0}
  let F := {y : Fin (d.family.words i).length → X // (y pivot).2 = 0}
  let reindex : G ≃ F :=
    { toFun := fun y => ⟨y.val ∘ ei, y.property⟩
      invFun := fun y => ⟨y.val ∘ ei.symm, by simpa [Function.comp_apply] using y.property⟩
      left_inv := by intro y; ext j <;> simp [Function.comp_apply]
      right_inv := by intro y; ext j <;> simp [Function.comp_apply] }
  have hcast {m n : ℕ} (h : m = n) (z : Fin n → Q[Γ]) :
      finiteVolumeJetBBFPositionWeight Γ κ s (z ∘ Fin.cast h) =
        finiteVolumeJetBBFPositionWeight Γ κ s z := by
    subst n
    rfl
  have hterm (y : G) :
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => ((reindex y).val j).2)) *
        ‖((d.degree i + 2).factorial : ℂ)⁻¹ * d.quotientInput Γ τ κ s u i
          (fun j => ((reindex y).val j).1) (fun j => ((reindex y).val j).2)‖ =
      ((d.degree i + 2).factorial : ℝ)⁻¹ *
        (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
          ‖finiteVolumeBBFRescaledInput Γ τ κ s (u i) (d.degree i) (d.color i)
            (fun j => (y.val j).1) (fun j => (y.val j).2)‖) := by
    change ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      ((fun j => (y.val j).2) ∘ Fin.cast (d.length i))) *
        ‖((d.degree i + 2).factorial : ℂ)⁻¹ * d.quotientInput Γ τ κ s u i
          (fun j => (y.val (ei j)).1) (fun j => (y.val (ei j)).2)‖ = _
    rw [hcast]
    have he (j : Fin (d.degree i + 2)) : ei (Fin.cast (d.length i).symm j) = j :=
      ei.apply_symm_apply j
    have ha : (fun j => (y.val (ei j)).1) ∘ Fin.cast (d.length i).symm =
        fun j => (y.val j).1 := funext fun j => congrArg (fun j => (y.val j).1) (he j)
    have hx : (fun j => (y.val (ei j)).2) ∘ Fin.cast (d.length i).symm =
        fun j => (y.val j).2 := funext fun j => congrArg (fun j => (y.val j).2) (he j)
    rw [JetKernelOneStepColorDatum.quotientInput, ha, hx, norm_mul, norm_inv, Complex.norm_natCast]
    ring
  rw [← reindex.sum_comp]
  simp only [hterm, ← Finset.mul_sum]
  have hmass := finiteVolumeBBFRescaledInput_pinned_mass Γ τ hτ κ s hs (u i)
    (d.degree i) (d.color i) (ei pivot)
  rw [tsum_fintype] at hmass
  rw [hmass]
  have hfac : ((d.degree i + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The datum with one ordinary ultraviolet error has its ordinary
mass factors in the actual color slices of the compensated, periodized,
and discrepancy charts. The distinguished row keeps its absolute mass,
so the bound has no torus volume factor (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientMixedChartMajorant_le
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s Λ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (root err : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (X U : FiniteVolumeJetChart Γ)
    (marked : (Fin (d.family.words root).length → JetLeg) →
      (Fin (d.family.words root).length → Q[Γ]) → ℂ) :
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let K (i : Fin (r + 1)) : (Fin (d.family.words i).length → JetLeg) →
        (Fin (d.family.words i).length → Q[Γ]) → ℂ :=
      if h : i = root then h.symm ▸ marked else fun α z =>
        ((d.degree i + 2).factorial : ℂ)⁻¹ * d.quotientInput Γ τ κ s u i α z
    let B := ∑ z : Fin (d.family.words root).length → JetLeg × Q[Γ],
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2)) *
        ‖marked (fun j => (z j).1) (fun j => (z j).2)‖
    let V (_ : Fin d.external → JetLeg) (z : Fin d.external → Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s z
    (∑ z, jetKernelOneStepCompleteMajorant d.family g K 1 V z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
          Sum.elim d.family.blackVertex d.family.whiteVertex j = i})) : ℝ) *
        ((B * ∏ i ∈ Finset.univ.erase root,
          finiteVolumeJetChartColorMass Γ (u i) (d.degree i) (d.color i)) * Λ ^ r) := by
  intro u K B V
  let N (i : Fin (r + 1)) :=
    if i = root then B else finiteVolumeJetChartColorMass Γ (u i) (d.degree i) (d.color i)
  have hK (i : Fin (r + 1)) (hi : i ≠ root) (α : Fin (d.family.words i).length → JetLeg)
      (z : Fin (d.family.words i).length → Q[Γ]) (t : Q[Γ]) :
      ‖K i α (fun j => z j + t)‖ = ‖K i α z‖ := by
    simp only [K, dite_eq_right hi, JetKernelOneStepColorDatum.quotientInput]
    exact congrArg (fun c : ℂ => ‖((d.degree i + 2).factorial : ℂ)⁻¹ * c‖)
      (finiteVolumeBBFRescaledInput_translate Γ τ κ s (u i) (d.degree i) (d.color i)
        (α ∘ Fin.cast (d.length i).symm) (z ∘ Fin.cast (d.length i).symm) t)
  have h := witnessEndpoint_quotientMixedMajorant_le Γ d.family g ht κ s Λ hκ hs hΛ hline
    root pivot K hK N
    (fun i hi => by
      simpa only [K, dite_eq_right hi, N, ite_eq_right hi] using
        (quotientInput_pinned_normalized d Γ τ hτ κ s hs u i (pivot i)).le)
    (by simp only [K, dite_true, N, ite_true, B, le_refl])
  have hprod : (∏ i, N i) =
      B * ∏ i ∈ Finset.univ.erase root,
        finiteVolumeJetChartColorMass Γ (u i) (d.degree i) (d.color i) := by
    rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ root)]
    simp only [N, ite_true]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi))
  exact h.trans_eq (by rw [hprod]; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Summing the signed mixed contraction over all external labels and
positions is controlled by the full positive majorant. In the vacuum
sector the external type is a singleton, so this also bounds the scalar
coefficient with the same absolute root mass (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientContractionMass_le_completeMajorant
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (K : (i : Fin (r + 1)) →
      (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Q[Γ]) → ℂ)
    (κ s : ℝ) :
    let W (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x
    (∑ α : Fin n → JetLeg, ∑ x : Fin n → Q[Γ], W α x * ‖jetKernelOneStepContraction a g K α x‖) ≤
      ∑ z, jetKernelOneStepCompleteMajorant a g K 1 W z := by
  intro W
  let I := Fin (q + q) → JetLeg × Q[Γ]
  let O := (Fin n → JetLeg) × (Fin n → Q[Γ])
  let e : O × I ≃ (Fin (q + q + n) → JetLeg × Q[Γ]) :=
    { toFun := fun u => jetKernelOneStepOccurrences u.2 u.1.1 u.1.2
      invFun := fun z =>
        ((fun i => (z (Fin.natAdd (q + q) i)).1, fun i => (z (Fin.natAdd (q + q) i)).2),
          fun i => z (Fin.castAdd n i))
      left_inv := by
        rintro ⟨⟨α, x⟩, z⟩
        simp only [jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right]
      right_inv := by
        intro z
        funext i
        induction i using Fin.addCases <;>
          simp only [jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right] }
  have he (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) (z : I) :
      jetKernelOneStepCompleteMajorant a g K 1 W (e ((α, x), z)) =
        W α x * jetKernelOneStepKernelMajorant a g K 1 α x z :=
    jetKernelOneStepCompleteMajorant_occurrences a g K 1 W α x z
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro α _
  apply Finset.sum_le_sum
  intro x _
  simp only [he, ← Finset.mul_sum]
  have h := (jetKernelOneStepContraction_le_majorant_of_summable a heven g A B 1 zero_le_one
    hg hA hB K α x Summable.of_finite).2
  rw [tsum_fintype] at h
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)

end TiltedIsing.Impl.Transfer
