-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusGaussianMarks
import Mathlib.Tactic

/-! # The reference coefficients are colour balanced

The carrier keeps only
balanced words (`JetKernel.support`, `InfraredBalancedLabels`: as many
even labels as odd ones), and the bulk lift `finiteVolumeBulkLift`
discards every unbalanced sector (`jetRestoreRelative`). This file proves
that nothing is discarded: every coefficient of the reference action is
supported on colour-balanced words.

* Every bare insertion has even degree (four or two), so the original
 slots contain as many even (black) as odd (white) positions
 (`referenceUV_bareSlot_colour_balanced`, by the involution `k ↦ k ± 1`).
 A retained selection contracts as many fast black as fast white slots
 (the filter of `referenceUV_bareSelections`), hence the retained word
 is colour balanced (`referenceUV_bareRetainedWord_balanced`).
* Consequently the alternating coefficient measure vanishes on every
 unbalanced word (`referenceUV_torusCoefficient_eq_zero_of_unbalanced`),
 so does every ultraviolet limit with a geometric rate
 (`referenceUV_eq_zero_of_geometric_weighted`), and the mark kernel of
 the UV-limit family vanishes on unbalanced jet words
 (`referenceTorus_twistedMarkKernel_eq_zero_of_unbalanced`).
* `referenceTorus_initialMarks_irrelevant_gaussian_balanced`: the marks
 for the Gaussian reference potential, with the balance clause added.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Number of entries of a reference label word with colour bit `c`. -/
@[expose] noncomputable def referenceUV_colourCount {f : ℕ} (α : Fin f → Bool × Bool)
    (c : Bool) : ℕ :=
  (Finset.univ.filter fun i => (α i).2 = c).card

/-- A reference label word is colour balanced. -/
@[expose] def ReferenceUVColourBalanced {f : ℕ} (α : Fin f → Bool × Bool) : Prop :=
  referenceUV_colourCount α true = referenceUV_colourCount α false

theorem referenceUV_colourCount_comp_perm {f : ℕ} (α : Fin f → Bool × Bool)
    (p : Equiv.Perm (Fin f)) (c : Bool) :
    referenceUV_colourCount (α ∘ p) c = referenceUV_colourCount α c := by
  unfold referenceUV_colourCount
  apply Finset.card_bij (fun i _ => p i)
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact p.injective h
  · intro j hj
    refine ⟨p.symm j, ?_, by simp⟩
    simpa using hj

theorem referenceUV_colourBalanced_comp_perm {f : ℕ} (α : Fin f → Bool × Bool)
    (p : Equiv.Perm (Fin f)) :
    ReferenceUVColourBalanced (α ∘ p) ↔ ReferenceUVColourBalanced α := by
  simp only [ReferenceUVColourBalanced, referenceUV_colourCount_comp_perm]

/-- The flip `k ↦ k + 1` (even `k`), `k ↦ k - 1` (odd `k`). -/
private def slotFlip (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

private theorem slotFlip_lt {d k : ℕ} (hd : d % 2 = 0) (hk : k < d) : slotFlip k < d := by
  unfold slotFlip; split_ifs <;> omega

private theorem slotFlip_mod (k : ℕ) : slotFlip k % 2 = 0 ↔ ¬ k % 2 = 0 := by
  unfold slotFlip; split_ifs <;> omega

private theorem slotFlip_slotFlip (k : ℕ) : slotFlip (slotFlip k) = k := by
  unfold slotFlip; split_ifs <;> omega

/-- The original slots of the bare insertions have as many even as odd
positions: every insertion has even degree. -/
theorem referenceUV_bareSlot_colour_balanced (r q : ℕ) :
    Fintype.card {z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q) //
        z.2.val % 2 = 0} =
      Fintype.card {z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q) //
        ¬ z.2.val % 2 = 0} := by
  have hd (i : Fin (r+q)) : referenceUV_bareDegree r q i % 2 = 0 := by
    unfold referenceUV_bareDegree; split_ifs <;> rfl
  let F : JetKernelOneStepInputSlots (referenceUV_bareDegree r q) →
      JetKernelOneStepInputSlots (referenceUV_bareDegree r q) :=
    fun z => ⟨z.1, ⟨slotFlip z.2.val, slotFlip_lt (hd z.1) z.2.isLt⟩⟩
  have hF (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) : F (F z) = z := by
    rcases z with ⟨i, k⟩
    simp only [F, slotFlip_slotFlip]
  refine Fintype.card_congr
    { toFun := fun z => ⟨F z.1, fun h => (slotFlip_mod _).1 h z.2⟩
      invFun := fun z => ⟨F z.1, (slotFlip_mod _).2 z.2⟩
      left_inv := fun z => Subtype.ext (hF z.1)
      right_inv := fun z => Subtype.ext (hF z.1) }

/-- **The retained word of a selection is colour balanced.** -/
theorem referenceUV_bareRetainedWord_balanced {r q f : ℕ} (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) :
    ReferenceUVColourBalanced (referenceUV_bareRetainedWord χ s) := by
  classical
  set e := jetKernelOneStepInputEnum (referenceUV_bareDegree r q)
  set role := referenceUV_bareRole s.val
  set S : Finset (ReferenceUVBareSlot r q) := s.val
  let col : ReferenceUVBareSlot r q → Prop := fun j => (e.symm j).2.val % 2 = 0
  have hs := (Finset.mem_filter.mp s.property).2
  -- all slots: as many even as odd
  have hall : (Finset.univ.filter col).card = (Finset.univ.filter fun j => ¬ col j).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have h := referenceUV_bareSlot_colour_balanced r q
    rw [← Fintype.card_congr (e.subtypeEquiv (p := fun z => z.2.val % 2 = 0)
      (q := col) (fun z => by simp only [col]; rw [e.symm_apply_apply])),
      ← Fintype.card_congr (e.subtypeEquiv (p := fun z => ¬ z.2.val % 2 = 0)
      (q := fun j => ¬ col j) (fun z => by simp only [col]; rw [e.symm_apply_apply]))]
    exact h
  -- roles off the selection
  have hrole (j : ReferenceUVBareSlot r q) :
      role j = (if j ∈ S then .external else if col j then .fastBlack else .fastWhite) := rfl
  have hB : firstTreeRoleCount role .fastBlack =
      (Finset.univ.filter fun j => j ∉ S ∧ col j).card := by
    rw [firstTreeRoleCount, Fintype.card_subtype]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrole]
    split_ifs <;> simp_all
  have hW : firstTreeRoleCount role .fastWhite =
      (Finset.univ.filter fun j => j ∉ S ∧ ¬ col j).card := by
    rw [firstTreeRoleCount, Fintype.card_subtype]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrole]
    split_ifs <;> simp_all
  have hE : firstTreeRoleCount role .external = S.card := by
    rw [firstTreeRoleCount, Fintype.card_subtype]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrole]
    split_ifs <;> simp_all
  have hsplit (P : ReferenceUVBareSlot r q → Prop) [DecidablePred P] :
      (Finset.univ.filter P).card =
        (S.filter P).card + (Finset.univ.filter fun j => j ∉ S ∧ P j).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P)
      (p := fun j => j ∈ S)]
    congr 2
    · ext j; simp [and_comm]
    · ext j; simp [and_comm]
  have hSbal : (S.filter col).card = (S.filter fun j => ¬ col j).card := by
    have h1 := hsplit col
    have h2 := hsplit (fun j => ¬ col j)
    have hc := hs.1
    rw [hB, hW] at hc
    omega
  -- the retained enumeration is a bijection onto the selection
  let ρ : Fin f → ReferenceUVBareSlot r q := fun i =>
    firstTreeBalancedRoleEnum role hs.1
      (Fin.natAdd (firstTreeRoleCount role .fastBlack + firstTreeRoleCount role .fastBlack)
        (Fin.cast hs.2.symm i))
  have hρinj : Function.Injective ρ := by
    intro i j h
    have := (firstTreeBalancedRoleEnum role hs.1).injective h
    exact Fin.cast_injective _ (Fin.natAdd_injective _ _ this)
  have hρS (i : Fin f) : ρ i ∈ S := by
    have h := firstTreeBalancedRoleEnum_external role hs.1 (Fin.cast hs.2.symm i)
    rw [hrole] at h
    split_ifs at h with h1
    exact h1
  have hρimg : Finset.univ.image ρ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
      exact hρS i
    · rw [Finset.card_image_of_injective _ hρinj, Finset.card_univ, Fintype.card_fin,
        ← hE, hs.2]
  have hword (i : Fin f) :
      (referenceUV_bareRetainedWord χ s i).2 = decide (col (ρ i)) := rfl
  have hcount (P : ReferenceUVBareSlot r q → Prop) [DecidablePred P] :
      (Finset.univ.filter fun i : Fin f => P (ρ i)).card = (S.filter P).card := by
    rw [← hρimg, Finset.filter_image, Finset.card_image_of_injective _ hρinj]
  unfold ReferenceUVColourBalanced referenceUV_colourCount
  simp only [hword, decide_eq_true_iff, decide_eq_false_iff_not]
  rw [hcount col, hcount (fun j => ¬ col j)]
  exact hSbal

/-- **The alternating reference coefficient vanishes on every colour
unbalanced word**, at every coupling order, cutoff and anchor. -/
theorem referenceUV_torusCoefficient_eq_zero_of_unbalanced {r q f : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (hα : ¬ ReferenceUVColourBalanced α)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j = 0 := by
  classical
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  have hterm (p : Equiv.Perm (Fin f)) (χ' : Fin q → Bool) (j' : Fin f ⊕ Fin q) :
      referenceUV_torusOrderedCoefficient (r := r) L hL v χ' (α ∘ p.symm) M h n j' = 0 := by
    unfold referenceUV_torusOrderedCoefficient
    have hempty : (Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ' s = α ∘ p.symm)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro s _ hs
      apply hα
      have hb := referenceUV_bareRetainedWord_balanced χ' s
      rw [hs, referenceUV_colourBalanced_comp_perm] at hb
      exact hb
    rw [hempty]
    simp [referenceUV_anchoredCoefficient]
  simp [hterm]

/-- A vector measure whose weighted variation (weight at least one) is
bounded by a geometric sequence vanishes. -/
theorem referenceUV_eq_zero_of_geometric_weighted {X : Type*} [MeasurableSpace X]
    (ν : VectorMeasure X ℂ) (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (h : ∀ N : ℕ, (∫⁻ x, w x ∂ν.variation) ≤ C * (3 / 4 : ℝ≥0∞) ^ N) : ν = 0 := by
  have hmass (N : ℕ) : ν.variation Set.univ ≤ C * (3 / 4 : ℝ≥0∞) ^ N := by
    calc ν.variation Set.univ = ∫⁻ _, 1 ∂ν.variation := by simp
      _ ≤ ∫⁻ x, w x ∂ν.variation := lintegral_mono hw
      _ ≤ _ := h N
  have hlim : Filter.Tendsto (fun N : ℕ => C * (3 / 4 : ℝ≥0∞) ^ N) Filter.atTop (nhds 0) := by
    have h34 : (3 / 4 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h34)
      (Or.inr hC)
  have hzero : ν.variation Set.univ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hmass) bot_le
  have hvar : ν.variation = 0 := by
    rw [← Measure.measure_univ_eq_zero]; exact hzero
  exact VectorMeasure.variation_eq_zero.mp hvar

/-- The balance of a jet label word is the colour balance of its
reference labels (odd jet labels have colour bit `true`). -/
theorem referenceTorus_balanced_iff_colourBalanced {m : ℕ} (a : Fin m → Fin 4) :
    InfraredBalancedLabels a ↔ ReferenceUVColourBalanced (referenceTorus_jetToLabel ∘ a) := by
  unfold InfraredBalancedLabels ReferenceUVColourBalanced referenceUV_colourCount
  simp only [Function.comp, referenceTorus_jetToLabel, decide_eq_true_iff,
    decide_eq_false_iff_not]
  constructor
  · intro h
    rw [← h]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro h
    have h1 : (Finset.univ.filter fun i => (a i).val % 2 = 1) =
        Finset.univ.filter fun i => (a i).val % 2 = 1 := rfl
    rw [show (Finset.univ.filter fun i => (a i).val % 2 = 0) =
      Finset.univ.filter fun i => ¬ (a i).val % 2 = 1 by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    exact h.symm

/-- **The mark kernel of a balanced family vanishes on unbalanced jet
words.** If the UV-limit family vanishes on colour-unbalanced words, so
does the twisted mark kernel built from it. -/
theorem referenceTorus_twistedMarkKernel_eq_zero_of_unbalanced
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) (χ : Fin 4 → Γ → ℂ) (k : ℝ × ℝ → ℂ)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hν : ∀ f, 2 ≤ f → Even f → ∀ α, ¬ ReferenceUVColourBalanced α → ν f α = 0)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (ha : ¬ InfraredBalancedLabels (fun i => (a i).1))
    (x : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
    referenceTorus_twistedMarkKernel L Γ χ k (referenceTorus_uvLimitMarkMeasure ν) n a x = 0 := by
  classical
  have hμ : referenceTorus_uvLimitMarkMeasure ν n (fun i => (a i).1) = 0 := by
    unfold referenceTorus_uvLimitMarkMeasure
    split_ifs with he
    · rw [hν _ (by omega) he _
        (fun hb => ha ((referenceTorus_balanced_iff_colourBalanced _).mpr hb))]
      simp
    · rfl
  unfold referenceTorus_twistedMarkKernel
  split_ifs
  · rw [hμ]
    unfold referenceTorus_twistedMarkRow
    have hprod : ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ
        fun _ => (1 : ℂ)).prod (0 : VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ)
          (ContinuousLinearMap.mul ℝ ℂ) = 0 := by
      apply VectorMeasure.prod_eq_of_forall_apply_prod
      intro s t _ _
      simp
    rw [hprod, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
  · rfl

/-- A summed family of zero measures is zero. -/
theorem referenceUV_sumCoefficients_eq_zero {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ) (hμ : (∑' n, (μ n).variation Set.univ) ≠ ⊤)
    (h0 : ∀ n, μ n = 0) : referenceUV_sumCoefficients μ hμ = 0 := by
  ext s _
  simp [referenceUV_sumCoefficients, h0]

variable [JetSamplingKernel]

/-- ** for the Gaussian reference potential, with balance (balance
clause).** As `referenceTorus_initialMarks_irrelevant_gaussian`, and in
addition: every ultraviolet-limit measure of an even degree `f ≥ 2`
vanishes on colour-unbalanced words, and the mark kernel `K` vanishes on
every unbalanced jet word, so the support filter of the bulk lift
(`jetRestoreRelative`) discards no sector of the reference action. -/
theorem referenceTorus_initialMarks_irrelevant_gaussian_balanced :
    ∃ cS cT : ℝ, 1 ≤ cS ∧ 0 < cT ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ κ : ℝ, 0 < κ ∧ ∃ γ₀ > 0, ∃ Bt : ℝ≥0∞, Bt ≠ ⊤ ∧
      ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
      ∀ (t : ℕ) (κ₁ : ℝ), 0 ≤ κ₁ → κ₁ ≤ κ / Real.sqrt ((2 : ℝ) ^ t) →
      κ₁ ≤ c * Real.sqrt (infraredScale D 0) / 4 →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt s / 2) ^ 4) * C)
      let sq := ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ t))
      ∀ κr ρr : ℝ, 0 < κr → κr ≤ cT → 0 ≤ ρr → 4 * κr * Real.sqrt s ≤ 2 * κ₁ →
      4 * ((ENNReal.ofReal (2 * ρr * Real.sqrt s) * B) * sq) * ENNReal.ofReal ε < 1 →
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ [Fact (0 < (2 : ℝ) ^ t * L)]
        (hL' : 0 < (2 : ℝ) ^ t * L),
      ∀ (g : ℂ), ‖g‖ₑ * (ENNReal.ofReal γ₀)⁻¹ < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
            (referenceUV_latticePotential L hL t (referenceUV_gaussianTorusPotential L))
            (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j
          (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t)) x
              ∂(μ f α r-W).variation) ≤
            sq^f*((2*Bt*((ENNReal.ofReal ε)^f*((ENNReal.ofReal γ₀)⁻¹)^(r+1)))*
              (3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹)) ∧
        (∀ (f : ℕ), 2 ≤ f → Even f → ∀ (α : Fin f → Bool × Bool) (r : ℕ),
          ¬ ReferenceUVColourBalanced α → μ f α r = 0) ∧
        ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
            (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
          (∀ b : Γ, referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) (rgIntegerDisplacement b.val) = 0) →
          (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus ((2 : ℝ) ^ t * L) δ = 0 →
            ∃ γ' : Γ, δ = rgIntegerDisplacement γ'.val) →
          (volume : Measure (ReferenceUVSquareTorus ((2 : ℝ) ^ t * L))) Set.univ ≤
            Fintype.card ((ℤ × ℤ) ⧸ Γ) →
          ∀ (χ : Fin 4 → Γ → ℂ), (∀ l b, ‖χ l b‖ = 1) → ∀ (p : Fin 2 → ℝ × ℝ),
          let K := referenceTorus_twistedMarkKernel ((2 : ℝ) ^ t * L) Γ χ
            (shellInverseFourierInterpolation (renormalizedExternalCutoff D 0))
            (referenceTorus_uvLimitMarkMeasure fun f α =>
              referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))
          (∀ (n : ℕ) (a : Fin (n + 2) → JetLeg),
            ¬ InfraredBalancedLabels (fun i => (a i).1) → ∀ x, K n a x = 0) ∧
          (finiteVolumeInitialMark D p Γ K).IsIrrelevant ∧
          (finiteVolumeInitialMark D p Γ K).normAt κr ρr s ≤
            ENNReal.ofReal (3 * cS) * (ENNReal.ofReal (2 + 48 / κr ^ 4) *
              (ENNReal.ofReal (s ^ (-2 : ℝ)) *
                ((Bt+2*Bt*(1-3/4 : ℝ≥0∞)⁻¹) * (‖g‖ₑ*(ENNReal.ofReal γ₀)⁻¹) *
                  (1-‖g‖ₑ*(ENNReal.ofReal γ₀)⁻¹)⁻¹ *
                  (1-4*((ENNReal.ofReal (2 * ρr * Real.sqrt s) * B) * sq)*
                    ENNReal.ofReal ε)⁻¹))) := by
  obtain ⟨cS, cT, hcS, hcT, C, c, hC, hc, H⟩ := referenceTorus_initialMarks_irrelevant_gaussian
  refine ⟨cS, cT, hcS, hcT, C, c, hC, hc, ?_⟩
  intro ε hε hsmall
  obtain ⟨κ, hκ, γ₀, hγ₀, Bt, hBt, HB⟩ := H ε hε hsmall
  refine ⟨κ, hκ, γ₀, hγ₀, Bt, hBt, ?_⟩
  intro D hD hd0 t κ₁ hκ₁ hκ₁κ hκc s B sq κr ρr hκr hκrc hρr hκs ha L _ hL hL₁ _ hL' g hg
  obtain ⟨μ, hlim, hs, HK⟩ :=
    HB D hD hd0 t κ₁ hκ₁ hκ₁κ hκc κr ρr hκr hκrc hρr hκs ha L hL hL₁ hL' g hg
  have hbal : ∀ (f : ℕ), 2 ≤ f → Even f → ∀ (α : Fin f → Bool × Bool) (r : ℕ),
      ¬ ReferenceUVColourBalanced α → μ f α r = 0 := by
    intro f hf2 hfe α r hα
    have : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, by omega⟩⟩
    have hκ' : 0 ≤ κ / Real.sqrt ((2 : ℝ) ^ t) := div_nonneg hκ.le (Real.sqrt_nonneg _)
    refine referenceUV_eq_zero_of_geometric_weighted (μ f α r)
      (referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) (κ / Real.sqrt ((2 : ℝ) ^ t)))
      (referenceUV_torusSteinerWeight_one_le _ _ hκ')
      (sq^f*((2*Bt*((ENNReal.ofReal ε)^f*((ENNReal.ofReal γ₀)⁻¹)^(r+1)))*
        (1-3/4 : ℝ≥0∞)⁻¹)) ?_ ?_
    · have h34 : (1 - 3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by
        rw [ENNReal.inv_ne_top]
        exact (tsub_pos_of_lt (by
          rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num)).ne'
      have hγ : (ENNReal.ofReal γ₀)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hγ₀).ne'
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hBt)
          (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            (ENNReal.pow_ne_top hγ))) h34)
    · intro N
      have h := hlim f ⟨hf2, hfe⟩ α r N
      dsimp only at h
      rw [referenceUV_torusCoefficient_eq_zero_of_unbalanced _ _ _ _ α hα, sub_zero] at h
      refine h.trans_eq ?_
      ring
  refine ⟨μ, hlim, hbal, hs, ?_⟩
  intro Γ _ hΓ hΓ' hvol χ hχ p K
  refine ⟨?_, HK Γ hΓ hΓ' hvol χ hχ p⟩
  intro n a ha x
  apply referenceTorus_twistedMarkKernel_eq_zero_of_unbalanced
  · intro f hf2 hfe α hα
    exact referenceUV_sumCoefficients_eq_zero _ _
      (fun r => by rw [hbal f hf2 hfe α r hα, smul_zero])
  · exact ha

/-! ## Statement

* Source: §5.7.3 [`sec:height-gaussianity`] with (balance) (balance part).
* Lean: `referenceTorus_initialMarks_irrelevant_gaussian_balanced`.
* Quantifier order: as `referenceTorus_initialMarks_irrelevant_gaussian`
 (`∃ cS cT C c ∀ ε ∃ κ ∃ γ₀ Bt ∀ D t κ₁ κr ρr L g ∃ μ ∀ Γ χ p`).
* Added conclusions: (i) `μ f α r = 0` for even `f ≥ 2` and colour-unbalanced
 `α`; (ii) `K n a x = 0` for unbalanced jet words. Both are consequences
 of the selection filter (equal fast black and white counts) and the even
 insertion degrees; no premise is added.
-/

end TiltedIsing.Impl.RG
