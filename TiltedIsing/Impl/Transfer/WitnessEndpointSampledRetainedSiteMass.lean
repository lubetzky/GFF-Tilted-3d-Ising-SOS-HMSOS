-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectors
public import TiltedIsing.Impl.Transfer.WitnessEndpointRetainedBranchCounting
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Retained roles of the sampled marked shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The role function from the sampled selections agrees with the role
function in the canonical occurrence count. Both use the original slots
of the complete input before reordering the fast legs. -/
theorem witnessEndpoint_sampledRetainedRole_eq_canonical
    {r : ℕ} {f e : Fin r → ℕ}
    (S : JetKernelOneStepSelections f e) (b : (i : Fin r) → Fin (f i) → Bool) :
    let slot := jetKernelOneStepInputEnum f
    firstTreeChoiceRole (fun j => b (slot.symm j).1 (slot.symm j).2)
      ((Finset.univ.sigma (fun i => (S i).val)).map slot.toEmbedding)ᶜ =
      jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (b i j)) := by
  intro slot
  have hblack (x : Bool) :
      decide ((jetKernelOneStepColorRepresentative x).1.val % 2 = 0) = x := by
    cases x <;> rfl
  simpa only [hblack] using
    (finiteVolumeBBF_choiceRole_eq_inputRole S
      (fun i j => jetKernelOneStepColorRepresentative (b i j)))

set_option backward.isDefEq.respectTransparency false in
/-- An actual sampled row with a nonzero output must come from a valid
canonical colour sector, using its own complete input words and retained
slots (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedRow_eq_none_of_not_canonical
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1)) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d)) (e : Fin (r + 1) → ℕ)
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :
    let b (i : Fin (r + 1)) (j : Fin ((f i).val + 2)) := decide ((y i j).1.1.val % 2 = 0)
    let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (b i j))
    ¬ (firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack ∧
       2 ≤ firstTreeRoleCount role .external ∧ ∀ i, Even ((f i).val + 2)) →
    witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark root t
      ⟨fun i => ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩,
        fun i => (S i).val⟩ = none := by
  intro b role h
  let slot := jetKernelOneStepInputEnum (fun i => (f i).val + 2)
  let color (u : JetLeg × Q[Γ]) := decide (u.1.1.val % 2 = 0)
  let coord j := y (slot.symm j).1 (slot.symm j).2
  let R := firstTreeChoiceRole (color ∘ coord)
    ((Finset.univ.sigma (fun i => (S i).val)).map slot.toEmbedding)ᶜ
  have hrole : R = role :=
    (finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (y i j).1)).trans
      (finiteVolumeBBF_inputRole_eq_of_color S (fun i j => (y i j).1) b (fun _ _ => rfl))
  have hR : ¬ (firstTreeRoleCount R .fastWhite = firstTreeRoleCount R .fastBlack ∧
      2 ≤ firstTreeRoleCount R .external ∧ ∀ i, Even ((f i).val + 2)) := by simpa only [hrole] using h
  unfold witnessEndpointSampledRetainedRow
  simp only [Equiv.apply_symm_apply]
  by_cases he : ∀ i, Even ((f i).val + 2)
  · rw [dite_eq_left he]
    by_cases hb : firstTreeRoleCount R .fastWhite = firstTreeRoleCount R .fastBlack
    · have hev := sampledRetainedExternal_even (fun i => (f i).val + 2) R hb he
      have hlt : ¬ 2 ≤ firstTreeRoleCount R .external := fun h₂ => hR ⟨hb, h₂, he⟩
      obtain ⟨k, hk⟩ := hev
      have hz : firstTreeRoleCount R .external = 0 := by omega
      have hz' : firstTreeRoleCount R .external = 0 ∨ 2 * n < firstTreeRoleCount R .external :=
        Or.inl hz
      rw [dite_eq_left hz']
    · by_cases hk : firstTreeRoleCount R .external = 0 ∨
          2 * n < firstTreeRoleCount R .external
      · rw [dite_eq_left hk]
      · rw [dite_eq_right hk, dite_eq_right hb]
  · rw [dite_eq_right he]

/-- The full bound before collecting outgoing coefficients can be summed only
over the canonical retained colour fibres. Vacuum, odd inputs and unbalanced
fast selections make no contribution (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedMass_eq_canonical
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1)) (t : ℂ)
    (W : FiniteVolumeBBFSiteWordIndex Γ n → ℝ) :
    let term (a : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
        (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) :=
      (witnessEndpointSampledRetainedRow Γ C idx idx c mark root t a).elim 0
        (fun (j, z) => W j * ‖z‖)
    (∑ a, term a) =
      ∑ f : Fin (r + 1) → Fin (2 * d),
        ∑ e : {e // e ∈ jetKernelOneStepRetainedBox (fun i => (f i).val)},
          ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
            ∑ b : JetKernelOneStepColorFiber (fun i => (f i).val) e.val S,
              ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
                  (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b.val},
                term ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
                  ⟨f, ⟨e, S⟩, y.val⟩) := by
  intro term
  rw [finiteVolumeBBF_sum_siteWordSelections Γ d (r + 1) term]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro S _
  let mask (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :=
    fun i j => decide ((y i j).1.1.val % 2 = 0)
  let good (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool) :=
    let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (b i j))
    firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack ∧
      2 ≤ firstTreeRoleCount role .external ∧ ∀ i, Even ((f i).val + 2)
  let F (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool) :=
    ∑ y : {y // mask y = b}, term
      ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y.val⟩)
  change (∑ b, F b) = ∑ b : {b // good b}, F b.val
  rw [← Finset.sum_subtype (Finset.univ.filter good) (fun b => by simp)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro b _ hb
  have hbad : ¬ good b := by simpa using hb
  apply Finset.sum_eq_zero
  intro y _
  have hy : ¬ good (mask y.val) := y.property.symm ▸ hbad
  unfold term
  rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply,
    witnessEndpoint_sampledRetainedRow_eq_none_of_not_canonical Γ C idx c mark root t f e.val S
      y.val hy]
  rfl

/-- The canonical count absorbs the selection and tree multiplicities of
the sampled marked coefficient. The row budgets may depend on the marked
slot, the input degree and the original colour word (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedCoefficients_weightedMass_le_of_sectorBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d n : ℕ} (hr : 0 < r)
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (W : FiniteVolumeBBFSiteWordIndex Γ n → ℝ) (hW : ∀ i, 0 ≤ W i)
    (a τ Λ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hreserve : a + 4 * τ ≤ 1)
    (B : (root i : Fin (r + 1)) → (k : Fin (2 * d)) → (Fin (k.val + 2) → Bool) → ℝ≥0∞) :
    let term (root : Fin (r + 1)) (z : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
        (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) :=
      (witnessEndpointSampledRetainedRow Γ C idx idx c mark root t z).elim 0
        (fun (j, u) => W j * ‖u‖)
    let fac := ‖((r + 1).factorial : ℂ)⁻¹‖
    (∀ (root : Fin (r + 1)) (f : Fin (r + 1) → Fin (2 * d))
        (e : {e // e ∈ jetKernelOneStepRetainedBox (fun i => (f i).val)})
        (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
        (b : JetKernelOneStepColorFiber (fun i => (f i).val) e.val S),
      ENNReal.ofReal (fac *
        ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
            (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b.val},
          term root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
            ⟨f, ⟨e, S⟩, y.val⟩)) ≤
      ENNReal.ofReal ((4 * Λ ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => (f i).val + 2 - e.val i)) : ℝ) *
        (∏ i, a ^ e.val i * τ ^ ((f i).val + 2 - e.val i))) *
        ∏ i, B root i (f i) (b.val i)) →
    ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖) ≤
      ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r : ℝ)) * Λ ^ r *
        (1 / 2 : ℝ) ^ (r + 1)) *
      ∑ root, ∏ i, ∑ k, ∑ b, B root i k b := by
  intro term fac hsector
  have hnonneg (root : Fin (r + 1)) (z : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) : 0 ≤ term root z := by
    unfold term
    cases witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark root t z with
    | none => exact le_rfl
    | some j => exact mul_nonneg (hW _) (norm_nonneg _)
  have hroot (root : Fin (r + 1)) :
      ENNReal.ofReal (fac * ∑ z, term root z) ≤
        ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r : ℝ)) * Λ ^ r *
          (1 / 2 : ℝ) ^ (r + 1)) *
        ∏ i, ∑ k, ∑ b, B root i k b := by
    rw [witnessEndpoint_sampledRetainedMass_eq_canonical Γ C idx c mark root t W, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _))]
    rw [Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun i k => ∑ b, B root i k b), Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    have hpartial := witnessEndpoint_retainedCanonicalCount_le (k := r + 1) (by omega)
      (fun i => (f i).val) a τ Λ ha hτ hΛ hreserve (fun i => B root i (f i))
    simp only [Nat.add_sub_cancel] at hpartial
    refine le_trans ?_ hpartial
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _))]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hnonneg _ _))]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => hnonneg _ _))]
    exact Finset.sum_le_sum fun b _ => hsector root f e S b
  apply (ENNReal.ofReal_le_ofReal
    (witnessEndpoint_sampledRetainedCoefficients_weightedMass_le
      Γ C idx idx c mark t W hW)).trans
  change ENNReal.ofReal (fac * ∑ root, ∑ z, term root z) ≤ _
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun root _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun z _ => hnonneg root z)),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun root _ => hroot root

set_option backward.isDefEq.respectTransparency false in
/-- The engineering weight of one actual signed row is read on its
reordered physical occurrences, including the common log factorial. -/
theorem witnessEndpoint_sampledRetainedRow_weight_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1)) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d)) (e : Fin (r + 1) → ℕ)
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
    (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (hy : (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b)
    (W : (l : ℕ) → (Fin l → JetLeg × Q[Γ]) → ℝ) :
    let f' (i : Fin (r + 1)) := (f i).val + 2
    let slot := jetKernelOneStepInputEnum f'
    let role := firstTreeChoiceRole (fun j => b (slot.symm j).1 (slot.symm j).2)
      ((Finset.univ.sigma (fun i => (S i).val)).map slot.toEmbedding)ᶜ
    let k := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (he : ∀ i, Even (f' i)) (hb : firstTreeRoleCount role .fastWhite = q)
      (htwo : 2 ≤ k) (hcap : k ≤ 2 * n),
    let σ := firstTreeBalancedRoleEnum role hb
    let coord j := y (slot.symm (σ j)).1 (slot.symm (σ j)).2
    let b' (i : Fin q) := idx (coord (Fin.castAdd k (Fin.castAdd q i)))
    let w' (i : Fin q) := idx (coord (Fin.castAdd k (Fin.natAdd q i)))
    let out (i : Fin k) := coord (Fin.natAdd (q + q) i)
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let u (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
    (witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark root t
      ⟨u, fun i => (S i).val⟩).elim 0
        (fun (j, z) => W (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2) * ‖z‖) =
      W k out * ‖(∏ i, if i = root then mark (u i) else c (u i)) *
        renormalizedVertexCumulant a (C.submatrix b' w') * t ^ k‖ := by
  subst b
  intro f' slot role k q he hb htwo hcap σ coord b' w' out a u
  have h := witnessEndpoint_sampledRetainedRow_eq_cumulant_of_balanced_fast
    Γ C idx idx (n := n) c mark root t ⟨u, fun i => (S i).val⟩
  dsimp only [Function.comp_def] at h
  -- The occurrence family is rebuilt from the same raw ordered sites.
  simp only [Equiv.apply_symm_apply, u] at h
  have hk : ¬ (k = 0 ∨ 2 * n < k) := by omega
  have hpoint := h he hk hb htwo hcap
  rw [hpoint]
  simp only [Option.elim_some, witnessEndpoint_sampledRetainedSiteWordIndex_weight]
  rfl

/-- Actual rows above the outgoing exterior dimension contribute zero,
even when the complete input and fast balance are canonical. -/
theorem witnessEndpoint_sampledRetainedRow_eq_none_of_degree_gt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1)) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d)) (e : Fin (r + 1) → ℕ)
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (hcap : 2 * n < ∑ i, e i) :
    witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark root t
      ⟨fun i => ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩,
        fun i => (S i).val⟩ = none := by
  let slot := jetKernelOneStepInputEnum (fun i => (f i).val + 2)
  let color (u : JetLeg × Q[Γ]) := decide (u.1.1.val % 2 = 0)
  let coord j := y (slot.symm j).1 (slot.symm j).2
  let R := firstTreeChoiceRole (color ∘ coord)
    ((Finset.univ.sigma (fun i => (S i).val)).map slot.toEmbedding)ᶜ
  have hcount : firstTreeRoleCount R .external = ∑ i, e i := by
    have hrole : R = jetKernelOneStepInputRole S (fun i j => (y i j).1) :=
      finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (y i j).1)
    rw [hrole, jetKernelOneStepInputRole_external_count]
  have hlarge : firstTreeRoleCount R .external = 0 ∨ 2 * n < firstTreeRoleCount R .external :=
    Or.inr (hcount.symm ▸ hcap)
  unfold witnessEndpointSampledRetainedRow
  simp only [Equiv.apply_symm_apply]
  by_cases he : ∀ i, Even ((f i).val + 2)
  · rw [dite_eq_left he, dite_eq_left hlarge]
  · rw [dite_eq_right he]

end TiltedIsing.Impl.Transfer
