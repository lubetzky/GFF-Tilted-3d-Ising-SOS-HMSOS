-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSingletonSplit
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSpatialReserve
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSpatialReserve
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedWeights
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumOrdinaryRows
import TiltedIsing.Impl.RG.JetKernelOneStepCombinatorics
import Mathlib.Tactic

/-! # Gram reserve for same-vertex contractions of the sampled insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem singleton_contracted_choice_le (f : ℕ) (a τ : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hreserve : a + τ ≤ 4 / 5) :
    (∑ e ∈ Finset.range (f + 1), ((f + 2).choose e : ℝ) * a ^ e * τ ^ (f + 2 - e)) ≤
      jetKernelOneStepSelfConstant * τ ^ 2 := by
  refine le_trans (le_of_eq ?_) (jetKernelOneStep_self_contraction_constant_bound f a τ ha hτ hreserve)
  refine Finset.sum_bij (fun e _ => f - e) (fun _ _ => Finset.mem_range.mpr (by omega))
    (fun i hi j hj h => by simp only [Finset.mem_range] at hi hj; omega)
    (fun j hj => ⟨f - j, Finset.mem_range.mpr (by omega), by simp only [Finset.mem_range] at hj; omega⟩)
    ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h₁ : f - (f - i) = i := by omega
  have h₂ : f + 2 - i = f - i + 2 := by omega
  rw [h₁, ← h₂, Nat.choose_symm (by omega : i ≤ f + 2)]

set_option backward.isDefEq.respectTransparency false in
private theorem singleton_contractionSector_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ) (anchor : Q[Γ])
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    ∀ (f : Fin 1 → Fin (2 * d))
      (e : {e // e ∈ jetKernelOneStepRetainedBox (fun i => (f i).val)})
      (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
      (b : JetKernelOneStepColorFiber (fun i => (f i).val) e.val S),
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (j : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor
        (j.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ j.1 j.2)
    (∑ y : {y : (i : Fin 1) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b.val},
      (witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark 0 t
        ((finiteVolumeBBFSiteWordSelectionEquiv Γ d 1).symm ⟨f, ⟨e, S⟩, y.val⟩)).elim 0
        (fun (j, z) => W j * ‖z‖)) ≤
      (4 * ‖t / (Real.sqrt 2 : ℝ)‖ ^ e.val 0 *
        (Real.sqrt cGram / ρ) ^ ((f 0).val + 2 - e.val 0)) *
        witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor ⟨f 0, b.val 0⟩ := by
  intro J hline hJ hA hB f e S b idx C W
  let f' (i : Fin 1) := (f i).val + 2
  let slot := jetKernelOneStepInputEnum f'
  let R := firstTreeChoiceRole (fun j => b.val (slot.symm j).1 (slot.symm j).2)
    ((Finset.univ.sigma (fun i => (S i).val)).map slot.toEmbedding)ᶜ
  let k := firstTreeRoleCount R .external
  let q := firstTreeRoleCount R .fastBlack
  let N (i : Fin 1) := witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor ⟨f i, b.val i⟩
  have hN (i : Fin 1) : 0 ≤ N i := by
    unfold N witnessEndpointSampledRootClusterColourMass
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  have hR : R = jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (b.val i j)) :=
    witnessEndpoint_sampledRetainedRole_eq_canonical S b.val
  have hb : firstTreeRoleCount R .fastWhite = q := by simpa only [q, hR] using b.property.1
  have htwo : 2 ≤ k := by simpa only [k, hR] using b.property.2.1
  have hk : k = e.val 0 := by
    unfold k
    rw [hR, jetKernelOneStepInputRole_external_count, Fin.sum_univ_one]
  by_cases hcap : k ≤ 2 * n
  · have hphysical := witnessEndpoint_sampledRootClusterSectorMass_preSpatial_le Γ τ g site
      f e S b.val c mark 0 κ ρ s cGram Λ hκ hρ hs hc hΛ t anchor N A B b.property.2.2 hb
      (by
        refine ⟨hline, hJ, hA, hB, ?_, ?_, ?_⟩
        · intro i hi
          exact (hi (Fin.fin_one_eq_zero i)).elim
        · intro i hi
          exact (hi (Fin.fin_one_eq_zero i)).elim
        · exact (sampledRootClusterColourMass_transport Γ mark κ ρ s anchor ⟨f 0, b.val 0⟩ (by
            simp only [firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
              jetKernelOneStepInputWords, List.length_map, List.length_ofFn])).le)
      htwo hcap
    have hdegree : (f 0).val + 2 = q + q + k := by
      have hh := Fintype.card_congr (firstTreeBalancedRoleEnum R hb)
      simpa only [Fintype.card_fin, JetKernelOneStepInputSlots,
        Fintype.card_sigma, f', Fin.sum_univ_one] using hh.symm
    have hfast : (f 0).val + 2 - e.val 0 = 2 * q := by omega
    have hf : ‖((cGram : ℂ) / (ρ : ℂ)^2)^q‖ = (Real.sqrt cGram / ρ) ^ (2 * q) := by
      simp only [norm_pow, norm_div, Complex.norm_of_nonneg hc.le,
        Complex.norm_of_nonneg hρ.le, pow_mul, div_pow, Real.sq_sqrt hc.le]
    let fam := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum R hb)
    let cnt : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
      Nat.card {j : Fin q ⊕ Fin q // Sum.elim fam.blackVertex fam.whiteVertex j = i}))
    have hcount : cnt ≤ 1 := by
      dsimp only [cnt]
      exact_mod_cast jetKernelOneStep_single_assignment_count _
    have hfactor := hphysical
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, norm_one, one_mul,
      pow_zero, mul_one, norm_mul] at hfactor
    change _ ≤ (4 * (‖((cGram : ℂ) / (ρ : ℂ)^2)^q‖ * ‖(t / (Real.sqrt 2 : ℝ)) ^ k‖)) *
      (cnt * ∏ i : Fin 1, N i) at hfactor
    refine hfactor.trans ?_
    rw [Fin.prod_univ_one, hf, norm_pow, ← hfast, hk]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount (hN 0))
      (by positivity)).trans_eq (by dsimp only [N]; ring)

  · have hz : (∑ y : {y : (i : Fin 1) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b.val},
        (witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark 0 t
          ((finiteVolumeBBFSiteWordSelectionEquiv Γ d 1).symm ⟨f, ⟨e, S⟩, y.val⟩)).elim 0
          (fun (j, z) => W j * ‖z‖)) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply,
        witnessEndpoint_sampledRetainedRow_eq_none_of_degree_gt Γ C idx c mark 0 t f e.val S
          y.val (by simpa [hk, Fin.sum_univ_one] using Nat.lt_of_not_ge hcap)]
      rfl
    rw [hz]
    exact mul_nonneg (by positivity) (hN 0)

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The nonempty one-vertex contractions of a
balanced marked endpoint use at least two fast legs. In the signed
sampled chart their retained coefficients cost one Gram pair times
the incoming anchored mass. The output keeps the incoming spatial
exponent at the incoming scale. The factor is independent of the
input degree, support, anchor, quotient and twist. -/
theorem witnessEndpoint_sampledSingletonContraction_mass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d m n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (t : ℂ) (anchor : Q[Γ])
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hreserve : ‖t / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / ρ ≤ 4 / 5)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let W (i : FiniteVolumeBBFSiteWordIndex Γ n) :=
      witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ s anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    (∑ i, W i * ‖witnessEndpointSampledSingletonContraction Γ C idx idx c mark t i‖) ≤
      (4 * jetKernelOneStepSelfConstant * (Real.sqrt cGram / ρ) ^ 2) *
        ∑ z : WitnessEndpointSampledWordColour d,
          witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor z := by
  intro J hline hJ hA hB idx C W
  let Row := Σ p : Fin 1 → FiniteVolumeBBFSiteWordIndex Γ d,
    (i : Fin 1) → Finset (Fin ((p i).1.val + 2))
  let row (z : Row) := witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark 0 t z
  let read (z : Row) := (row z).elim 0 (fun (i, u) => W i * ‖u‖)
  let term (z : Row) := if z.2 0 = Finset.univ then 0 else read z
  let a := ‖t / (Real.sqrt 2 : ℝ)‖
  let b := Real.sqrt cGram / ρ
  let M := witnessEndpointSampledRootClusterColourMass Γ mark κ ρ s anchor
  have hW (i : FiniteVolumeBBFSiteWordIndex Γ n) : 0 ≤ W i := by
    unfold W witnessEndpointSampledRetainedPreSpatialWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hM (z : WitnessEndpointSampledWordColour d) : 0 ≤ M z := by
    unfold M witnessEndpointSampledRootClusterColourMass
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have htriangle :
      (∑ i, W i * ‖witnessEndpointSampledSingletonContraction Γ C idx idx c mark t i‖) ≤
        ∑ z : Row, term z := by
    unfold witnessEndpointSampledSingletonContraction
    refine (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hW i)).trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z.2 0 = Finset.univ
    · simp [hz, term]
    · simp only [hz, ite_false, term, read]
      exact sum_sampledOutput (row z) (fun i u => W i * ‖u‖)
        (fun i => by rw [norm_zero, mul_zero])
  refine htriangle.trans ?_
  rw [finiteVolumeBBF_sum_siteWordSelections Γ d 1 term]
  rw [Fintype.sum_sigma]
  let M₀ (f : Fin 1 → Fin (2 * d)) := ∑ u : Fin ((f 0).val + 2) → Bool, M ⟨f 0, u⟩
  have hsum :
      (∑ f : Fin 1 → Fin (2 * d), M₀ f) = ∑ p : Fin (2 * d), ∑ u, M ⟨p, u⟩ := by
    exact (Equiv.funUnique (Fin 1) (Fin (2 * d))).sum_comp
      (fun p => ∑ u, M ⟨p, u⟩)
  change _ ≤ (4 * jetKernelOneStepSelfConstant * b ^ 2) * (∑ p, ∑ u, M ⟨p, u⟩)
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  let F := (f 0).val
  let E := jetKernelOneStepRetainedBox (fun i => (f i).val)
  let bound (e : ℕ) := 4 * a ^ e * b ^ (F + 2 - e) * M₀ f
  have hmass : 0 ≤ M₀ f := Finset.sum_nonneg fun u _ => hM ⟨f 0, u⟩
  calc
    _ ≤ ∑ e : {e // e ∈ E}, if e.val 0 ≤ F then
        ((F + 2).choose (e.val 0) : ℝ) * bound (e.val 0) else 0 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : e.val 0 ≤ F
      · rw [ite_eq_left he]
        refine (Finset.sum_le_sum fun S _ => ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            jetKernelOneStepSelections_card, Fin.prod_univ_one])
        let mask (y : (i : Fin 1) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :=
          fun i j => decide ((y i j).1.1.val % 2 = 0)
        let good (u : (i : Fin 1) → Fin ((f i).val + 2) → Bool) :=
          let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (u i j))
          firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack ∧
            2 ≤ firstTreeRoleCount role .external ∧ ∀ i, Even ((f i).val + 2)
        let Y (u : (i : Fin 1) → Fin ((f i).val + 2) → Bool) :=
          ∑ y : {y // mask y = u}, term
            ((finiteVolumeBBFSiteWordSelectionEquiv Γ d 1).symm ⟨f, ⟨e, S⟩, y.val⟩)
        have hsumGood : (∑ u, Y u) = ∑ u : {u // good u}, Y u.val := by
          rw [← Finset.sum_subtype (Finset.univ.filter good) (fun u => by simp)]
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro u _ hu
          have hbad : ¬ good u := by simpa using hu
          apply Finset.sum_eq_zero
          intro y _
          have hy : ¬ good (mask y.val) := y.property.symm ▸ hbad
          unfold term read row
          simp only [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply,
            witnessEndpoint_sampledRetainedRow_eq_none_of_not_canonical Γ C idx c mark 0 t
              f e.val S y.val hy, Option.elim_none, ite_self]
        have hterm (y : (i : Fin 1) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :
            term ((finiteVolumeBBFSiteWordSelectionEquiv Γ d 1).symm ⟨f, ⟨e, S⟩, y⟩) =
              read ((finiteVolumeBBFSiteWordSelectionEquiv Γ d 1).symm ⟨f, ⟨e, S⟩, y⟩) := by
          have hne : (S 0).val ≠ Finset.univ := by
            intro hall
            have hc' := (S 0).property
            rw [hall, Finset.card_univ, Fintype.card_fin] at hc'
            change F + 2 = e.val 0 at hc'
            omega
          simp only [term, finiteVolumeBBFSiteWordSelectionEquiv_symm_apply, hne, ite_false]
        change (∑ u, Y u) ≤ bound (e.val 0)
        rw [hsumGood]
        have hs₁ (u : {u // good u}) := singleton_contractionSector_le
          Γ τ g site κ ρ s cGram Λ hκ hρ hs hc hΛ t anchor c mark A B
          (n := n) hline hJ hA hB f e S u
        simp only [Y, hterm]
        refine (Finset.sum_le_sum fun u _ => hs₁ u).trans ?_
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_injOn (g := fun u => M ⟨f 0, u⟩)
          (fun u : {u // good u} => u.val 0)
          (fun u _ v _ h => Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h))
          (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl)
          (fun u _ _ => hM ⟨f 0, u⟩)
      · rw [ite_eq_right he]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro S _
        apply Finset.sum_eq_zero
        intro u _
        apply Finset.sum_eq_zero
        intro y _
        rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply]
        by_cases hall : (S 0).val = Finset.univ
        · exact ite_eq_left hall
        · have hlt : e.val 0 < F + 2 := by
            have hh := Finset.card_lt_card (ssubset_of_subset_of_ne
              (Finset.subset_univ (S 0).val) hall)
            simpa only [(S 0).property, Finset.card_univ, Fintype.card_fin, F] using hh
          have he' : e.val 0 = F + 1 := by omega
          let mask (i : Fin 1) (j : Fin ((f i).val + 2)) :=
            decide ((y.val i j).1.1.val % 2 = 0)
          let R := jetKernelOneStepInputRole S
            (fun i j => jetKernelOneStepColorRepresentative (mask i j))
          have hbad : ¬ (firstTreeRoleCount R .fastWhite = firstTreeRoleCount R .fastBlack ∧
              2 ≤ firstTreeRoleCount R .external ∧ ∀ i, Even ((f i).val + 2)) := by
            rintro ⟨hbal, _, _⟩
            have hcard := (Fintype.card_congr (firstTreeBalancedRoleEnum R hbal)).symm
            simp only [Fintype.card_fin, JetKernelOneStepInputSlots, Fintype.card_sigma,
              Fin.sum_univ_one] at hcard
            have hext : firstTreeRoleCount R .external = F + 1 := by
              rw [jetKernelOneStepInputRole_external_count, Fin.sum_univ_one, he']
            omega
          unfold term read row
          rw [witnessEndpoint_sampledRetainedRow_eq_none_of_not_canonical Γ C idx c mark 0 t
            f e.val S y.val hbad]
          split <;> rfl
    _ = (∑ e ∈ Finset.range (F + 1),
          ((F + 2).choose e : ℝ) * a ^ e * b ^ (F + 2 - e)) * (4 * M₀ f) := by
      rw [Finset.sum_mul]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij
        (fun e he => ⟨fun _ => e, Fintype.mem_piFinset.mpr (fun i =>
          Finset.mem_range.mpr (by
            change e < (f i).val + 2 + 1
            rw [Fin.fin_one_eq_zero i]
            exact (Finset.mem_range.mp he).trans (by dsimp only [F]; omega)))⟩)
        ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp he)⟩
      · intro e _ e' _ h
        exact congrArg (fun z : {z // z ∈ E} => z.val 0) h
      · intro e he
        have hle := (Finset.mem_filter.mp he).2
        exact ⟨e.val 0, Finset.mem_range.mpr (by omega),
          Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])⟩
      · intro e _
        unfold bound
        ring
    _ ≤ (4 * jetKernelOneStepSelfConstant * b ^ 2) * M₀ f := by
      calc
        _ ≤ (jetKernelOneStepSelfConstant * b ^ 2) * (4 * M₀ f) :=
          mul_le_mul_of_nonneg_right (singleton_contracted_choice_le F a b (norm_nonneg _) hb
            hreserve) (mul_nonneg (by norm_num) hmass)
        _ = _ := by ring

end TiltedIsing.Impl.Transfer
