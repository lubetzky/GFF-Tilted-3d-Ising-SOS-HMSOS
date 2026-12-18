-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumColourMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumFlatMass
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Actual sampled scalar summands in complete-word coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Coefficients of the signed full-fast selection of a tuple of
sampled quotient words, including unbalanced tuples, whose scalar
contribution vanishes. -/
@[expose] noncomputable def witnessEndpointSampledVacuumCumulant
    {L : Type*} {m r : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (black : L → Bool) (index : L → Fin m) (word : Fin (r + 1) → List L) : ℂ :=
  let label := firstTreeInputSlotLabel word
  let a := firstTreeInputWordFamily word
  let role := firstTreeChoiceRole (black ∘ label) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  if hb : firstTreeRoleCount role .fastWhite = q then
    let σ := firstTreeBalancedRoleEnum role hb
    renormalizedVertexCumulant (firstTreeOccurrenceRelabel a σ)
      (C.submatrix (fun i => index (label (σ (Fin.castAdd n (Fin.castAdd q i)))))
        (fun i => index (label (σ (Fin.castAdd n (Fin.natAdd q i))))))
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- In a fixed even sector of the sampled marked scalar, the original
relative site-word indices and the compatible absolute assignments
give the same sum of norms. The ordered vertex weights still contain
the distinguished coefficient at precisely the marked slot
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledVacuumColour_eq_siteMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d m : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (f : Fin (r + 1) → Fin (2 * d))
    (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (he : ∀ i, Even ((f i).val + 2))
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1)) :
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let read (u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) i :=
      black ∘ finiteVolumeBBFSiteWordCoordinates Γ _ (u i).2
    let weight (i : Fin (r + 1)) (u : FiniteVolumeBBFSiteWordIndex Γ d) :=
      if i = root then mark u else c u
    let U (i : Fin (r + 1)) (y : Fin ((f i).val + 2) → JetLeg × Q[Γ]) :=
      weight i ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
    let degree (i : Fin (r + 1)) := (f i).val + 2
    let slot := (jetKernelOneStepInputEnum degree).symm
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
    let n := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    let coeff (y : (i : Fin (r + 1)) → Fin (degree i) → JetLeg × Q[Γ]) :=
      if hb : firstTreeRoleCount role .fastWhite = q then
        let σ := firstTreeBalancedRoleEnum role hb
        let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
        let word j := y (slot (σ j)).1 (slot (σ j)).2
        let cov := jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
          (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) (fun i => word (Fin.castAdd n i))
        renormalizedVertexCumulant a cov
      else 0
    (∑ u ∈ Finset.univ.filter (fun u => ∀ i, ∃ h : (u i).1 = f i,
      ∀ j, read u i (Fin.cast (congrArg (fun k : Fin (2 * d) => k.val + 2) h.symm) j) = b i j),
      ‖((r + 1).factorial : ℂ)⁻¹ * ((∏ i, weight i (u i)) *
        witnessEndpointSampledVacuumCumulant C black idx (finiteVolumeBBFSiteWord ∘ u))‖) =
    ∑ y ∈ Finset.univ.filter
      (fun y : (i : Fin (r + 1)) → Fin (degree i) → JetLeg × Q[Γ] => ∀ i j, black (y i j) = b i j),
      ‖((r + 1).factorial : ℂ)⁻¹ * ((∏ i, U i (y i)) * coeff y)‖ := by
  intro black idx C read weight U degree slot role n q coeff
  refine (witnessEndpoint_sampledSiteWordColour_sum Γ f b (fun u =>
    ‖((r + 1).factorial : ℂ)⁻¹ * ((∏ i, weight i (u i)) *
      witnessEndpointSampledVacuumCumulant C black idx (finiteVolumeBBFSiteWord ∘ u))‖)).trans ?_
  apply Finset.sum_congr rfl
  intro y hy
  have hmask (i : Fin (r + 1)) (j : Fin (degree i)) : black (y i j) = b i j :=
    (Finset.mem_filter.mp hy).2 i j
  let u (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
  have hw : finiteVolumeBBFSiteWord ∘ u = fun i => List.ofFn (y i) := by
    funext i
    change (if Even (degree i) then List.ofFn (finiteVolumeBBFSiteWordCoordinates Γ _ (u i).2)
      else []) = List.ofFn (y i)
    rw [ite_eq_left (he i), Equiv.apply_symm_apply]
  change ‖((r + 1).factorial : ℂ)⁻¹ * ((∏ i, U i (y i)) *
    witnessEndpointSampledVacuumCumulant C black idx (finiteVolumeBBFSiteWord ∘ u))‖ = _
  rw [hw]
  suffices hh : witnessEndpointSampledVacuumCumulant C black idx (fun i => List.ofFn (y i)) =
      coeff y by rw [hh]
  let coord j := y (slot j).1 (slot j).2
  let v : JetLeg × Q[Γ] → GeneratorSpace 0 := fun _ => 0
  have hword := finiteVolumeBBFWordPolynomial_ofFn C degree he y black idx idx v
  have hh := congrArg (grassmannScalarPart 0) hword
  rw [witnessLastMode_wordVacuum_eq_fullSelection C _ (firstTreeInputWordFamily_even _
    (fun i => by simpa using he i)), witnessLastMode_wordVacuum_eq_fullSelection C _
      (fun i => by simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using he i)] at hh
  change witnessEndpointSampledVacuumCumulant C black idx (fun i => List.ofFn (y i)) =
    (if hb : firstTreeRoleCount (firstTreeChoiceRole (black ∘ coord) Finset.univ) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole (black ∘ coord) Finset.univ) .fastBlack then
      let σ := firstTreeBalancedRoleEnum (firstTreeChoiceRole (black ∘ coord) Finset.univ) hb
      renormalizedVertexCumulant (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ)
        (C.submatrix (fun i => idx (coord (σ (Fin.castAdd _ (Fin.castAdd _ i)))))
          (fun i => idx (coord (σ (Fin.castAdd _ (Fin.natAdd _ i))))))
    else 0) at hh
  have hrole : firstTreeChoiceRole (black ∘ coord) Finset.univ = role := by
    funext j
    simp only [role, firstTreeChoiceRole, Function.comp_apply, coord, hmask]
  rw [hrole] at hh
  rw [hh]
  unfold coeff
  by_cases hb : firstTreeRoleCount role .fastWhite = q
  · rw [dite_eq_left hb, dite_eq_left hb]
    let σ := firstTreeBalancedRoleEnum role hb
    let x := coord ∘ σ
    have hC : C.submatrix (fun i => idx (x (Fin.castAdd n (Fin.castAdd q i))))
        (fun i => idx (x (Fin.castAdd n (Fin.natAdd q i)))) =
        jetKernelOneStepCovariance (fun l m => finiteVolumeBBFGridPairing Γ τ g
          (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m))
          (fun i => x (Fin.castAdd n i)) := by
      apply Matrix.ext
      intro i j
      simp only [jetKernelOneStepCovariance, C, Matrix.submatrix_apply, Matrix.of_apply,
        idx, site.apply_symm_apply, q]
    exact congrArg (renormalizedVertexCumulant
      (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ)) hC
  · rw [dite_eq_right hb, dite_eq_right hb]

/-- At a single sampled marked vacuum fibre, the relative ordinary
mass and the absolute marked mass are measured with the engineering
and jet rescaling used by the same shell's physical Gram estimate. -/
@[expose] def WitnessEndpointSampledAnchoredRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d : ℕ}
    (f : Fin (r + 1) → Fin (2 * d))
    (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1))
    (κ ρ s : ℝ) (anchor : Q[Γ]) (N : Fin (r + 1) → ℝ) : Prop :=
    let U (i : Fin (r + 1)) (y : Fin ((f i).val + 2) → JetLeg × Q[Γ]) :=
      if ∀ j, decide ((y j).1.1.val % 2 = 0) = b i j then
        if i = root then mark ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
        else c ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
      else 0
    let degree (i : Fin (r + 1)) := (f i).val + 2
    let slot := (jetKernelOneStepInputEnum degree).symm
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    ∀ hb : firstTreeRoleCount role .fastWhite = q,
      let σ := firstTreeBalancedRoleEnum role hb
      let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
      let hlen (i : Fin (r + 1)) : (a.words i).length = degree i := by
        simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
          jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
      let pivot (i : Fin (r + 1)) := Fin.cast (hlen i).symm 0
      let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
          (x : Fin (a.words i).length → Q[Γ]) :=
        U i (fun j => (α (Fin.cast (hlen i).symm j), x (Fin.cast (hlen i).symm j)))
      let Ku := fun i => witnessEndpointRescaledVacuumRow s ρ (K i)
      let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
        (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
      (∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖) ∧
      (∀ i, i ≠ root →
        (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
          W i y.val * ‖Ku i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) ∧
      ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
          ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (fun j => (y j).2))) *
            ‖Ku root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root)

set_option backward.isDefEq.respectTransparency false in
/-- Apply the anchored physical Gram estimate to the actual sampled
site coefficients in a fixed degree and colour fibre. The one marked
slot uses the absolute anchored row norm and the other slots use the
translation-relative row norms (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledVacuumSiteMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d m : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (f : Fin (r + 1) → Fin (2 * d))
    (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1))
    (hodd : ∀ i : FiniteVolumeBBFSiteWordIndex Γ d, ¬ Even (i.1.val + 2) →
      c i = 0 ∧ mark i = 0)
    (κ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : 0 < cGram) (hΛ : 0 ≤ Λ) (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (anchor : Q[Γ]) (N : Fin (r + 1) → ℝ) (hN : ∀ i, 0 ≤ N i)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) :
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let read (u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) i :=
      black ∘ finiteVolumeBBFSiteWordCoordinates Γ _ (u i).2
    let weight (i : Fin (r + 1)) (u : FiniteVolumeBBFSiteWordIndex Γ d) :=
      if i = root then mark u else c u
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    ((∀ i, Even ((f i).val + 2)) →
      WitnessEndpointSampledAnchoredRows Γ f b c mark root κ ρ s anchor N) →
    (∑ u ∈ Finset.univ.filter (fun u => ∀ i, ∃ h : (u i).1 = f i,
      ∀ j, read u i (Fin.cast (congrArg (fun k : Fin (2 * d) => k.val + 2) h.symm) j) = b i j),
      ‖((r + 1).factorial : ℂ)⁻¹ * ((∏ i, weight i (u i)) *
        witnessEndpointSampledVacuumCumulant C black idx (finiteVolumeBBFSiteWord ∘ u))‖) ≤
      (s ^ 2 * (Λ / 2) ^ r / (r + 1)) * ∏ i, N i := by
  intro black idx C read weight J hline hJ hA hB hrows
  let U (i : Fin (r + 1)) (y : Fin ((f i).val + 2) → JetLeg × Q[Γ]) :=
    if ∀ j, black (y j) = b i j then
      weight i ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
    else 0
  let degree (i : Fin (r + 1)) := (f i).val + 2
  let slot := (jetKernelOneStepInputEnum degree).symm
  let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  have hright : 0 ≤ (s ^ 2 * (Λ / 2) ^ r / (r + 1)) * ∏ i, N i :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hN i)
  by_cases he : ∀ i, Even (degree i)
  · rw [witnessEndpoint_sampledVacuumColour_eq_siteMass Γ τ g site f b he c mark root]
    by_cases hb : firstTreeRoleCount role .fastWhite = q
    · simp only [role, q] at hb
      let σ := firstTreeBalancedRoleEnum role hb
      let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
      have hlen (i : Fin (r + 1)) : (a.words i).length = degree i := by
        simp only [a, σ, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
          jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
      let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
          (x : Fin (a.words i).length → Q[Γ]) :=
        U i (fun j => (α (Fin.cast (hlen i).symm j), x (Fin.cast (hlen i).symm j)))
      let pivot (i : Fin (r + 1)) := Fin.cast (hlen i).symm 0
      have he' (i : Fin (r + 1)) : Even (a.words i).length := (hlen i).symm ▸ he i
      have hn : n = 0 := witnessLastMode_vacuumRole_external_eq_zero _
      have hflat := witnessEndpoint_sampledVacuumColour_flat_le Γ τ g (fun i => (f i).val) b U hb
      have hrowsEven := hrows he
      unfold WitnessEndpointSampledAnchoredRows at hrowsEven
      obtain ⟨hrel, hordinary, hmarked⟩ := hrowsEven hb
      have hmass := witnessEndpoint_sampledVacuumColourWordMass_le_of_noExternal Γ τ g
        κ ρ s cGram Λ hκ hρ hs hc hΛ hreserve hn a he' root pivot anchor K hrel N A B
        hline hJ hA hB hordinary hmarked
      refine le_trans (le_of_eq ?_) (hflat.trans hmass)
      apply Finset.sum_congr rfl
      intro y hy
      have hmask (i : Fin (r + 1)) : ∀ j, black (y i j) = b i j :=
        (Finset.mem_filter.mp hy).2 i
      dsimp only
      simp only [U, ite_eq_left (hmask _)]
      rw [dite_eq_left hb]
    · refine le_trans (le_of_eq ?_) hright
      apply Finset.sum_eq_zero
      intro y _
      simp [degree, slot, role, q, hb]
  · push Not at he
    obtain ⟨i, hi⟩ := he
    refine le_trans (le_of_eq ?_) hright
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨h, _⟩ := (Finset.mem_filter.mp hu).2 i
    have hz := hodd (u i) (by rw [h]; exact hi)
    have hw : weight i (u i) = 0 := by simp [weight, hz.1, hz.2]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hw, zero_mul, mul_zero, norm_zero]

end TiltedIsing.Impl.Transfer
