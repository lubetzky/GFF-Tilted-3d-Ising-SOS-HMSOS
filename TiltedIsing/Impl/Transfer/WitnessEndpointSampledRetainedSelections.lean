-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedOrder
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog

/-! # Retained selections on the sampled marked chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A quotient-site selection term with one marked word. The output
keeps its signed BBF coefficient and omits the scalar choice. -/
@[expose] noncomputable def witnessEndpointSampledRetainedTerm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace n)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1))
    (a : Σ u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((u i).1.val + 2))) : Algebra n :=
  let f i := (a.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let y i := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 i).2
  let coord k := y (slot.symm k).1 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma a.2).map slot.toEmbedding)ᶜ
  if firstTreeRoleCount role .external = 0 then 0 else
    (∏ i, if i = root then mark (a.1 i) else c (a.1 i)) •
      if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) role h
          (b ∘ coord) (w ∘ coord) (v ∘ coord)
      else 0

private theorem retainedSelection_sum {r : ℕ} (f : Fin r → ℕ) {E : Type*}
    [AddCommMonoid E] (choice : ((i : Fin r) → Finset (Fin (f i))) → E) :
    (∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))},
      ∑ S : JetKernelOneStepSelections f e.val, choice (fun i => (S i).val)) =
      ∑ e, choice e := by
  let R := finiteVolumeBBFRetainedSelectionEquiv f
  exact (Fintype.sum_sigma (fun z => choice (R.symm z))).symm.trans (R.symm.sum_comp choice)

private theorem weightedChoice_centered {r N m n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (role : Fin N → FirstTreeFieldRole)
    (b w : Fin N → Fin m) (v : Fin N → GeneratorSpace n) (weight : ℂ) :
    let choice := if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      then finiteVolumeBBFChoicePolynomial C a role h b w v else 0
    weight • (choice - grassmannScalarPart n choice • 1) =
      if firstTreeRoleCount role .external = 0 then 0 else weight • choice := by
  intro choice
  dsimp only [choice]
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · simp only [dite_eq_left hb]
    by_cases hf : firstTreeRoleCount role .external = 0
    · rw [ite_eq_left hf, ← finiteVolumeBBFChoicePolynomial_eq_vacuum C a role hb b w v hf,
        sub_self, smul_zero]
    · rw [ite_eq_right hf, finiteVolumeBBFChoicePolynomial_vacuum_eq_zero C a role hb b w v hf,
        zero_smul, sub_zero]
  · simp only [dite_eq_right hb, map_zero, zero_smul, sub_zero, smul_zero, ite_self]

private theorem sampledRetainedWord_sum_siteSelections
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {r m d n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace n)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ u, ¬ Even (u.1.val + 2) → c u = 0)
    (hm : ∀ u, ¬ Even (u.1.val + 2) → mark u = 0)
    (root : Fin (r + 1)) :
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let W (u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) :=
      let a := finiteVolumeBBFSiteWord ∘ u
      let L := firstTreeInputSlotLabel a
      finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily a)
        (black ∘ L) (b ∘ L) (w ∘ L) (v ∘ L)
    (∑ u, (∏ i, if i = root then mark (u i) else c (u i)) •
      (W u - grassmannScalarPart n (W u) • 1)) =
      ∑ a, witnessEndpointSampledRetainedTerm Γ C b w v c mark root a := by
  intro black W
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  let f (i : Fin (r + 1)) := (u i).1.val + 2
  let y (i : Fin (r + 1)) := finiteVolumeBBFSiteWordCoordinates Γ _ (u i).2
  let weight := ∏ i, if i = root then mark (u i) else c (u i)
  by_cases he : ∀ i, Even (f i)
  · have hword : finiteVolumeBBFSiteWord (Γ := Γ) ∘ u = fun i => List.ofFn (y i) := by
      funext i
      exact ite_eq_left (he i)
    let slot := jetKernelOneStepInputEnum f
    let coord k := y (slot.symm k).1 (slot.symm k).2
    let role (e : (i : Fin (r + 1)) → Finset (Fin (f i))) :=
      firstTreeChoiceRole (black ∘ coord) ((Finset.univ.sigma e).map slot.toEmbedding)ᶜ
    let choice (e : (i : Fin (r + 1)) → Finset (Fin (f i))) :=
      if h : firstTreeRoleCount (role e) .fastWhite = firstTreeRoleCount (role e) .fastBlack then
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) (role e) h
          (b ∘ coord) (w ∘ coord) (v ∘ coord)
      else 0
    have hW : W u = ∑ e, choice e := by
      dsimp only [W]
      rw [hword, finiteVolumeBBFWordPolynomial_ofFn C f he y black b w v,
        finiteVolumeBBFWordPolynomial_eq_retained_sum C _ f slot]
      exact retainedSelection_sum f choice
    rw [hW, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun e _ =>
      weightedChoice_centered C (jetKernelOneStepInputFamily f) (role e)
        (b ∘ coord) (w ∘ coord) (v ∘ coord) weight
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hw : weight = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      split
      · exact hm (u i) hi
      · exact hc (u i) hi)
    change weight • _ = _
    rw [hw, zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro e _
    have hw' : (∏ i, if i = root then mark (u i) else c (u i)) = 0 := hw
    simp [witnessEndpointSampledRetainedTerm, hw']

set_option backward.isDefEq.respectTransparency false in
/-- The centered order of the stopped insertion admits the same
degree, retained-occurrence and colour fibres as the unmarked chart.
Only the single distinguished site's coefficient is replaced. The
active restriction acts after the signed contractions have been
formed (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledMarkedOrder_centered_eq_retainedSelections_of_siteWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (c m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hc : ∀ u, ¬ Even (u.1.val + 2) → c u = 0)
    (hm : ∀ u, ¬ Even (u.1.val + 2) → m u = 0)
    (j : ℕ) (U Q : Algebra d) (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)) = 0) :
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let v x := if black x then blackVector (idx x) else whiteVector (idx x)
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    U = ExteriorAlgebra.map F (∑ i, c i • node i) →
    Q = ExteriorAlgebra.map F (∑ i, m i • node i) →
    E j Q = E j (R j) →
    let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
    ∀ r : ℕ,
    let term root := witnessEndpointSampledRetainedTerm Γ Cq idx idx
      (((t j • LinearMap.id).comp F) ∘ v) c m (r := r) root
    let mark := deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
      (E j U + z • E j (R j)) (r + 1)) 0
    mark - grassmannScalarPart d mark • 1 =
      E (j + 1) ((((r + 1).factorial : ℂ)⁻¹) • ∑ root,
        ∑ f : Fin (r + 1) → Fin (2 * d),
          ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))},
            ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
              ∑ b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
                ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
                    (fun i k => decide ((y i k).1.1.val % 2 = 0)) = b},
                  term root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
                    ⟨f, ⟨e, S⟩, y.val⟩)) := by
  intro C E P R F black idx v word node hU hQ hR Cq r term mark
  have heven (i : FiniteVolumeBBFSiteWordIndex Γ d) : Even (word i).length := by
    by_cases h : Even (i.1.val + 2) <;> simp [word, finiteVolumeBBFSiteWord, h]
  let e := (((t j • LinearMap.id).comp F) ∘ v)
  let W (u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) :=
    let a := word ∘ u
    let L := firstTreeInputSlotLabel a
    finiteVolumeBBFWordPolynomial Cq (firstTreeInputWordFamily a)
      (black ∘ L) (idx ∘ L) (idx ∘ L) (e ∘ L)
  have h := witnessEndpoint_sampledMarkedOrder_centered_eq_retained_of_siteWords Γ τ hτ g grid
    site active t correction Z₀ Q₀ word c m black idx idx heven j U Q hactive hsupport hU hQ hR r
  let weight (u : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d)
      (root : Fin (r + 1)) := ∏ i, if i = root then m (u i) else c (u i)
  let fac := ((r + 1).factorial : ℂ)⁻¹
  calc
    _ = E (j + 1) (fac • ∑ u, ∑ root,
        weight u root • (W u - grassmannScalarPart d (W u) • 1)) := by
      rw [h]
      apply congrArg (fun X : Algebra d => E (j + 1) (fac • X))
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun root _ => ?_
      apply congrArg (weight u root • ·)
      exact (witnessEndpoint_bbfWord_centered_eq_retained Cq (firstTreeInputWordFamily (word ∘ u))
        _ _ _ _).symm
    _ = E (j + 1) (fac • ∑ root, ∑ a, term root a) := by
      apply congrArg (fun X : Algebra d => E (j + 1) (fac • X))
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun root _ =>
        sampledRetainedWord_sum_siteSelections Γ Cq idx idx e c m hc hm root
    _ = _ := by
      apply congrArg (fun X : Algebra d => E (j + 1) (fac • X))
      exact Finset.sum_congr rfl fun root _ =>
        finiteVolumeBBF_sum_siteWordSelections Γ d (r + 1) (term root)

end TiltedIsing.Impl.Transfer
