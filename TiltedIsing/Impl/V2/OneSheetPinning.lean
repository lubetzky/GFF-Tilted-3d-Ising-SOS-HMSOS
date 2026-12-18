-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffJointWindow
import all TiltedIsing.Impl.Ising.GasRepresentation
import TiltedIsing.Impl.PhaseTree.ComponentConfiguration
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalEventWeights
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic

/-! # Pinning for a placed one-sheet erasure -/

public section

namespace TiltedIsing.V2

open TiltedIsing.Impl TiltedIsing.Impl.Tetris TiltedIsing.Impl.Erasure
open TiltedIsing.Impl.Ising
open MeasureTheory
open scoped BigOperators FinsetFamily Sym2

private abbrev lowerCube (a b : ℕ+) (B : ℕ) : Cube :=
  (0, 0, -(B : ℤ) - ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) - 1)

private abbrev upperCube (B : ℕ) : Cube := (0, 0, (B : ℤ) + 1)

private abbrev endContact {n a b : ℕ+} {B : ℕ} (σ : tiltedConfigs n a b B)
    (c d : Cube) : Prop :=
  (SameSpinComponent n a b σ.1 c (lowerCube a b B) ∧
    SameSpinComponent n a b σ.1 d (upperCube B)) ∨
  (SameSpinComponent n a b σ.1 c (upperCube B) ∧
    SameSpinComponent n a b σ.1 d (lowerCube a b B))

private theorem erasure_ne_iff_endContact {n a b : ℕ+} {B : ℕ}
    (σ : tiltedConfigs n a b B) (hK : endSeparatingCount n a b B σ = 1) (e : Bond) :
    isingErasure n a b B σ e.1 ≠ isingErasure n a b B σ (e.1 + unitVec e.2) ↔
      endContact σ e.1 (e.1 + unitVec e.2) := by
  have hlo : σ.1 (lowerCube a b B) = true :=
    σ.2.2.1 _ (lowerEnd_inBottomSlab n a b B)
  have hhi : σ.1 (upperCube B) = false :=
    σ.2.2.2 _ (upperEnd_inTopSlab n a b B)
  change e ∈ disagreementBonds (isingErasure n a b B σ) ↔ _
  rw [gas_erasureBonds_phaseEdge, gasMiddleEdge_eq_ends n a b B σ hK,
    gasPhaseEdge, Sym2.eq_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl ⟨gasSameSpinComponent_of_quot_eq n a b σ.1 h.1,
        gasSameSpinComponent_of_quot_eq n a b σ.1 h.2⟩
    · exact Or.inr ⟨gasSameSpinComponent_of_quot_eq n a b σ.1 h.1,
        gasSameSpinComponent_of_quot_eq n a b σ.1 h.2⟩
  · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
    · refine ⟨?_, Or.inl ⟨Quot.sound hc, Quot.sound hd⟩⟩
      rw [sameSpinComponent_spin n a b σ.1 hc, sameSpinComponent_spin n a b σ.1 hd,
        hlo, hhi]
      decide
    · refine ⟨?_, Or.inr ⟨Quot.sound hc, Quot.sound hd⟩⟩
      rw [sameSpinComponent_spin n a b σ.1 hc, sameSpinComponent_spin n a b σ.1 hd,
        hlo, hhi]
      decide

private theorem endSeparatingCount_eq_one_of_endContact {n a b : ℕ+} {B : ℕ}
    (σ : tiltedConfigs n a b B) (e : Bond)
    (he : σ.1 e.1 ≠ σ.1 (e.1 + unitVec e.2))
    (hc : endContact σ e.1 (e.1 + unitVec e.2)) :
    endSeparatingCount n a b B σ = 1 := by
  let lo : Quot (SameSpinComponent n a b σ.1) := Quot.mk _ (lowerCube a b B)
  let hi : Quot (SameSpinComponent n a b σ.1) := Quot.mk _ (upperCube B)
  have hne : lo ≠ hi := by
    intro h
    have hspin := congrArg (componentSpin n a b σ.1) h
    change σ.1 (lowerCube a b B) = σ.1 (upperCube B) at hspin
    rw [σ.2.2.1 _ (lowerEnd_inBottomSlab n a b B),
      σ.2.2.2 _ (upperEnd_inTopSlab n a b B)] at hspin
    contradiction
  have hadj : (phaseGraph n a b σ.1).Adj lo hi := by
    apply (SimpleGraph.fromRel_adj _ _ _).2
    refine ⟨hne, ?_⟩
    rcases hc with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact Or.inl ⟨e.1, e.2, he, Quot.sound hc, Quot.sound hd⟩
    · exact Or.inr ⟨e.1, e.2, he, Quot.sound hc, Quot.sound hd⟩
  let htree := (phaseTree_wellDefined n a b B σ.1 σ.2).2.2.1
  let p := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
  apply (endSeparatingCount_eq_one_iff_path_length_eq_one n a b B σ).2
  change (Classical.choose (htree.existsUnique_path lo hi)).length = 1
  rw [← (Classical.choose_spec (htree.existsUnique_path lo hi)).2 p
    (SimpleGraph.Walk.IsPath.of_adj hadj)]
  rfl

private theorem square_has_disagreement {η : Cube → Bool} {c u v : Cube} {i j : Fin 3}
    (hu : SquareVertex c i j u) (hv : SquareVertex c i j v) (hne : η u ≠ η v) :
    ∃ e : Bond, SquareVertex c i j e.1 ∧ SquareVertex c i j (e.1 + unitVec e.2) ∧
      η e.1 ≠ η (e.1 + unitVec e.2) := by
  by_contra! h
  have h₁ := h (c, i) (squareBond_endpoints c i j (Or.inl rfl)).1
    (squareBond_endpoints c i j (Or.inl rfl)).2
  have h₂ := h (c, j) (squareBond_endpoints c i j (Or.inr (Or.inl rfl))).1
    (squareBond_endpoints c i j (Or.inr (Or.inl rfl))).2
  have h₃ := h (c + unitVec i, j)
    (squareBond_endpoints c i j (Or.inr (Or.inr (Or.inr rfl)))).1
    (squareBond_endpoints c i j (Or.inr (Or.inr (Or.inr rfl)))).2
  have hall (w : Cube) (hw : SquareVertex c i j w) : η c = η w := by
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · exact h₁
    · exact h₂
    · exact h₁.trans h₃
  exact hne ((hall u hu).symm.trans (hall v hv))

private theorem erasure_eq_on_component {n a b : ℕ+} {B : ℕ}
    (σ : tiltedConfigs n a b B) {c d : Cube} (hcd : SameSpinComponent n a b σ.1 c d) :
    isingErasure n a b B σ c = isingErasure n a b B σ d := by
  obtain ⟨e, he, hmid⟩ := erasureMiddleEdge_has_disagreement_bond n a b B σ
  obtain ⟨q, hq, _⟩ := phaseTree_torus_cochain_spin_and_incidence n a b B σ.1 σ.2 e he
  have hmarked (e' : Bond) : q e'.1 ≠ q (e'.1 + unitVec e'.2) ↔ IsErasureBond n a b B σ e' :=
    (hq.2.1 e').trans (isErasureBond_iff_selectedComponent n a b B σ e he hmid e').symm
  have hqη := (isingErasure_spec n a b B σ).2 q ⟨hq.1, hmarked, hq.2.2.1⟩
  exact hqη ▸ hq.2.2.2.1 c d hcd

/-- Agreement with the placed erasure can be increased while preserving the one-sheet fiber. -/
theorem oneSheetErasure_agreement_mono {n a b : ℕ+} {B : ℕ}
    (I : ErasureInterface n a b B) (σ τ : tiltedConfigs n a b B)
    (hK : endSeparatingCount n a b B σ = 1)
    (hη : isingErasure n a b B σ = I.1.1)
    (hagree : ∀ c, σ.1 c = I.1.1 c → τ.1 c = I.1.1 c) :
    endSeparatingCount n a b B τ = 1 ∧ isingErasure n a b B τ = I.1.1 := by
  let η := I.1.1
  have hlo (ρ : tiltedConfigs n a b B) : ρ.1 (lowerCube a b B) = true :=
    ρ.2.2.1 _ (lowerEnd_inBottomSlab n a b B)
  have hhi (ρ : tiltedConfigs n a b B) : ρ.1 (upperCube B) = false :=
    ρ.2.2.2 _ (upperEnd_inTopSlab n a b B)
  obtain ⟨e₀, he₀, hmid⟩ := erasureMiddleEdge_has_disagreement_bond n a b B σ
  have he₀η : η e₀.1 ≠ η (e₀.1 + unitVec e₀.2) := by
    dsimp only [η]
    rw [← hη]
    change e₀ ∈ disagreementBonds (isingErasure n a b B σ)
    apply (gas_erasureBonds_phaseEdge n a b B σ e₀).2
    refine ⟨he₀, ?_⟩
    rcases hmid with h | h
    · exact congrArg (fun p => s(p.1, p.2)) h
    · exact Sym2.eq_swap.trans (congrArg (fun p => s(p.1, p.2)) h)
  have hconst : ∀ {c d}, SameSpinComponent n a b σ.1 c d → η c = η d := by
    intro c d hcd
    dsimp only [η]
    rw [← hη]
    exact erasure_eq_on_component σ hcd
  have hmatch {d z : Cube} (hd : σ.1 d = η d) (hz : SameSpinComponent n a b σ.1 z d) :
      σ.1 z = η z :=
    (sameSpinComponent_spin n a b σ.1 hz).trans (hd.trans (hconst hz).symm)
  have hend (d : Cube) (hd : σ.1 d = η d) {c : Cube}
      (hc : SameSpinComponent n a b σ.1 c d) :
      SameSpinComponent n a b τ.1 c d := by
    have hs {z : Cube} (hz : SameSpinComponent n a b σ.1 z d) : τ.1 z = σ.1 z :=
      (hagree z (hmatch hd hz)).trans (hmatch hd hz).symm
    have hrev := sameSpinComponent_symm n a b σ.1 hc
    clear hc
    have hpres : SameSpinComponent n a b τ.1 d c := by
      induction hrev with
      | refl => exact .refl
      | @tail u v hdu huv ih =>
        have hdv := Relation.ReflTransGen.tail hdu huv
        have hu := hs (sameSpinComponent_symm n a b σ.1 hdu)
        have hv := hs (sameSpinComponent_symm n a b σ.1 hdv)
        exact ih.tail ⟨hu.trans (huv.1.trans hv.symm), huv.2⟩
    exact sameSpinComponent_symm n a b τ.1 hpres
  have hloAg : σ.1 (lowerCube a b B) = η (lowerCube a b B) := (hlo σ).trans (hlo I.1).symm
  have hhiAg : σ.1 (upperCube B) = η (upperCube B) := (hhi σ).trans (hhi I.1).symm
  have hcontact (e : Bond) (he : η e.1 ≠ η (e.1 + unitVec e.2)) :
      endContact σ e.1 (e.1 + unitVec e.2) := by
    apply (erasure_ne_iff_endContact σ hK e).1
    rw [hη]
    exact he
  have hpreserveContact (e : Bond) (he : η e.1 ≠ η (e.1 + unitVec e.2)) :
      endContact τ e.1 (e.1 + unitVec e.2) := by
    rcases hcontact e he with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact Or.inl ⟨hend _ hloAg hc, hend _ hhiAg hd⟩
    · exact Or.inr ⟨hend _ hhiAg hc, hend _ hloAg hd⟩
  have hsquare {c u v w : Cube} {i j : Fin 3} (hij : i ≠ j)
      (hu : SquareVertex c i j u) (hv : SquareVertex c i j v)
      (hw : SquareVertex c i j w) (hne : η u ≠ η v) : τ.1 w = η w := by
    obtain ⟨e, he₁, he₂, he⟩ := square_has_disagreement hu hv hne
    have hσne : σ.1 e.1 ≠ σ.1 (e.1 + unitVec e.2) := by
      have h := (gas_erasureBonds_phaseEdge n a b B σ e).1
      rw [hη] at h
      exact (h he).1
    have ⟨hag₁, hag₂⟩ : σ.1 e.1 = η e.1 ∧ σ.1 (e.1 + unitVec e.2) = η (e.1 + unitVec e.2) := by
      rcases hcontact e he with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact ⟨hmatch hloAg hc, hmatch hhiAg hd⟩
      · exact ⟨hmatch hhiAg hc, hmatch hloAg hd⟩
    apply hagree
    by_cases h : σ.1 w = σ.1 e.1
    · exact hmatch hag₁ (sameSpinComponent_square n a b σ.1 c i j hij hw he₁ h)
    · have h' : σ.1 w = σ.1 (e.1 + unitVec e.2) := by
        cases h₁ : σ.1 w <;> cases h₂ : σ.1 e.1 <;>
          cases h₃ : σ.1 (e.1 + unitVec e.2) <;> simp_all
      exact hmatch hag₂ (sameSpinComponent_square n a b σ.1 c i j hij hw he₂ h')
  have hconstτ : ∀ {c d}, SameSpinComponent n a b τ.1 c d → η c = η d := by
    intro c d hcd
    induction hcd with
    | refl => rfl
    | @tail u v _ huv ih =>
      apply ih.trans
      rcases huv.2 with hadj | hp
      · obtain ⟨c, i, j, hij, hu, hv⟩ := starAdj_square hadj
        by_contra hne
        exact hne ((hsquare hij hu hv hu hne).symm.trans
          (huv.1.trans (hsquare hij hu hv hv hne)))
      · exact spin_eq_of_period n a b B η I.1.2 hp
  have he₀τ : τ.1 e₀.1 ≠ τ.1 (e₀.1 + unitVec e₀.2) := by
    rcases hpreserveContact e₀ he₀η with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [sameSpinComponent_spin n a b τ.1 h₁, sameSpinComponent_spin n a b τ.1 h₂,
        hlo τ, hhi τ]
      decide
    · rw [sameSpinComponent_spin n a b τ.1 h₁, sameSpinComponent_spin n a b τ.1 h₂,
        hlo τ, hhi τ]
      decide
  have hKτ := endSeparatingCount_eq_one_of_endContact τ e₀ he₀τ (hpreserveContact e₀ he₀η)
  refine ⟨hKτ, ((isingErasure_spec n a b B τ).2 η ⟨I.1.2.1, ?_, hlo I.1⟩).symm⟩
  intro e
  rw [← (bubble_free_cut n a b B τ).2.1 e, erasure_ne_iff_endContact τ hKτ]
  refine ⟨hpreserveContact e, ?_⟩
  have hloη : η (lowerCube a b B) = true := hlo I.1
  have hhiη : η (upperCube B) = false := hhi I.1
  rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
  · rw [hconstτ hc, hconstτ hd, hloη, hhiη]
    decide
  · rw [hconstτ hc, hconstτ hd, hhiη, hloη]
    decide

private def combineSpin (f : Bool → Bool → Bool) (η σ τ : Bool) : Bool :=
  if f (σ == η) (τ == η) then η else !η

private def combineAgreement {n a b : ℕ+} {B : ℕ} (f : Bool → Bool → Bool)
    (hf : f true true = true) (η σ τ : tiltedConfigs n a b B) :
    tiltedConfigs n a b B := by
  refine ⟨fun c => combineSpin f (η.1 c) (σ.1 c) (τ.1 c), ?_, ?_, ?_⟩
  · intro c
    exact ⟨by simp only [(η.2.1 c).1, (σ.2.1 c).1, (τ.2.1 c).1],
      by simp only [(η.2.1 c).2, (σ.2.1 c).2, (τ.2.1 c).2]⟩
  · intro c hc
    simp [combineSpin, η.2.2.1 c hc, σ.2.2.1 c hc, τ.2.2.1 c hc, hf]
  · intro c hc
    simp [combineSpin, η.2.2.2 c hc, σ.2.2.2 c hc, τ.2.2.2 c hc, hf]

private def bondCost (s t : Bool) : ℕ := if s ≠ t then 1 else 0

private theorem combineSpin_bondCost_le (a b s t u v : Bool)
    (h : a ≠ b → s = a ∧ t = b) :
    bondCost (combineSpin (· && ·) a s u) (combineSpin (· && ·) b t v) +
        bondCost (combineSpin (· || ·) a s u) (combineSpin (· || ·) b t v) ≤
      bondCost s t + bondCost u v := by
  cases a <;> cases b <;> cases s <;> cases t <;> cases u <;> cases v <;>
    simp_all [combineSpin, bondCost]

private theorem oneSheet_agreementEnergy_submodular {n a b : ℕ+} {B : ℕ}
    (I : ErasureInterface n a b B) (σ τ : tiltedConfigs n a b B)
    (hK : endSeparatingCount n a b B σ = 1)
    (hη : isingErasure n a b B σ = I.1.1) :
    isingEnergy n (combineAgreement (· && ·) rfl I.1 σ τ).1 +
        isingEnergy n (combineAgreement (· || ·) rfl I.1 σ τ).1 ≤
      isingEnergy n σ.1 + isingEnergy n τ.1 := by
  classical
  let m := combineAgreement (· && ·) rfl I.1 σ τ
  let j := combineAgreement (· || ·) rfl I.1 σ τ
  let S := gasCellDisagreements n a b B σ ∪ gasCellDisagreements n a b B τ ∪
    gasCellDisagreements n a b B m ∪ gasCellDisagreements n a b B j
  let cost (ρ : tiltedConfigs n a b B) (e : Bond) :=
    if 0 ≤ e.1.1 ∧ e.1.1 < ((n : ℕ) : ℤ) ∧
        0 ≤ e.1.2.1 ∧ e.1.2.1 < ((n : ℕ) : ℤ)
    then bondCost (ρ.1 e.1) (ρ.1 (e.1 + unitVec e.2))
    else 0
  have hsum (ρ : tiltedConfigs n a b B)
      (hρ : gasCellDisagreements n a b B ρ ⊆ S) :
      isingEnergy n ρ.1 = ∑ e ∈ S, cost ρ e := by
    have hfilter : S.filter (fun e => e ∈ gasCellDisagreementSet n ρ.1) =
        gasCellDisagreements n a b B ρ := by
      ext e
      have hmem : e ∈ gasCellDisagreements n a b B ρ ↔
          e ∈ gasCellDisagreementSet n ρ.1 := by
        exact Set.Finite.mem_toFinset _
      exact Finset.mem_filter.trans
        ((and_iff_right_of_imp (fun he => hρ (hmem.mpr he))).trans hmem.symm)
    have hcost (e : Bond) :
        cost ρ e = if e ∈ gasCellDisagreementSet n ρ.1 then 1 else 0 := by
      by_cases he : 0 ≤ e.1.1 ∧ e.1.1 < ((n : ℕ) : ℤ) ∧
          0 ≤ e.1.2.1 ∧ e.1.2.1 < ((n : ℕ) : ℤ)
      · simp [cost, bondCost, gasCellDisagreementSet, he.1, he.2.1, he.2.2.1, he.2.2.2]
      · have hn : e ∉ gasCellDisagreementSet n ρ.1 := fun h =>
          he ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        simp [cost, he, hn]
    have hcard : isingEnergy n ρ.1 = (gasCellDisagreements n a b B ρ).card := by
      change (gasCellDisagreementSet n ρ.1).ncard = _
      exact Set.ncard_eq_toFinset_card _ (isingEnergy_bonds_finite n a b B ρ.1 ρ.2)
    simp_rw [hcost, Finset.sum_boole, hfilter]
    exact hcard
  change isingEnergy n m.1 + isingEnergy n j.1 ≤ isingEnergy n σ.1 + isingEnergy n τ.1
  rw [hsum m (by intro e he; simp [S, he]), hsum j (by intro e he; simp [S, he]),
    hsum σ (by intro e he; simp [S, he]), hsum τ (by intro e he; simp [S, he]),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : 0 ≤ e.1.1 ∧ e.1.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ e.1.2.1 ∧ e.1.2.1 < ((n : ℕ) : ℤ)
  · simp only [cost, ite_eq_left he]
    apply combineSpin_bondCost_le
    intro h
    have hc := (erasure_ne_iff_endContact σ hK e).mp (by rw [hη]; exact h)
    have hagree {c d : Cube} (hcd : SameSpinComponent n a b σ.1 c d)
        (hd : σ.1 d = I.1.1 d) : σ.1 c = I.1.1 c := by
      rw [sameSpinComponent_spin n a b σ.1 hcd, hd, ← hη, erasure_eq_on_component σ hcd]
    have hlo : σ.1 (lowerCube a b B) = I.1.1 (lowerCube a b B) :=
      (σ.2.2.1 _ (lowerEnd_inBottomSlab n a b B)).trans
        (I.1.2.2.1 _ (lowerEnd_inBottomSlab n a b B)).symm
    have hhi : σ.1 (upperCube B) = I.1.1 (upperCube B) :=
      (σ.2.2.2 _ (upperEnd_inTopSlab n a b B)).trans
        (I.1.2.2.2 _ (upperEnd_inTopSlab n a b B)).symm
    rcases hc with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact ⟨hagree hc hlo, hagree hd hhi⟩
    · exact ⟨hagree hc hhi, hagree hd hlo⟩
  · simp [cost, he]

/-- Pinning spins to a placed bubble-free interface increases the mass of its one-sheet fiber
in the sense of the joint Gibbs probability inequality. -/
@[expose] def OneSheetPinningStatement : Prop :=
  ∀ {n a b : ℕ+} {B : ℕ} {β : ℝ}, 0 ≤ β →
    ∀ (I : ErasureInterface n a b B) (P : Set Cube),
      let μ := isingFiniteCylinderConfigGibbsLaw β n a b B
      let E := {σ : tiltedConfigs n a b B |
        endSeparatingCount n a b B σ = 1 ∧ isingErasure n a b B σ = I.1.1}
      let C := {σ : tiltedConfigs n a b B | Set.EqOn σ.1 I.1.1 P}
      μ.real E * μ.real C ≤ μ.real (E ∩ C)

/-- The one-sheet erasure event is positively correlated with agreement pins. -/
theorem oneSheet_pinning : OneSheetPinningStatement := by
  classical
  intro n a b B β hβ I P
  let α := tiltedConfigs n a b B
  let : Fintype α := (tiltedConfigs_finite n a b B).fintype
  let μ := isingFiniteCylinderConfigGibbsLaw β n a b B
  let E : Set α := {σ | endSeparatingCount n a b B σ = 1 ∧ isingErasure n a b B σ = I.1.1}
  let C : Set α := {σ | Set.EqOn σ.1 I.1.1 P}
  change μ.real E * μ.real C ≤ μ.real (E ∩ C)
  let w (σ : α) := Real.exp (-β * (isingEnergy n σ.1 : ℝ))
  let Z := ∑ σ, w σ
  have hw (σ : α) : 0 < w σ := Real.exp_pos _
  have hZ : 0 < Z :=
    Finset.sum_pos (fun σ _ => hw σ) ⟨I.1, Finset.mem_univ _⟩
  have hμ (A : Set α) : μ.real A = (∑ σ, A.indicator w σ) / Z := by
    have heq : μ = TiltedIsing.Impl.Transfer.isingLawOfWeights w id := by
      unfold μ isingFiniteCylinderConfigGibbsLaw
      exact TiltedIsing.Impl.Transfer.isingLawOfWeights_exp_energy
        (fun σ : α => (isingEnergy n σ.1 : ℝ)) id β
    rw [heq, TiltedIsing.Impl.Transfer.isingLawOfWeights_real_apply w id A
      (Set.toFinite A).measurableSet (fun σ => (hw σ).le) Summable.of_finite]
    simp only [Set.preimage_id, tsum_fintype, Z]
  let x (σ : α) (c : Cube) := σ.1 c == I.1.1 c
  have hx : Function.Injective x := by
    intro σ τ h
    apply Subtype.ext
    funext c
    have hc := congrFun h c
    change (σ.1 c == I.1.1 c) = (τ.1 c == I.1.1 c) at hc
    generalize σ.1 c = s at hc ⊢
    generalize τ.1 c = t at hc ⊢
    generalize I.1.1 c = e at hc
    cases s <;> cases t <;> cases e <;> simp_all
  have hcombine (f : Bool → Bool → Bool) (hf : f true true = true) (σ τ : α) :
      x (combineAgreement f hf I.1 σ τ) = fun c => f (x σ c) (x τ c) := by
    funext c
    change ((if f (x σ c) (x τ c) then I.1.1 c else !I.1.1 c) == I.1.1 c) = _
    cases f (x σ c) (x τ c) <;> cases I.1.1 c <;> rfl
  let meet := combineAgreement (· && ·) rfl I.1
  let join := combineAgreement (· || ·) rfl I.1
  have hmeet (σ τ : α) : x (meet σ τ) = x σ ⊓ x τ := hcombine _ rfl σ τ
  have hjoin (σ τ : α) : x (join σ τ) = x σ ⊔ x τ := hcombine _ rfl σ τ
  have hjoin_mem {σ τ : α} (hσ : σ ∈ E) (hτ : τ ∈ C) : join σ τ ∈ E ∩ C := by
    have hor (c : Cube) : x (join σ τ) c = (x σ c || x τ c) :=
      congrFun (hcombine (· || ·) rfl σ τ) c
    refine ⟨oneSheetErasure_agreement_mono I σ (join σ τ) hσ.1 hσ.2 ?_, ?_⟩
    · intro c hc
      have he : x σ c = true := by simp [x, hc]
      have hj : x (join σ τ) c = true := (hor c).trans (by simp [he])
      simpa only [x, beq_iff_eq] using hj
    · intro c hc
      have he : x τ c = true := by simp [x, hτ hc]
      have hj : x (join σ τ) c = true := (hor c).trans (by simp [he])
      simpa only [x, beq_iff_eq] using hj
  let G (u : α → ℝ) := Function.extend x u (0 : (Cube → Bool) → ℝ)
  have hG (u : α → ℝ) (σ : α) : G u (x σ) = u σ := hx.extend_apply _ _ _
  have hzero (u : α → ℝ) (y : Cube → Bool) (hy : ¬∃ σ, x σ = y) : G u y = 0 :=
    Function.extend_apply' _ _ _ hy
  have hGn (u : α → ℝ) (hu : ∀ σ, 0 ≤ u σ) : 0 ≤ G u := by
    intro y
    by_cases hy : ∃ σ, x σ = y
    · obtain ⟨σ, rfl⟩ := hy
      rw [hG]
      exact hu σ
    · rw [hzero u y hy]
      exact le_rfl
  let F (A : Set α) := G (A.indicator w)
  have hFn (A : Set α) : 0 ≤ F A :=
    hGn _ (fun σ => Set.indicator_nonneg (fun τ _ => (hw τ).le) σ)
  have hpoint (y z : Cube → Bool) : F E y * F C z ≤ G w (y ⊓ z) * F (E ∩ C) (y ⊔ z) := by
    have hnonneg := mul_nonneg (hGn w (fun σ => (hw σ).le) (y ⊓ z))
      (hFn (E ∩ C) (y ⊔ z))
    by_cases hy : ∃ σ, x σ = y
    swap
    · simpa only [F, hzero _ _ hy, zero_mul] using hnonneg
    by_cases hz : ∃ τ, x τ = z
    swap
    · simpa only [F, hzero _ _ hz, mul_zero] using hnonneg
    obtain ⟨σ, rfl⟩ := hy
    obtain ⟨τ, rfl⟩ := hz
    by_cases hσ : σ ∈ E
    swap
    · simpa only [F, hG, Set.indicator_of_notMem hσ, zero_mul] using hnonneg
    by_cases hτ : τ ∈ C
    swap
    · simpa only [F, hG, Set.indicator_of_notMem hτ, mul_zero] using hnonneg
    simp only [F, ← hmeet σ τ, ← hjoin σ τ, hG, Set.indicator_of_mem hσ,
      Set.indicator_of_mem hτ, Set.indicator_of_mem (hjoin_mem hσ hτ)]
    have henergy : (isingEnergy n (meet σ τ).1 : ℝ) + isingEnergy n (join σ τ).1 ≤
        (isingEnergy n σ.1 : ℝ) + isingEnergy n τ.1 := by
      exact_mod_cast oneSheet_agreementEnergy_submodular I σ τ hσ.1 hσ.2
    simp only [w, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonpos_left henergy (neg_nonpos.mpr hβ)
  let S := Finset.univ.map (⟨x, hx⟩ : α ↪ (Cube → Bool))
  have hS (y : Cube → Bool) : y ∈ S ↔ ∃ σ, x σ = y := by
    simp [S, Finset.mem_map]
  have hinfs : S ⊼ S = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_infs.mp hy
      obtain ⟨σ, rfl⟩ := (hS u).mp hu
      obtain ⟨τ, rfl⟩ := (hS v).mp hv
      exact (hS _).mpr ⟨meet σ τ, hmeet σ τ⟩
    · intro hy
      exact Finset.mem_infs.mpr ⟨y, hy, y, hy, inf_idem y⟩
  have hsups : S ⊻ S = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sups.mp hy
      obtain ⟨σ, rfl⟩ := (hS u).mp hu
      obtain ⟨τ, rfl⟩ := (hS v).mp hv
      exact (hS _).mpr ⟨join σ τ, hjoin σ τ⟩
    · intro hy
      exact Finset.mem_sups.mpr ⟨y, hy, y, hy, sup_idem y⟩
  have hsum (u : α → ℝ) : ∑ y ∈ S, G u y = ∑ σ, u σ := by
    simp only [S, Finset.sum_map, Function.Embedding.coeFn_mk, hG]
  have hineq := four_functions_theorem (F E) (F C) (G w) (F (E ∩ C))
    (hFn E) (hFn C) (hGn w (fun σ => (hw σ).le)) (hFn (E ∩ C)) hpoint S S
  rw [hinfs, hsups] at hineq
  simp only [F, hsum] at hineq
  rw [hμ, hμ, hμ, div_mul_div_comm]
  calc
    _ ≤ (Z * ∑ σ, (E ∩ C).indicator w σ) / (Z * Z) :=
      div_le_div_of_nonneg_right hineq (mul_nonneg hZ.le hZ.le)
    _ = _ := by rw [mul_div_mul_left _ _ hZ.ne']

end TiltedIsing.V2
