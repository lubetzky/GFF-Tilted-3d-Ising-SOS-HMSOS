-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Erasure.StepsCore
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.Erasure

open TiltedIsing.Impl.Tetris

/-- Internal coordinate shift `σ(c + γ)` on cube lower corners. The source translation
`σ(c - γ)` is `translateConfiguration (-γ) σ` (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def translateConfiguration (γ : ℤ × ℤ × ℤ)
    (σ : ℤ × ℤ × ℤ → Bool) : ℤ × ℤ × ℤ → Bool := fun c => σ (c + γ)

theorem translate_period_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (γ : ℤ × ℤ × ℤ)
    (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ) :
    translateConfiguration γ σ.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  have heq : translateConfiguration γ σ.1 = σ.1 := by
    funext c
    dsimp [translateConfiguration]
    have hperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ ((c + γ) - c) := by
      simpa using hγ
    exact (TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ.1 σ.2 hperiod).symm
  rw [heq]
  exact σ.2

private noncomputable def translationSlabLevel (n Θ₁ Θ₂ : ℕ+)
    (c : ℤ × ℤ × ℤ) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

private noncomputable def lowerSlabProbe (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Cube → Bool :=
  fun c => decide (translationSlabLevel n Θ₁ Θ₂ c < -(M : ℝ))

private noncomputable def upperSlabProbe (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Cube → Bool :=
  fun c => decide (translationSlabLevel n Θ₁ Θ₂ c ≤ (M : ℝ))

private theorem translationSlabLevel_period₁ (n Θ₁ Θ₂ : ℕ+) (c : Cube) :
    translationSlabLevel n Θ₁ Θ₂
        (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
      translationSlabLevel n Θ₁ Θ₂ c := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold translationSlabLevel
  push_cast
  field_simp
  ring

private theorem translationSlabLevel_period₂ (n Θ₁ Θ₂ : ℕ+) (c : Cube) :
    translationSlabLevel n Θ₁ Θ₂
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
      translationSlabLevel n Θ₁ Θ₂ c := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold translationSlabLevel
  push_cast
  field_simp
  ring

private theorem lowerSlabProbe_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    lowerSlabProbe n Θ₁ Θ₂ M ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact ⟨by simp [lowerSlabProbe, translationSlabLevel_period₁],
      by simp [lowerSlabProbe, translationSlabLevel_period₂]⟩
  · intro c hc
    change decide (translationSlabLevel n Θ₁ Θ₂ c < -(M : ℝ)) = true
    apply decide_eq_true
    dsimp [TiltedIsing.InBottomSlab] at hc
    unfold translationSlabLevel
    push_cast
    linarith
  · intro c hc
    change decide (translationSlabLevel n Θ₁ Θ₂ c < -(M : ℝ)) = false
    apply decide_eq_false
    dsimp [TiltedIsing.InTopSlab] at hc
    unfold translationSlabLevel
    push_cast
    have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith

private theorem upperSlabProbe_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    upperSlabProbe n Θ₁ Θ₂ M ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact ⟨by simp [upperSlabProbe, translationSlabLevel_period₁],
      by simp [upperSlabProbe, translationSlabLevel_period₂]⟩
  · intro c hc
    change decide (translationSlabLevel n Θ₁ Θ₂ c ≤ (M : ℝ)) = true
    apply decide_eq_true
    dsimp [TiltedIsing.InBottomSlab] at hc
    unfold translationSlabLevel
    push_cast
    have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  · intro c hc
    change decide (translationSlabLevel n Θ₁ Θ₂ c ≤ (M : ℝ)) = false
    apply decide_eq_false
    dsimp [TiltedIsing.InTopSlab] at hc
    unfold translationSlabLevel
    push_cast
    linarith

private theorem translate_bottomSlab (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : Cube)
    (hγ : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M →
      translateConfiguration γ τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    {c : Cube} (hc : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (c + γ) := by
  have hprobe := hγ (lowerSlabProbe n Θ₁ Θ₂ M)
    (lowerSlabProbe_mem n Θ₁ Θ₂ M)
  have hvalue := hprobe.2.1 c hc
  change lowerSlabProbe n Θ₁ Θ₂ M (c + γ) = true at hvalue
  have hlevel : translationSlabLevel n Θ₁ Θ₂ (c + γ) < -(M : ℝ) :=
    of_decide_eq_true (by simpa [lowerSlabProbe, translateConfiguration] using hvalue)
  dsimp [TiltedIsing.InBottomSlab, translationSlabLevel] at hlevel ⊢
  linarith

private theorem translate_topSlab (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : Cube)
    (hγ : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M →
      translateConfiguration γ τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    {c : Cube} (hc : TiltedIsing.InTopSlab n Θ₁ Θ₂ M c) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (c + γ) := by
  have hprobe := hγ (upperSlabProbe n Θ₁ Θ₂ M)
    (upperSlabProbe_mem n Θ₁ Θ₂ M)
  have hvalue := hprobe.2.2 c hc
  change upperSlabProbe n Θ₁ Θ₂ M (c + γ) = false at hvalue
  have hnot : ¬ translationSlabLevel n Θ₁ Θ₂ (c + γ) ≤ (M : ℝ) :=
    of_decide_eq_false (by simpa [upperSlabProbe, translateConfiguration] using hvalue)
  have hlevel : (M : ℝ) < translationSlabLevel n Θ₁ Θ₂ (c + γ) := lt_of_not_ge hnot
  dsimp [TiltedIsing.InTopSlab, translationSlabLevel] at hlevel ⊢
  linarith

private theorem starAdj_translate (a b γ : Cube)
    (h : TiltedIsing.StarAdj a b) : TiltedIsing.StarAdj (a + γ) (b + γ) := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro he
    exact hne (add_right_cancel he)
  · simpa [TiltedIsing.StarAdj] using hdist

private theorem starAdj_translate_back (a b γ : Cube)
    (h : TiltedIsing.StarAdj (a + γ) (b + γ)) : TiltedIsing.StarAdj a b := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro he
    apply hne
    rw [he]
  · simpa [TiltedIsing.StarAdj] using hdist

private theorem plaquetteAdj_translate_back {b b' : (Cube × Fin 3)} (γ : Cube)
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (b.1 + γ, b.2) (b'.1 + γ, b'.2) := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  have hne' : (b.1 + γ, b.2) ≠ (b'.1 + γ, b'.2) := by
    intro heq
    apply hne
    rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
    exact Prod.ext (add_right_cancel hfst) hsnd
  refine ⟨hne', c + γ, i, j, hij, ?_, ?_⟩
  · rcases hb with h | h | h | h
    · exact Or.inl (by simpa [Prod.mk.injEq] using congrArg (fun x => (x.1 + γ, x.2)) h)
    · exact Or.inr (Or.inl (by simpa [Prod.mk.injEq] using congrArg (fun x => (x.1 + γ, x.2)) h))
    · exact Or.inr (Or.inr (Or.inl (by
        have h' := congrArg (fun x => (x.1 + γ, x.2)) h
        simpa [Prod.mk.injEq, add_assoc, add_left_comm, add_comm] using h')))
    · exact Or.inr (Or.inr (Or.inr (by
        have h' := congrArg (fun x => (x.1 + γ, x.2)) h
        simpa [Prod.mk.injEq, add_assoc, add_left_comm, add_comm] using h')))
  · rcases hb' with h | h | h | h
    · exact Or.inl (by simpa [Prod.mk.injEq] using congrArg (fun x => (x.1 + γ, x.2)) h)
    · exact Or.inr (Or.inl (by simpa [Prod.mk.injEq] using congrArg (fun x => (x.1 + γ, x.2)) h))
    · exact Or.inr (Or.inr (Or.inl (by
        have h' := congrArg (fun x => (x.1 + γ, x.2)) h
        simpa [Prod.mk.injEq, add_assoc, add_left_comm, add_comm] using h')))
    · exact Or.inr (Or.inr (Or.inr (by
        have h' := congrArg (fun x => (x.1 + γ, x.2)) h
        simpa [Prod.mk.injEq, add_assoc, add_left_comm, add_comm] using h')))

private theorem samePlaquetteComponent_translateBack (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (γ : Cube) {b b' : Cube × Fin 3}
    (h : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂
      (translateConfiguration γ σ) b b') :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ
      (b.1 + γ, b.2) (b'.1 + γ, b'.2) := by
  induction h with
  | refl => exact .refl
  | @tail a a' hprev hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      constructor
      · simpa [translateConfiguration, add_assoc, add_left_comm, add_comm] using hstep.1
      constructor
      · simpa [translateConfiguration, add_assoc, add_left_comm, add_comm] using hstep.2.1
      · rcases hstep.2.2 with hadj | ⟨hdirection, hperiod⟩
        · exact Or.inl (plaquetteAdj_translate_back γ hadj)
        · have hdelta : (a'.1 + γ) - (a.1 + γ) = a'.1 - a.1 := by abel
          exact Or.inr ⟨hdirection, hdelta ▸ hperiod⟩

private theorem samePlaquetteComponent_translateForward (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (γ : Cube) {b b' : Cube × Fin 3}
    (h : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂
      (translateConfiguration γ σ) (b.1 - γ, b.2) (b'.1 - γ, b'.2) := by
  let R : Cube × Fin 3 → Cube × Fin 3 → Prop := fun a a' =>
    σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) ∧
      σ a'.1 ≠ σ (a'.1 + TiltedIsing.unitVec a'.2) ∧
      (TiltedIsing.PlaquetteAdj a a' ∨
        (a'.2 = a.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1)))
  let R' : Cube × Fin 3 → Cube × Fin 3 → Prop := fun a a' =>
    translateConfiguration γ σ a.1 ≠
        translateConfiguration γ σ (a.1 + TiltedIsing.unitVec a.2) ∧
      translateConfiguration γ σ a'.1 ≠
        translateConfiguration γ σ (a'.1 + TiltedIsing.unitVec a'.2) ∧
      (TiltedIsing.PlaquetteAdj a a' ∨
        (a'.2 = a.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1)))
  change Relation.ReflTransGen R b b' at h
  change Relation.ReflTransGen R' (b.1 - γ, b.2) (b'.1 - γ, b'.2)
  apply (Relation.ReflTransGen.lift (r := R) (p := R')
    (fun a => (a.1 - γ, a.2)) ?_ b b') h
  intro a a' hstep
  rcases hstep with ⟨hdis, hrest⟩
  rcases hrest with ⟨hdis', hadj | ⟨hdirection, hperiod⟩⟩
  · refine ⟨?_, ?_, Or.inl ?_⟩
    · have hstart : translateConfiguration γ σ (a.1 - γ) = σ a.1 := by
        simp [translateConfiguration]
      have hend : translateConfiguration γ σ
          ((a.1 - γ) + TiltedIsing.unitVec a.2) =
          σ (a.1 + TiltedIsing.unitVec a.2) := by
        simp only [translateConfiguration]
        congr 1
        abel
      rw [hstart, hend]
      exact hdis
    · have hstart : translateConfiguration γ σ (a'.1 - γ) = σ a'.1 := by
        simp [translateConfiguration]
      have hend : translateConfiguration γ σ
          ((a'.1 - γ) + TiltedIsing.unitVec a'.2) =
          σ (a'.1 + TiltedIsing.unitVec a'.2) := by
        simp only [translateConfiguration]
        congr 1
        abel
      rw [hstart, hend]
      exact hdis'
    · have h' := plaquetteAdj_translate_back (γ := -γ) hadj
      simpa only [sub_eq_add_neg, add_assoc] using h'
  · have hdelta : (a'.1 - γ) - (a.1 - γ) = a'.1 - a.1 := by abel
    refine ⟨?_, ?_, Or.inr ⟨hdirection, hdelta ▸ hperiod⟩⟩
    · have hstart : translateConfiguration γ σ (a.1 - γ) = σ a.1 := by
        simp [translateConfiguration]
      have hend : translateConfiguration γ σ
          ((a.1 - γ) + TiltedIsing.unitVec a.2) =
          σ (a.1 + TiltedIsing.unitVec a.2) := by
        simp only [translateConfiguration]
        congr 1
        abel
      rw [hstart, hend]
      exact hdis
    · have hstart : translateConfiguration γ σ (a'.1 - γ) = σ a'.1 := by
        simp [translateConfiguration]
      have hend : translateConfiguration γ σ
          ((a'.1 - γ) + TiltedIsing.unitVec a'.2) =
          σ (a'.1 + TiltedIsing.unitVec a'.2) := by
        simp only [translateConfiguration]
        congr 1
        abel
      rw [hstart, hend]
      exact hdis'

private theorem sameSpinComponent_translateBack (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (γ : Cube) {c d : Cube}
    (h : TiltedIsing.SameSpinComponent n Θ₁ Θ₂
      (translateConfiguration γ σ) c d) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ (c + γ) (d + γ) := by
  induction h with
  | refl => exact .refl
  | @tail a b hprev hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hstep with ⟨hspin, hgeom⟩
      constructor
      · simpa [translateConfiguration] using hspin
      · rcases hgeom with hadj | hperiod
        · exact Or.inl (starAdj_translate a b γ hadj)
        · exact Or.inr (by
            have hdelta : (b + γ) - (a + γ) = b - a := by abel
            rw [hdelta]
            exact hperiod)

private theorem sameSpinComponent_translateForward (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (γ : Cube) {c d : Cube}
    (h : TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂
      (translateConfiguration γ σ) (c - γ) (d - γ) := by
  let R : Cube → Cube → Prop := fun a b =>
    σ a = σ b ∧
      (TiltedIsing.StarAdj a b ∨ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (b - a))
  let R' : Cube → Cube → Prop := fun a b =>
    translateConfiguration γ σ a = translateConfiguration γ σ b ∧
      (TiltedIsing.StarAdj a b ∨ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (b - a))
  change Relation.ReflTransGen R c d at h
  change Relation.ReflTransGen R' (c - γ) (d - γ)
  apply (Relation.ReflTransGen.lift (r := R) (p := R')
    (fun x => x - γ) ?_ c d) h
  intro a b hstep
  rcases hstep with ⟨hspin, hgeom⟩
  constructor
  · simpa [translateConfiguration] using hspin
  · rcases hgeom with hadj | hperiod
    · have h' : TiltedIsing.StarAdj a b := hadj
      have h'' : TiltedIsing.StarAdj (a - γ) (b - γ) := by
        rcases h' with ⟨hne, hdist⟩
        refine ⟨?_, ?_⟩
        · intro he
          have h' := congrArg (fun x : Cube => x + γ) he
          apply hne
          simpa using h'
        · simpa [TiltedIsing.StarAdj] using hdist
      exact Or.inl h''
    · have hdelta : (b - γ) - (a - γ) = b - a := by abel
      exact Or.inr (hdelta ▸ hperiod)

private noncomputable def translationVertexMap (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (γ : Cube) :
    Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂
      (translateConfiguration γ σ)) → Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) :=
  Quot.map (fun c => c + γ) (fun _ _ h => sameSpinComponent_translateBack n Θ₁ Θ₂ σ γ h)

private theorem translationVertexMap_injective (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (γ : Cube) :
    Function.Injective (translationVertexMap n Θ₁ Θ₂ σ γ) := by
  intro x y hxy
  obtain ⟨c, hc⟩ := Quot.exists_rep x
  obtain ⟨d, hd⟩ := Quot.exists_rep y
  subst x
  subst y
  letI : Setoid Cube := {
    r := TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
    iseqv := {
      refl := fun _ => Relation.ReflTransGen.refl
      symm := by
        intro a b hab
        exact TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ hab
      trans := by
        intro a b c hab hbc
        exact Relation.ReflTransGen.trans hab hbc
    }
  }
  change Quotient.mk _ (c + γ) = Quotient.mk _ (d + γ) at hxy
  have hrel := Quotient.exact hxy
  apply Quot.sound
  simpa using sameSpinComponent_translateForward n Θ₁ Θ₂ σ γ hrel

private noncomputable def translationPhaseGraphHom (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (γ : Cube) :
    TiltedIsing.phaseGraph n Θ₁ Θ₂ (translateConfiguration γ σ) →g
      TiltedIsing.phaseGraph n Θ₁ Θ₂ σ := by
  let f := translationVertexMap n Θ₁ Θ₂ σ γ
  refine ⟨f, ?_⟩
  intro C D hAdj
  have hne : f C ≠ f D := by
    intro heq
    apply hAdj.1
    exact translationVertexMap_injective n Θ₁ Θ₂ σ γ heq
  apply (SimpleGraph.fromRel_adj _ _ _).2
  refine ⟨hne, ?_⟩
  rcases hAdj.2 with hforward | hbackward
  · obtain ⟨c, i, hbond, hC, hD⟩ := hforward
    have hcoord : (c + TiltedIsing.unitVec i) + γ =
        (c + γ) + TiltedIsing.unitVec i := by
      ext <;> simp [sub_eq_add_neg] <;> ring
    have hbond' : σ (c + γ) ≠ σ ((c + γ) + TiltedIsing.unitVec i) := by
      simpa [translateConfiguration, hcoord] using hbond
    have hfC : f C = Quot.mk _ (c + γ) := by rw [← hC]; rfl
    have hfD : f D = Quot.mk _ ((c + TiltedIsing.unitVec i) + γ) := by
      rw [← hD]
      rfl
    have hfD' : f D = Quot.mk _ ((c + γ) + TiltedIsing.unitVec i) := by
      simpa [hcoord] using hfD
    exact Or.inl ⟨c + γ, i, hbond', hfC.symm, hfD'.symm⟩
  · obtain ⟨c, i, hbond, hD, hC⟩ := hbackward
    have hcoord : (c + TiltedIsing.unitVec i) + γ =
        (c + γ) + TiltedIsing.unitVec i := by
      ext <;> simp [sub_eq_add_neg] <;> ring
    have hbond' : σ (c + γ) ≠ σ ((c + γ) + TiltedIsing.unitVec i) := by
      simpa [translateConfiguration, hcoord] using hbond
    have hfC : f C = Quot.mk _ ((c + TiltedIsing.unitVec i) + γ) := by
      rw [← hC]
      rfl
    have hfD : f D = Quot.mk _ (c + γ) := by rw [← hD]; rfl
    have hfC' : f C = Quot.mk _ ((c + γ) + TiltedIsing.unitVec i) := by
      simpa [hcoord] using hfC
    exact Or.inr ⟨c + γ, i, hbond', hfD.symm, hfC'.symm⟩

private theorem erasureMiddleEdge_translation (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (γ : Cube)
    (hspace : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M →
      translateConfiguration γ τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    let σt : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
      ⟨translateConfiguration γ σ.1, hspace σ.1 σ.2⟩
    let f := translationVertexMap n Θ₁ Θ₂ σ.1 γ
    (f (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σt).1,
      f (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σt).2) =
      TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ := by
  classical
  let σt : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    ⟨translateConfiguration γ σ.1, hspace σ.1 σ.2⟩
  let f := translationVertexMap n Θ₁ Θ₂ σ.1 γ
  let loC : Cube := (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hiC : Cube := (0, 0, (M : ℤ) + 1)
  let loT : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σt.1) := Quot.mk _ loC
  let hiT : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σt.1) := Quot.mk _ hiC
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) := Quot.mk _ loC
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) := Quot.mk _ hiC
  have hlo : f loT = lo := by
    change Quot.mk _ (loC + γ) = Quot.mk _ loC
    apply Quot.sound
    exact TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σ.1 σ.2 (loC + γ)
      (translate_bottomSlab n Θ₁ Θ₂ M γ
        hspace
        (TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M))
  have hhi : f hiT = hi := by
    change Quot.mk _ (hiC + γ) = Quot.mk _ hiC
    apply Quot.sound
    exact TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σ.1 σ.2 (hiC + γ)
      (translate_topSlab n Θ₁ Θ₂ M γ
        hspace
        (TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M))
  let Gt := TiltedIsing.phaseGraph n Θ₁ Θ₂ σt.1
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1
  let Tt := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σt.1 σt.2).2.2.1
  let T := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  have hTt := Tt.existsUnique_path loT hiT
  have hT := T.existsUnique_path lo hi
  let pt : Gt.Walk loT hiT := Classical.choose hTt
  have hpt : pt.IsPath := (Classical.choose_spec hTt).1
  let p : G.Walk lo hi := Classical.choose hT
  have hp : p.IsPath := (Classical.choose_spec hT).1
  let φ := translationPhaseGraphHom n Θ₁ Θ₂ σ.1 γ
  have hφinj : Function.Injective φ := translationVertexMap_injective n Θ₁ Θ₂ σ.1 γ
  have hφ_apply : ∀ v, φ v = f v := by
    intro v
    rfl
  have hφlo : φ loT = lo := (hφ_apply loT).trans hlo
  have hφhi : φ hiT = hi := (hφ_apply hiT).trans hhi
  let qmap := pt.map φ
  have hqmap : qmap.IsPath := hpt.map hφinj
  let q := qmap.copy hφlo hφhi
  have hq : q.IsPath := (qmap.isPath_copy hφlo hφhi).2 hqmap
  have hqEq : q = p := hT.unique hq hp
  have hqlo := congrArg
    (fun r : G.Walk lo hi => r.getVert ((r.length - 1) / 2)) hqEq
  have hqhi := congrArg
    (fun r : G.Walk lo hi => r.getVert ((r.length + 1) / 2)) hqEq
  simp only [q, qmap, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.length_map] at hqlo hqhi
  change (f (pt.getVert ((pt.length - 1) / 2)),
      f (pt.getVert ((pt.length + 1) / 2))) =
    (p.getVert ((p.length - 1) / 2), p.getVert ((p.length + 1) / 2))
  exact Prod.ext hqlo hqhi

private theorem isErasureBond_translateBack (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (γ : Cube)
    (hspace : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M →
      translateConfiguration γ τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : Cube × Fin 3)
    (hb : TiltedIsing.IsErasureBond n Θ₁ Θ₂ M
      ⟨translateConfiguration γ σ.1, hspace σ.1 σ.2⟩ b) :
    TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ (b.1 + γ, b.2) := by
  classical
  let σt : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    ⟨translateConfiguration γ σ.1, hspace σ.1 σ.2⟩
  let f := translationVertexMap n Θ₁ Θ₂ σ.1 γ
  rcases hb with ⟨b₀, hb₀, hmid, hcomp⟩
  have hdis : σ.1 (b₀.1 + γ) ≠
      σ.1 (b₀.1 + γ + TiltedIsing.unitVec b₀.2) := by
    simpa [σt, translateConfiguration, add_assoc, add_left_comm, add_comm] using hb₀
  have hMid := erasureMiddleEdge_translation n Θ₁ Θ₂ M σ γ hspace
  have hstart : f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σt.1) b₀.1) =
      Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) (b₀.1 + γ) := rfl
  have hend : f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σt.1)
      (b₀.1 + TiltedIsing.unitVec b₀.2)) =
      Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
        (b₀.1 + TiltedIsing.unitVec b₀.2 + γ) := rfl
  have hmidOld :
      (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) (b₀.1 + γ),
        Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
          (b₀.1 + γ + TiltedIsing.unitVec b₀.2)) =
          TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ ∨
      (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
          (b₀.1 + γ + TiltedIsing.unitVec b₀.2),
        Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) (b₀.1 + γ)) =
          TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ := by
    rcases hmid with hmid | hmid
    · left
      have hmap := congrArg (fun e => (f e.1, f e.2)) hmid
      rw [hstart, hend, hMid] at hmap
      simpa [add_assoc, add_left_comm, add_comm] using hmap
    · right
      have hmap := congrArg (fun e => (f e.1, f e.2)) hmid
      rw [hstart, hend, hMid] at hmap
      simpa [add_assoc, add_left_comm, add_comm] using hmap
  refine ⟨(b₀.1 + γ, b₀.2), hdis, hmidOld,
    samePlaquetteComponent_translateBack n Θ₁ Θ₂ σ.1 γ hcomp⟩

/-- Period translations act trivially on the periodic configuration
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem isingErasure_period_translation_equivariant (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (γ : ℤ × ℤ × ℤ)
    (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ) :
    TiltedIsing.isingErasure n Θ₁ Θ₂ M
      ⟨translateConfiguration γ σ.1, translate_period_mem n Θ₁ Θ₂ M σ γ hγ⟩ =
        translateConfiguration γ (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ) := by
  have heq : translateConfiguration γ σ.1 = σ.1 := by
    funext c
    dsimp [translateConfiguration]
    have hperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ ((c + γ) - c) := by
      simpa using hγ
    exact (TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ.1 σ.2 hperiod).symm
  have hsub : (⟨translateConfiguration γ σ.1,
      translate_period_mem n Θ₁ Θ₂ M σ γ hγ⟩ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) = σ :=
    Subtype.ext heq
  rw [hsub]
  funext c
  exact (TiltedIsing.Impl.Erasure.isingErasure_periodic_all n Θ₁ Θ₂ M σ γ hγ c).symm

/-- Erasure commutes with every slab-preserving lattice translation of the configuration
space (§6.6.1 [`sec:ising-bubbles`]). -/
theorem isingErasure_translation_equivariant_add (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (γ : Cube)
    (hγ : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ↔
      translateConfiguration γ τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.isingErasure n Θ₁ Θ₂ M
      ⟨translateConfiguration γ σ.1, (hγ σ.1).mp σ.2⟩ =
        translateConfiguration γ (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ) := by
  classical
  let hspace : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M →
      translateConfiguration γ τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    fun τ hτ => (hγ τ).mp hτ
  have hspaceNeg : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M →
      translateConfiguration (-γ) τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    intro τ hτ
    have hcancel : translateConfiguration γ (translateConfiguration (-γ) τ) = τ := by
      funext c
      simp [translateConfiguration, add_assoc]
    apply (hγ (translateConfiguration (-γ) τ)).mpr
    rw [hcancel]
    exact hτ
  let σt : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    ⟨translateConfiguration γ σ.1, hspace σ.1 σ.2⟩
  have hdouble :
      (⟨translateConfiguration (-γ) σt.1,
        hspaceNeg σt.1 σt.2⟩ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) = σ := by
    apply Subtype.ext
    funext c
    simp [σt, translateConfiguration]
  have hbondEquiv : ∀ b : Cube × Fin 3,
      TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σt b ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ (b.1 + γ, b.2) := by
    intro b
    constructor
    · exact isErasureBond_translateBack n Θ₁ Θ₂ M σ γ hspace b
    · intro hb
      have hb' : TiltedIsing.IsErasureBond n Θ₁ Θ₂ M
          ⟨translateConfiguration (-γ) σt.1, hspaceNeg σt.1 σt.2⟩
          (b.1 + γ, b.2) := by
        simpa [hdouble] using hb
      have hback := isErasureBond_translateBack n Θ₁ Θ₂ M σt (-γ) hspaceNeg
        (b.1 + γ, b.2) hb'
      simpa [hdouble] using hback
  let τ : Cube → Bool := TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
  let τt : Cube → Bool := translateConfiguration γ τ
  have hτperiod := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).1.1
  have hτtperiod : ∀ c : Cube,
      τt (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τt c ∧
      τt (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τt c := by
    intro c
    change τ ((c.1 + ((n : ℕ) : ℤ), c.2.1,
        c.2.2 - ((Θ₁ : ℕ) : ℤ)) + γ) = τ (c + γ) ∧
      τ ((c.1, c.2.1 + ((n : ℕ) : ℤ),
        c.2.2 - ((Θ₂ : ℕ) : ℤ)) + γ) = τ (c + γ)
    have hbase : c + γ = γ + c := by ext <;> simp <;> ring
    constructor
    · have hshift :
          (c.1 + ((n : ℕ) : ℤ), c.2.1,
            c.2.2 - ((Θ₁ : ℕ) : ℤ)) + γ =
          ((γ + c).1 + ((n : ℕ) : ℤ), (γ + c).2.1,
            (γ + c).2.2 - ((Θ₁ : ℕ) : ℤ)) := by
        ext <;> simp <;> ring
      rw [hshift, hbase]
      exact (hτperiod (γ + c)).1
    · have hshift :
          (c.1, c.2.1 + ((n : ℕ) : ℤ),
            c.2.2 - ((Θ₂ : ℕ) : ℤ)) + γ =
          ((γ + c).1, (γ + c).2.1 + ((n : ℕ) : ℤ),
            (γ + c).2.2 - ((Θ₂ : ℕ) : ℤ)) := by
        ext <;> simp <;> ring
      rw [hshift, hbase]
      exact (hτperiod (γ + c)).2
  have hτdis := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).1.2.1
  have hτtdis : ∀ b : Cube × Fin 3,
      τt b.1 ≠ τt (b.1 + TiltedIsing.unitVec b.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σt b := by
    intro b
    have hsource := hτdis (b.1 + γ, b.2)
    have hcoord : (b.1 + TiltedIsing.unitVec b.2) + γ =
        (b.1 + γ) + TiltedIsing.unitVec b.2 := by abel
    simpa [τt, τ, translateConfiguration, hcoord] using
      hsource.trans (hbondEquiv b).symm
  let lo : Cube := (0, 0,
    -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  have hloBottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (lo + γ) :=
    translate_bottomSlab n Θ₁ Θ₂ M γ hspace
      (TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M)
  have hloValue : τt lo = true := by
    dsimp [τt, τ]
    exact (TiltedIsing.Impl.Erasure.tree_cut_cochain n Θ₁ Θ₂ M σ).2.2.2.2.1
      (lo + γ) hloBottom
  have hspec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σt).2 τt
    ⟨hτtperiod, hτtdis, by simpa [lo, τt] using hloValue⟩
  change TiltedIsing.isingErasure n Θ₁ Θ₂ M σt = τt
  exact hspec.symm

/-- Erasure commutes with the source translation action
`σ ↦ (c ↦ σ (c - γ))` (§6.6.1 [`sec:ising-bubbles`]). -/
theorem isingErasure_translation_equivariant (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (γ : Cube)
    (hγ : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ↔
      translateConfiguration (-γ) τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.isingErasure n Θ₁ Θ₂ M
      ⟨translateConfiguration (-γ) σ.1, (hγ σ.1).mp σ.2⟩ =
        translateConfiguration (-γ) (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ) := by
  exact isingErasure_translation_equivariant_add n Θ₁ Θ₂ M σ (-γ) (by
    simpa using hγ)

private def endSpinReversalBond (b : (ℤ × ℤ × ℤ) × Fin 3) :
    (ℤ × ℤ × ℤ) × Fin 3 :=
  (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
    (b.1 + TiltedIsing.unitVec b.2), b.2)

private theorem endSpinReversalBond_invol (b : (ℤ × ℤ × ℤ) × Fin 3) :
    endSpinReversalBond (endSpinReversalBond b) = b := by
  rcases b with ⟨c, i⟩
  apply Prod.ext
  · change TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
      (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate (c + TiltedIsing.unitVec i) +
        TiltedIsing.unitVec i) = c
    have h := congrArg TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
      (TiltedIsing.Impl.Erasure.endSpinReversal_unit c i)
    simpa only [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate_invol] using h
  · rfl

private theorem endSpinReversalBond_disagreement (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) :
    TiltedIsing.Impl.Erasure.endSpinReversal σ (endSpinReversalBond b).1 ≠
      TiltedIsing.Impl.Erasure.endSpinReversal σ
        ((endSpinReversalBond b).1 + TiltedIsing.unitVec (endSpinReversalBond b).2) ↔
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) := by
  rcases b with ⟨c, i⟩
  have hstart := TiltedIsing.Impl.Erasure.endSpinReversalCoordinate_invol
    (c + TiltedIsing.unitVec i)
  have hend : TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
      (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate (c + TiltedIsing.unitVec i) +
        TiltedIsing.unitVec i) = c := by
    have h := congrArg TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
      (TiltedIsing.Impl.Erasure.endSpinReversal_unit c i)
    simpa only [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate_invol] using h
  simp only [endSpinReversalBond, Prod.fst, Prod.snd,
    TiltedIsing.Impl.Erasure.endSpinReversal, hstart, hend]
  cases σ c <;> cases σ (c + TiltedIsing.unitVec i) <;> simp

private theorem endSpinReversalBond_period_delta (b b' : (ℤ × ℤ × ℤ) × Fin 3)
    (hi : b'.2 = b.2) :
    (endSpinReversalBond b').1 - (endSpinReversalBond b).1 = -(b'.1 - b.1) := by
  rcases b with ⟨c, i⟩
  rcases b' with ⟨d, j⟩
  dsimp at hi
  subst j
  change TiltedIsing.Impl.Erasure.endSpinReversalCoordinate (d + TiltedIsing.unitVec i) -
      TiltedIsing.Impl.Erasure.endSpinReversalCoordinate (c + TiltedIsing.unitVec i) =
    -(d - c)
  apply Prod.ext
  · simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate]
    ring
  · apply Prod.ext <;> simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate] <;> ring

private theorem plaquetteAdj_endSpinReversalBond {b b' : (ℤ × ℤ × ℤ) × Fin 3}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (endSpinReversalBond b) (endSpinReversalBond b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  have hc' :
      TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
          (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) =
        TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
          (c + TiltedIsing.unitVec j + TiltedIsing.unitVec i) := by
    congr 1
    abel
  let d := TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
    (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j)
  have hneq : endSpinReversalBond b ≠ endSpinReversalBond b' := by
    intro heq
    apply hne
    have hbase := congrArg Prod.fst heq
    have hdir := congrArg Prod.snd heq
    apply Prod.ext
    · have hcoord := congrArg TiltedIsing.Impl.Erasure.endSpinReversalCoordinate hbase
      have hcancel : b.1 + TiltedIsing.unitVec b.2 = b'.1 + TiltedIsing.unitVec b'.2 := by
        simpa [endSpinReversalBond,
          TiltedIsing.Impl.Erasure.endSpinReversalCoordinate_invol] using hcoord
      have hdir' : b.2 = b'.2 := by simpa [endSpinReversalBond] using hdir
      rw [hdir'] at hcancel
      exact add_right_cancel hcancel
    · exact hdir
  refine ⟨hneq, d, i, j, hij, ?_, ?_⟩
  · rcases hb with h | h | h | h <;> subst b <;>
      fin_cases i <;> fin_cases j <;>
      simp [d, endSpinReversalBond,
        TiltedIsing.Impl.Erasure.endSpinReversalCoordinate, TiltedIsing.unitVec] <;> ring
  · rcases hb' with h | h | h | h <;> subst b' <;>
      fin_cases i <;> fin_cases j <;>
      simp [d, endSpinReversalBond,
        TiltedIsing.Impl.Erasure.endSpinReversalCoordinate, TiltedIsing.unitVec] <;> ring


private theorem erasureMiddleEdge_endSpinReversal (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M
        ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
          TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩ =
      (endSpinReversalVertexMap n Θ₁ Θ₂ σ.1
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2,
        endSpinReversalVertexMap n Θ₁ Θ₂ σ.1
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1) := by
  classical
  let σr : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
      TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩
  let loC : ℤ × ℤ × ℤ :=
    (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hiC : ℤ × ℤ × ℤ := (0, 0, (M : ℤ) + 1)
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) := Quot.mk _ loC
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) := Quot.mk _ hiC
  let loR : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂
      (TiltedIsing.Impl.Erasure.endSpinReversal σ.1)) := Quot.mk _ loC
  let hiR : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂
      (TiltedIsing.Impl.Erasure.endSpinReversal σ.1)) := Quot.mk _ hiC
  let f := endSpinReversalVertexMap n Θ₁ Θ₂ σ.1
  let φ := TiltedIsing.Impl.Erasure.endSpinReversal_phaseGraph_hom n Θ₁ Θ₂ σ.1
  let G := TiltedIsing.phaseGraph n Θ₁ Θ₂ σ.1
  have hlo : f lo = hiR := by
    change Quot.mk _ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate loC) = hiR
    apply Quot.sound
    have htop := TiltedIsing.Impl.Erasure.endSpinReversal_inTop_of_bottom n Θ₁ Θ₂ M
      (TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M)
    exact TiltedIsing.Impl.phaseTree_top n Θ₁ Θ₂ M σr.1 σr.2
      (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate loC) htop
  have hhi : f hi = loR := by
    change Quot.mk _ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate hiC) = loR
    apply Quot.sound
    have hbottom := TiltedIsing.Impl.Erasure.endSpinReversal_inBottom_of_top n Θ₁ Θ₂ M
      (TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M)
    exact TiltedIsing.Impl.phaseTree_bottom n Θ₁ Θ₂ M σr.1 σr.2
      (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate hiC) hbottom
  have htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  have htreeR := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σr.1 σr.2).2.2.1
  let p : G.Walk lo hi := Classical.choose (htree.existsUnique_path lo hi)
  have hp : p.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  have hodd := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.2.2.2.2.1 p hp
  let pR := Classical.choose (htreeR.existsUnique_path loR hiR)
  have hpR : pR.IsPath := (Classical.choose_spec (htreeR.existsUnique_path loR hiR)).1
  have hφ_apply : ∀ v, φ v = f v := by
    intro v
    rfl
  have hloφ : φ lo = hiR := (hφ_apply lo).trans hlo
  have hhiφ : φ hi = loR := (hφ_apply hi).trans hhi
  let qMap := p.map φ
  have hqMap : qMap.IsPath := by
    exact hp.map (TiltedIsing.Impl.Erasure.endSpinReversalVertexMap_injective
      n Θ₁ Θ₂ σ.1)
  let q := qMap.reverse.copy hhiφ hloφ
  have hq : q.IsPath := by
    dsimp [q]
    exact (qMap.reverse.isPath_copy hhiφ hloφ).2 hqMap.reverse
  have hqEq : q = pR := (htreeR.existsUnique_path loR hiR).unique hq hpR
  rcases hodd with ⟨k, hk⟩
  have hlow : (p.length - 1) / 2 = k := by omega
  have hhigh : (p.length + 1) / 2 = k + 1 := by omega
  have hqLow : q.getVert ((q.length - 1) / 2) =
      f (p.getVert ((p.length + 1) / 2)) := by
    change (qMap.reverse.copy hhiφ hloφ).getVert
      (((qMap.reverse.copy hhiφ hloφ).length - 1) / 2) = _
    simp only [qMap, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_reverse,
      SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_map, SimpleGraph.Walk.getVert_map]
    have hidx : p.length - k = k + 1 := by omega
    rw [hlow, hidx, hhigh]
    exact hφ_apply _
  have hqHigh : q.getVert ((q.length + 1) / 2) =
      f (p.getVert ((p.length - 1) / 2)) := by
    change (qMap.reverse.copy hhiφ hloφ).getVert
      (((qMap.reverse.copy hhiφ hloφ).length + 1) / 2) = _
    simp only [qMap, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_reverse,
      SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_map, SimpleGraph.Walk.getVert_map]
    have hidx : p.length - (k + 1) = k := by omega
    rw [hhigh, hidx, hlow]
    exact hφ_apply _
  have hleft := congrArg
    (fun r => r.getVert ((r.length - 1) / 2)) hqEq
  have hright := congrArg
    (fun r => r.getVert ((r.length + 1) / 2)) hqEq
  change (pR.getVert ((pR.length - 1) / 2), pR.getVert ((pR.length + 1) / 2)) =
    (f (p.getVert ((p.length + 1) / 2)), f (p.getVert ((p.length - 1) / 2)))
  exact Prod.ext (hleft.symm.trans hqLow) (hright.symm.trans hqHigh)

private theorem samePlaquetteComponent_endSpinReversal (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) {b b' : (ℤ × ℤ × ℤ) × Fin 3}
    (h : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂
      (TiltedIsing.Impl.Erasure.endSpinReversal σ)
      (endSpinReversalBond b) (endSpinReversalBond b') := by
  induction h with
  | refl => exact .refl
  | @tail a a' hprev hstep ih =>
      have hdis :
          TiltedIsing.Impl.Erasure.endSpinReversal σ (endSpinReversalBond a).1 ≠
            TiltedIsing.Impl.Erasure.endSpinReversal σ
              ((endSpinReversalBond a).1 + TiltedIsing.unitVec (endSpinReversalBond a).2) :=
        (endSpinReversalBond_disagreement σ a).2 hstep.1
      have hdis' := (endSpinReversalBond_disagreement σ a').2 hstep.2.1
      rcases hstep.2.2 with hadj | ⟨hdirection, hperiod⟩
      · exact Relation.ReflTransGen.tail ih ⟨hdis, hdis', Or.inl
          (plaquetteAdj_endSpinReversalBond hadj)⟩
      · have hdelta := endSpinReversalBond_period_delta a a' hdirection
        exact Relation.ReflTransGen.tail ih ⟨hdis, hdis', Or.inr
          ⟨hdirection, hdelta ▸ TiltedIsing.Impl.Erasure.inPeriodLattice_neg
            n Θ₁ Θ₂ hperiod⟩⟩

private theorem isErasureBond_endSpinReversal_forward (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b) :
    TiltedIsing.IsErasureBond n Θ₁ Θ₂ M
      ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
        TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩
      (endSpinReversalBond b) := by
  classical
  let σr : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
      TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩
  let f := endSpinReversalVertexMap n Θ₁ Θ₂ σ.1
  rcases hb with ⟨b₀, hb₀, hmid, hcomp⟩
  have hMiddle := erasureMiddleEdge_endSpinReversal n Θ₁ Θ₂ M σ
  have hstart : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1)
      (endSpinReversalBond b₀).1 =
      f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) (b₀.1 +
        TiltedIsing.unitVec b₀.2)) := by
    rfl
  have hend : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1)
      ((endSpinReversalBond b₀).1 + TiltedIsing.unitVec (endSpinReversalBond b₀).2) =
      f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) b₀.1) := by
    change Quot.mk _ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
        (b₀.1 + TiltedIsing.unitVec b₀.2) + TiltedIsing.unitVec b₀.2) = _
    rw [TiltedIsing.Impl.Erasure.endSpinReversal_unit]
    rfl
  have hend' : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1)
      ((endSpinReversalBond b₀).1 + TiltedIsing.unitVec b₀.2) =
      f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) b₀.1) := by
    simpa [endSpinReversalBond] using hend
  have hmiddleOrient :
      (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1) (endSpinReversalBond b₀).1,
        Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1)
          ((endSpinReversalBond b₀).1 + TiltedIsing.unitVec b₀.2)) =
          TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σr ∨
      (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1)
          ((endSpinReversalBond b₀).1 + TiltedIsing.unitVec b₀.2),
        Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1) (endSpinReversalBond b₀).1) =
          TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σr := by
    rcases hmid with hmid | hmid
    · left
      have hmap := congrArg
        (fun e : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) ×
            Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) => (f e.1, f e.2)) hmid
      have hswap := congrArg Prod.swap hmap
      calc
        (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1) (endSpinReversalBond b₀).1,
          Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1)
            ((endSpinReversalBond b₀).1 + TiltedIsing.unitVec b₀.2)) =
            (f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
              (b₀.1 + TiltedIsing.unitVec b₀.2)),
              f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) b₀.1)) :=
          Prod.ext hstart hend'
        _ = (f (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2,
            f (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1) := by
          simpa using hswap
        _ = TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σr := hMiddle.symm
    · right
      have hmap := congrArg
        (fun e : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) ×
            Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) => (f e.1, f e.2)) hmid
      have hswap := congrArg Prod.swap hmap
      calc
        (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1)
            ((endSpinReversalBond b₀).1 + TiltedIsing.unitVec b₀.2),
          Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σr.1) (endSpinReversalBond b₀).1) =
            (f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) b₀.1),
              f (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
                (b₀.1 + TiltedIsing.unitVec b₀.2))) :=
          Prod.ext hend' hstart
        _ = (f (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2,
            f (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1) := by
          simpa using hswap
        _ = TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σr := hMiddle.symm
  refine ⟨endSpinReversalBond b₀,
    (endSpinReversalBond_disagreement σ.1 b₀).2 hb₀, hmiddleOrient,
    samePlaquetteComponent_endSpinReversal n Θ₁ Θ₂ σ.1 hcomp⟩

private theorem isErasureBond_endSpinReversal_iff (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : (ℤ × ℤ × ℤ) × Fin 3) :
    TiltedIsing.IsErasureBond n Θ₁ Θ₂ M
        ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
          TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩
        (endSpinReversalBond b) ↔ TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b := by
  let σr : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
      TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩
  constructor
  · intro hb
    have hdouble := isErasureBond_endSpinReversal_forward n Θ₁ Θ₂ M σr
      (endSpinReversalBond b) hb
    simpa [σr, endSpinReversalBond_invol,
      TiltedIsing.Impl.Erasure.endSpinReversal_double] using hdouble
  · intro hb
    exact isErasureBond_endSpinReversal_forward n Θ₁ Θ₂ M σ b hb

private theorem endSpinReversal_periodic_of_periodic (n Θ₁ Θ₂ : ℕ+)
    (τ : ℤ × ℤ × ℤ → Bool)
    (hτ : ∀ c : ℤ × ℤ × ℤ,
      τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
      τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) :
    ∀ c : ℤ × ℤ × ℤ,
      TiltedIsing.Impl.Erasure.endSpinReversal τ
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        TiltedIsing.Impl.Erasure.endSpinReversal τ c ∧
      TiltedIsing.Impl.Erasure.endSpinReversal τ
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        TiltedIsing.Impl.Erasure.endSpinReversal τ c := by
  intro c
  constructor
  · simp only [TiltedIsing.Impl.Erasure.endSpinReversal]
    have hcoord :
        TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
            (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
          TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
            (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) := by
      ext <;> simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate] <;> ring
    let x := TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
      (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))
    have hmove : (x.1 + ((n : ℕ) : ℤ), x.2.1,
        x.2.2 - ((Θ₁ : ℕ) : ℤ)) = TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c := by
      dsimp [x]
      ext <;> simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate] <;> ring
    have heq : τ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) = τ x := by
      simpa [x, hmove] using (hτ x).1
    rw [hcoord]
    exact congrArg Bool.not heq.symm
  · simp only [TiltedIsing.Impl.Erasure.endSpinReversal]
    have hcoord :
        TiltedIsing.Impl.Erasure.endSpinReversalCoordinate
            (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
          TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
            (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) := by
      ext <;> simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate] <;> ring
    let x := TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c -
      (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))
    have hmove : (x.1, x.2.1 + ((n : ℕ) : ℤ),
        x.2.2 - ((Θ₂ : ℕ) : ℤ)) = TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c := by
      dsimp [x]
      ext <;> simp [TiltedIsing.Impl.Erasure.endSpinReversalCoordinate] <;> ring
    have heq : τ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate c) = τ x := by
      simpa [x, hmove] using (hτ x).2
    rw [hcoord]
    exact congrArg Bool.not heq.symm

private theorem isingErasure_endSpinReversal_equivariant (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.isingErasure n Θ₁ Θ₂ M
        ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
          TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩ =
      TiltedIsing.Impl.Erasure.endSpinReversal
        (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ) := by
  classical
  let σr : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
      TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩
  let τ : ℤ × ℤ × ℤ → Bool := TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
  let τr : ℤ × ℤ × ℤ → Bool := TiltedIsing.Impl.Erasure.endSpinReversal τ
  obtain ⟨b, hb, horient⟩ := erasureMiddleEdge_has_disagreement_bond n Θ₁ Θ₂ M σ
  obtain ⟨τ₀, hτ₀, _huniq⟩ :=
    TiltedIsing.Impl.Tetris.phaseTree_torus_cochain_end_constancy
      n Θ₁ Θ₂ M σ.1 σ.2 b hb
  have hτ₀Marked : ∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      τ₀ b'.1 ≠ τ₀ (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b' := by
    intro b'
    exact (hτ₀.2.1 b').trans
      (isErasureBond_iff_selectedComponent n Θ₁ Θ₂ M σ b hb horient b').symm
  have hτ₀Spec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).2 τ₀
    ⟨hτ₀.1, hτ₀Marked, hτ₀.2.2.1⟩
  have hτDis : ∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b' := by
    intro b'
    exact (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).1.2.1 b'
  have hτrDis : ∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      τr b'.1 ≠ τr (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σr b' := by
    intro b'
    have hflip := endSpinReversalBond_disagreement τ (endSpinReversalBond b')
    have hbond := (isErasureBond_endSpinReversal_iff n Θ₁ Θ₂ M σ
      (endSpinReversalBond b')).symm
    simpa [τ, τr, σr, endSpinReversalBond_invol] using hflip.trans
      ((hτDis (endSpinReversalBond b')).trans hbond)
  have hτrPeriod := endSpinReversal_periodic_of_periodic n Θ₁ Θ₂ τ
    ((TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σ).1.1)
  let lo : ℤ × ℤ × ℤ :=
    (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : ℤ × ℤ × ℤ := (0, 0, (M : ℤ) + 1)
  have hJloTop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M
      (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate lo) :=
    TiltedIsing.Impl.Erasure.endSpinReversal_inTop_of_bottom n Θ₁ Θ₂ M
      (TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M)
  have hhiTop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M hi :=
    TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M
  have hupper : TiltedIsing.isingErasure n Θ₁ Θ₂ M σ hi = false := by
    rcases tree_cut_cochain n Θ₁ Θ₂ M σ with ⟨_, _, _, hupper, _, _⟩
    exact hupper
  have hτ₀hi : τ₀ hi = false := (congrFun hτ₀Spec hi).trans hupper
  have hτ₀Jlo : τ₀ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate lo) = false :=
    (hτ₀.2.2.2.2 _ hi hJloTop hhiTop).trans hτ₀hi
  have hτJlo : τ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate lo) = false := by
    change TiltedIsing.isingErasure n Θ₁ Θ₂ M σ
      (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate lo) = false
    rw [← hτ₀Spec]
    exact hτ₀Jlo
  have hlo : τr lo = true := by
    change !(τ (TiltedIsing.Impl.Erasure.endSpinReversalCoordinate lo)) = true
    simp [hτJlo]
  have hτrSpec := (TiltedIsing.isingErasure_spec n Θ₁ Θ₂ M σr).2 τr
    ⟨hτrPeriod, hτrDis, by simpa [lo] using hlo⟩
  change TiltedIsing.isingErasure n Θ₁ Θ₂ M σr = τr
  exact hτrSpec.symm

/-- Erasure is the identity on bubble-free configurations, commutes with slab-preserving translations and
joint end/spin reversal, and is unchanged when the fixed ends are extended
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem identity_symmetries (n Θ₁ Θ₂ : ℕ+) :
    (∀ M (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M),
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ.1 →
        TiltedIsing.isingErasure n Θ₁ Θ₂ M σ = σ.1) ∧
    (∀ M (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (γ : ℤ × ℤ × ℤ)
        (hγ : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ↔
          translateConfiguration (-γ) τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M),
        TiltedIsing.isingErasure n Θ₁ Θ₂ M
            ⟨translateConfiguration (-γ) σ.1,
              (hγ σ.1).mp σ.2⟩ =
          translateConfiguration (-γ) (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ)) ∧
    (∀ M (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M),
      TiltedIsing.isingErasure n Θ₁ Θ₂ M
          ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
            TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩ =
        TiltedIsing.Impl.Erasure.endSpinReversal
          (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ)) ∧
    (∀ M M' (hMM' : M ≤ M') (σ : ℤ × ℤ × ℤ → Bool)
        (hσM : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
        (hσM' : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M'),
      TiltedIsing.isingErasure n Θ₁ Θ₂ M' ⟨σ, hσM'⟩ =
        TiltedIsing.isingErasure n Θ₁ Θ₂ M ⟨σ, hσM⟩) := by
  constructor
  · intro M σ hBubble
    exact identity_of_isBubbleFree n Θ₁ Θ₂ M σ hBubble
  constructor
  · intro M σ γ hγ
    exact isingErasure_translation_equivariant n Θ₁ Θ₂ M σ γ hγ
  constructor
  · intro M σ
    exact isingErasure_endSpinReversal_equivariant n Θ₁ Θ₂ M σ
  · intro M M' hMM' σ hσM hσM'
    exact erasure_extension_invariant n Θ₁ Θ₂ hMM' σ hσM hσM'

end TiltedIsing.Impl.Erasure

end
