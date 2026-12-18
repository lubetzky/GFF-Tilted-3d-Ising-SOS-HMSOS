-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.PhaseTreeNodes
public import TiltedIsing.Impl.Tetris.FirstExit
public import TiltedIsing.Impl.PhaseTree.Integration

/-!
# Plane phase-tree carriers

The plane phase graph in the proof of Lemma 2.9 [`lem:phase-tree`], uses full-lattice spin and
plaquette components. The graph reference is the plane SOS configuration from Lemma 2.9 [`lem:phase-tree`]. These definitions use the full carriers `ℤ³`, `ℤ³ × Fin 3`, and their component
quotients; they do not identify the plane with a torus.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- Two cubes lie in the same `∗`-connected spin phase on the plane
(Lemma 2.9 [`lem:phase-tree`]). -/
def PlaneSameSpinComponent (σ : Cube → Bool) (c c' : Cube) : Prop :=
  Relation.ReflTransGen (fun a b => σ a = σ b ∧ TiltedIsing.StarAdj a b) c c'

/-- Two disagreement plaquettes lie in the same edge-connected component on the plane
(Lemma 2.9 [`lem:phase-tree`]). -/
def PlaneSamePlaquetteComponent (σ : Cube → Bool) (b b' : Bond) : Prop :=
  Relation.ReflTransGen
    (fun a a' => σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) ∧
      σ a'.1 ≠ σ (a'.1 + TiltedIsing.unitVec a'.2) ∧ TiltedIsing.PlaquetteAdj a a') b b'

/-- The cubes where a plane configuration differs from the graph below an SOS height
(Lemma 2.9 [`lem:phase-tree`]). -/
def PlaneDiffCubes (σ : Cube → Bool) (h : Square → ℤ) : Set Cube :=
  {c | σ c ≠ sosSpin h c}

/-- The indicator of membership in a selected plane plaquette component. -/
@[expose] noncomputable def planeComponentMark (σ : Cube → Bool) (b a : Bond) : Bool := by
  classical
  exact decide (PlaneSamePlaquetteComponent σ b a)

/-- The phase graph on plane spin components, with one simple edge for each incident pair of
spin components (Lemma 2.9 [`lem:phase-tree`]). -/
def planePhaseGraph (σ : Cube → Bool) :
    SimpleGraph (Quot (PlaneSameSpinComponent σ)) :=
  SimpleGraph.fromRel fun C C' => ∃ c i,
    σ c ≠ σ (c + TiltedIsing.unitVec i) ∧
      Quot.mk _ c = C ∧ Quot.mk _ (c + TiltedIsing.unitVec i) = C'

/-- A plane configuration is a finite perturbation of the SOS graph configuration
(Lemma 2.9 [`lem:phase-tree`]). -/
def FiniteSOSPerturbation (σ : Cube → Bool) (h : Square → ℤ) : Prop :=
  (PlaneDiffCubes σ h).Finite

private theorem planeSamePlaquette_disagreement (σ : Cube → Bool) {b b' : Bond}
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (h : PlaneSamePlaquetteComponent σ b b') :
    σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) := by
  induction h with
  | refl => exact hb
  | tail _ h _ => exact h.2.1

private theorem planeSquare_disagreements_component (σ : Cube → Bool)
    (c : Cube) (i j : Fin 3) (hij : i ≠ j) {b b' : Bond}
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2))
    (hm : b = (c, i) ∨ b = (c, j) ∨ b = (c + TiltedIsing.unitVec j, i) ∨
      b = (c + TiltedIsing.unitVec i, j))
    (hm' : b' = (c, i) ∨ b' = (c, j) ∨ b' = (c + TiltedIsing.unitVec j, i) ∨
      b' = (c + TiltedIsing.unitVec i, j)) :
    PlaneSamePlaquetteComponent σ b b' := by
  by_cases heq : b = b'
  · subst b'
    exact .refl
  · exact .single ⟨hb, hb', ⟨heq, c, i, j, hij, hm, hm'⟩⟩

/-- A component mark has even parity around every elementary square, since the disagreement
bonds around that square are even and belong to one plaquette component when present
(the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem planeComponentMark_square (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (c : Cube) (i j : Fin 3) (hij : i ≠ j) :
    ((planeComponentMark σ b (c, i) ^^ planeComponentMark σ b (c, j)) ^^
      (planeComponentMark σ b (c + TiltedIsing.unitVec j, i) ^^
        planeComponentMark σ b (c + TiltedIsing.unitVec i, j))) = false := by
  classical
  let inSquare := fun a : Bond =>
    a = (c, i) ∨ a = (c, j) ∨ a = (c + TiltedIsing.unitVec j, i) ∨
      a = (c + TiltedIsing.unitVec i, j)
  by_cases hex : ∃ a, inSquare a ∧ PlaneSamePlaquetteComponent σ b a
  · obtain ⟨a, ha, hba⟩ := hex
    have hm : ∀ a', inSquare a' →
        (PlaneSamePlaquetteComponent σ b a' ↔
          σ a'.1 ≠ σ (a'.1 + TiltedIsing.unitVec a'.2)) := by
      intro a' ha'
      constructor
      · exact planeSamePlaquette_disagreement σ hb
      · intro hd
        exact hba.trans (planeSquare_disagreements_component σ c i j hij
          (planeSamePlaquette_disagreement σ hb hba) hd ha ha')
    have h₀ := hm (c, i) (Or.inl rfl)
    have h₁ := hm (c, j) (Or.inr (Or.inl rfl))
    have h₂ := hm (c + TiltedIsing.unitVec j, i)
      (Or.inr (Or.inr (Or.inl rfl)))
    have h₃ := hm (c + TiltedIsing.unitVec i, j)
      (Or.inr (Or.inr (Or.inr rfl)))
    simp only [planeComponentMark, h₀, h₁, h₂, h₃]
    have he : c + TiltedIsing.unitVec j + TiltedIsing.unitVec i =
        c + TiltedIsing.unitVec i + TiltedIsing.unitVec j := by abel
    rw [he]
    cases σ c <;> cases σ (c + TiltedIsing.unitVec i) <;>
      cases σ (c + TiltedIsing.unitVec j) <;>
      cases σ (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) <;> decide
  · have hm : ∀ a, inSquare a → ¬ PlaneSamePlaquetteComponent σ b a :=
      fun a ha h => hex ⟨a, ha, h⟩
    simp only [planeComponentMark, decide_eq_false (hm (c, i) (Or.inl rfl)),
      decide_eq_false (hm (c, j) (Or.inr (Or.inl rfl))),
      decide_eq_false (hm (c + TiltedIsing.unitVec j, i)
        (Or.inr (Or.inr (Or.inl rfl)))),
      decide_eq_false (hm (c + TiltedIsing.unitVec i, j)
        (Or.inr (Or.inr (Or.inr rfl)))), Bool.xor_false]

/-- The plane integral of the indicator of one plaquette component, normalized at a chosen cube
(the proof of Lemma 2.9 [`lem:phase-tree`]). -/
@[expose] noncomputable def planeCoverConfiguration (σ : Cube → Bool) (b : Bond)
    (c₀ c : Cube) : Bool :=
  (true ^^ TiltedIsing.Impl.staircaseIntegral
    (fun x i => planeComponentMark σ b (x, i)) c₀) ^^
      TiltedIsing.Impl.staircaseIntegral
        (fun x i => planeComponentMark σ b (x, i)) c

/-- The plane integral has value one at its normalization cube. -/
theorem planeCoverConfiguration_base (σ : Cube → Bool) (b : Bond) (c₀ : Cube) :
    planeCoverConfiguration σ b c₀ c₀ = true := by
  simp [planeCoverConfiguration]

/-- The plane integral toggles exactly at the marked bonds. -/
theorem planeCoverConfiguration_step (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) (c₀ c : Cube) (i : Fin 3) :
    planeCoverConfiguration σ b c₀ (c + TiltedIsing.unitVec i) =
      (planeCoverConfiguration σ b c₀ c ^^ planeComponentMark σ b (c, i)) := by
  unfold planeCoverConfiguration
  rw [TiltedIsing.Impl.staircaseIntegral_step _
    (fun x i j hij => planeComponentMark_square σ b hb x i j hij)]
  exact (Bool.xor_assoc _ _ _).symm

/-- The disagreement set of the plane integral is exactly the selected plaquette component. -/
theorem planeCoverConfiguration_disagreement (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) (c₀ : Cube) (a : Bond) :
    planeCoverConfiguration σ b c₀ a.1 ≠
      planeCoverConfiguration σ b c₀ (a.1 + TiltedIsing.unitVec a.2) ↔
        PlaneSamePlaquetteComponent σ b a := by
  rw [planeCoverConfiguration_step σ b hb c₀ a.1 a.2]
  cases planeCoverConfiguration σ b c₀ a.1 <;>
    simp [planeComponentMark]

private theorem planeCoverConfiguration_square_eq (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) (c₀ c : Cube)
    (i j : Fin 3) (hij : i ≠ j) {v w : Cube}
    (hv : TiltedIsing.Impl.SquareVertex c i j v)
    (hw : TiltedIsing.Impl.SquareVertex c i j w) (hs : σ v = σ w) :
    planeCoverConfiguration σ b c₀ v = planeCoverConfiguration σ b c₀ w := by
  let τ := planeCoverConfiguration σ b c₀
  let inSquare := fun a : Bond =>
    a = (c, i) ∨ a = (c, j) ∨ a = (c + TiltedIsing.unitVec j, i) ∨
      a = (c + TiltedIsing.unitVec i, j)
  have he : c + TiltedIsing.unitVec j + TiltedIsing.unitVec i =
      c + TiltedIsing.unitVec i + TiltedIsing.unitVec j := by abel
  by_cases hex : ∃ a, inSquare a ∧ PlaneSamePlaquetteComponent σ b a
  · obtain ⟨a, ha, hba⟩ := hex
    have hm : ∀ a', inSquare a' →
        (τ a'.1 ≠ τ (a'.1 + TiltedIsing.unitVec a'.2) ↔
          σ a'.1 ≠ σ (a'.1 + TiltedIsing.unitVec a'.2)) := by
      intro a' ha'
      rw [planeCoverConfiguration_disagreement σ b hb c₀ a']
      constructor
      · exact planeSamePlaquette_disagreement σ hb
      · intro hd
        exact hba.trans (planeSquare_disagreements_component σ c i j hij
          (planeSamePlaquette_disagreement σ hb hba) hd ha ha')
    let δ := fun x => τ x ^^ σ x
    have xor_eq : ∀ x y,
        (τ x ≠ τ y ↔ σ x ≠ σ y) → δ x = δ y := by
      intro x y hxy
      dsimp [δ]
      cases h₁ : τ x <;> cases h₂ : τ y <;>
        cases h₃ : σ x <;> cases h₄ : σ y <;> simp_all
    have h₁ := xor_eq c (c + TiltedIsing.unitVec i)
      (hm (c, i) (Or.inl rfl))
    have h₂ := xor_eq c (c + TiltedIsing.unitVec j)
      (hm (c, j) (Or.inr (Or.inl rfl)))
    have h₃ := xor_eq (c + TiltedIsing.unitVec i)
      (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j)
      (hm (c + TiltedIsing.unitVec i, j) (Or.inr (Or.inr (Or.inr rfl))))
    have corners : ∀ x, TiltedIsing.Impl.SquareVertex c i j x → δ c = δ x := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact h₁
      · exact h₂
      · exact h₁.trans h₃
    have hvw := (corners v hv).symm.trans (corners w hw)
    dsimp [δ] at hvw
    rw [hs] at hvw
    exact Bool.xor_left_inj.mp hvw
  · have hm : ∀ a, inSquare a → ¬ PlaneSamePlaquetteComponent σ b a :=
      fun a ha h => hex ⟨a, ha, h⟩
    have h₁ : τ c = τ (c + TiltedIsing.unitVec i) := by
      by_contra hn
      exact hm (c, i) (Or.inl rfl)
        ((planeCoverConfiguration_disagreement σ b hb c₀ (c, i)).mp hn)
    have h₂ : τ c = τ (c + TiltedIsing.unitVec j) := by
      by_contra hn
      exact hm (c, j) (Or.inr (Or.inl rfl))
        ((planeCoverConfiguration_disagreement σ b hb c₀ (c, j)).mp hn)
    have h₃ : τ (c + TiltedIsing.unitVec i) =
        τ (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) := by
      by_contra hn
      exact hm (c + TiltedIsing.unitVec i, j) (Or.inr (Or.inr (Or.inr rfl)))
        ((planeCoverConfiguration_disagreement σ b hb c₀
          (c + TiltedIsing.unitVec i, j)).mp hn)
    have corners : ∀ x, TiltedIsing.Impl.SquareVertex c i j x → τ c = τ x := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact h₁
      · exact h₂
      · exact h₁.trans h₃
    exact (corners v hv).symm.trans (corners w hw)

/-- The plane integral is constant on each spin component. -/
theorem planeCoverConfiguration_component_eq (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) (c₀ : Cube)
    {c d : Cube} (h : PlaneSameSpinComponent σ c d) :
    planeCoverConfiguration σ b c₀ c = planeCoverConfiguration σ b c₀ d := by
  induction h with
  | refl => rfl
  | @tail u v _ h ih =>
    apply ih.trans
    obtain ⟨a, i, j, hij, hu, hv⟩ := TiltedIsing.Impl.starAdj_square h.2
    exact planeCoverConfiguration_square_eq σ b hb c₀ a i j hij hu hv h.1

private theorem planeSameSpinComponent_spin (σ : Cube → Bool) {c d : Cube}
    (h : PlaneSameSpinComponent σ c d) : σ c = σ d := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.1

private theorem planeStarAdj_symm {c d : Cube} (h : TiltedIsing.StarAdj c d) :
    TiltedIsing.StarAdj d c := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨hne.symm, ?_⟩
  nlinarith [hdist]

private theorem planeSameSpin_symm {σ : Cube → Bool} {c d : Cube}
    (h : PlaneSameSpinComponent σ c d) : PlaneSameSpinComponent σ d c := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    apply Relation.ReflTransGen.head _ ih
    exact ⟨hab.1.symm, planeStarAdj_symm hab.2⟩

private theorem planeSameSpin_interval {σ : Cube → Bool} (f : ℤ → Cube)
    (a b : ℤ) (hab : a ≤ b) (s : Bool)
    (hs : ∀ k, a ≤ k → k ≤ b → σ (f k) = s)
    (hadj : ∀ k, TiltedIsing.StarAdj (f k) (f (k + 1))) :
    PlaneSameSpinComponent σ (f a) (f b) := by
  have aux : ∀ m : ℕ,
      (∀ t : ℕ, t ≤ m → σ (f (a + t)) = s) →
        PlaneSameSpinComponent σ (f a) (f (a + m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      change Relation.ReflTransGen (fun u v => σ u = σ v ∧ TiltedIsing.StarAdj u v)
        (f a) (f (a + (0 : ℤ)))
      rw [add_zero]
    | succ m ih =>
      intro hm
      have hp := ih (fun t ht => hm t (by omega))
      have he : a + ((m + 1 : ℕ) : ℤ) = (a + m) + 1 := by omega
      rw [he]
      exact hp.trans (.single ⟨(hm m (by omega)).trans
        (by simpa only [he] using (hm (m + 1) le_rfl).symm), hadj (a + m)⟩)
  have he : a + ((b - a).toNat : ℤ) = b := by omega
  rw [← he]
  apply aux
  intro t ht
  exact hs (a + t) (by omega) (by omega)

private theorem planeSameSpin_vertical (σ : Cube → Bool) (x : Square)
    (a b : ℤ) (s : Bool)
    (hs : ∀ z, min a b ≤ z → z ≤ max a b → σ (x.1, x.2, z) = s) :
    PlaneSameSpinComponent σ (x.1, x.2, a) (x.1, x.2, b) := by
  have hstep : ∀ z, TiltedIsing.StarAdj (x.1, x.2, z) (x.1, x.2, z + 1) := by
    intro z
    norm_num [TiltedIsing.StarAdj]
  by_cases hab : a ≤ b
  · exact planeSameSpin_interval (fun z => (x.1, x.2, z)) a b hab s
      (fun z hza hzb => hs z (by omega) (by omega)) hstep
  · have hba : b ≤ a := le_of_not_ge hab
    exact planeSameSpin_symm (planeSameSpin_interval (fun z => (x.1, x.2, z)) b a hba s
      (fun z hzb hza => hs z (by omega) (by omega)) hstep)

private theorem starAdj_of_squareStar_sameHeight {x y : Square} (z : ℤ)
    (hxy : SqStarAdj x y) :
    TiltedIsing.StarAdj (x.1, x.2, z) (y.1, y.2, z) := by
  have hxN : Int.natAbs (x.1 - y.1) ≤ 1 := by
    have h := le_max_left (Int.natAbs (x.1 - y.1)) (Int.natAbs (x.2 - y.2))
    rw [hxy.2] at h
    omega
  have hyN : Int.natAbs (x.2 - y.2) ≤ 1 := by
    have h := le_max_right (Int.natAbs (x.1 - y.1)) (Int.natAbs (x.2 - y.2))
    rw [hxy.2] at h
    omega
  have hxZ : ((x.1 - y.1).natAbs : ℤ) ≤ 1 := by exact_mod_cast hxN
  have hyZ : ((x.2 - y.2).natAbs : ℤ) ≤ 1 := by exact_mod_cast hyN
  have hxBound : -1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ 1 := by
    by_cases h : 0 ≤ x.1 - y.1
    · rw [Int.natAbs_of_nonneg h] at hxZ
      omega
    · have hn : 0 ≤ -(x.1 - y.1) := by omega
      rw [show x.1 - y.1 = -(-(x.1 - y.1)) by omega, Int.natAbs_neg,
        Int.natAbs_of_nonneg hn] at hxZ
      omega
  have hyBound : -1 ≤ x.2 - y.2 ∧ x.2 - y.2 ≤ 1 := by
    by_cases h : 0 ≤ x.2 - y.2
    · rw [Int.natAbs_of_nonneg h] at hyZ
      omega
    · have hn : 0 ≤ -(x.2 - y.2) := by omega
      rw [show x.2 - y.2 = -(-(x.2 - y.2)) by omega, Int.natAbs_neg,
        Int.natAbs_of_nonneg hn] at hyZ
      omega
  refine ⟨?_, ?_⟩
  · intro he
    apply hxy.1
    have hfirst : x.1 = y.1 := congrArg (fun c : Cube => c.1) he
    have hsecond : x.2 = y.2 := congrArg (fun c : Cube => c.2.1) he
    exact Prod.ext hfirst hsecond
  · dsimp [TiltedIsing.StarAdj]
    nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2), hxBound.1,
      hxBound.2, hyBound.1, hyBound.2]

private def planeSOSCanonical (h : Square → ℤ) (s : Bool) (x : Square) : Cube :=
  (x.1, x.2, if s then h x - 1 else h x)

private theorem planeSOSCanonical_spin (h : Square → ℤ) (s : Bool) (x : Square) :
    sosSpin h (planeSOSCanonical h s x) = s := by
  cases s <;> simp [planeSOSCanonical, sosSpin]

private theorem planeSOSCanonical_adjacent (h : Square → ℤ) {x y : Square}
    (hxy : SqStarAdj x y) (s : Bool) :
    PlaneSameSpinComponent (sosSpin h) (planeSOSCanonical h s x)
      (planeSOSCanonical h s y) := by
  cases s
  · let z := max (h x) (h y)
    have hxz : h x ≤ z := le_max_left _ _
    have hyz : h y ≤ z := le_max_right _ _
    have hleft := planeSameSpin_vertical (sosSpin h) x (h x) z false
      (fun w _ _ => by simp [sosSpin]; omega)
    have hright := planeSameSpin_vertical (sosSpin h) y z (h y) false
      (fun w _ _ => by simp [sosSpin]; omega)
    have hmidspin : sosSpin h (x.1, x.2, z) = sosSpin h (y.1, y.2, z) := by
      simp [sosSpin, not_lt_of_ge hxz, not_lt_of_ge hyz]
    have hmid : PlaneSameSpinComponent (sosSpin h) (x.1, x.2, z) (y.1, y.2, z) :=
      .single ⟨hmidspin, starAdj_of_squareStar_sameHeight z hxy⟩
    change PlaneSameSpinComponent (sosSpin h) (x.1, x.2, h x) (y.1, y.2, h y)
    exact hleft.trans (hmid.trans hright)
  · let z := min (h x) (h y) - 1
    have hxz : z < h x := by dsimp [z]; omega
    have hyz : z < h y := by dsimp [z]; omega
    have hleft := planeSameSpin_vertical (sosSpin h) x (h x - 1) z true
      (fun w _ _ => by simp [sosSpin]; omega)
    have hright := planeSameSpin_vertical (sosSpin h) y z (h y - 1) true
      (fun w _ _ => by simp [sosSpin]; omega)
    have hmidspin : sosSpin h (x.1, x.2, z) = sosSpin h (y.1, y.2, z) := by
      simp [sosSpin, hxz, hyz]
    have hmid : PlaneSameSpinComponent (sosSpin h) (x.1, x.2, z) (y.1, y.2, z) :=
      .single ⟨hmidspin, starAdj_of_squareStar_sameHeight z hxy⟩
    change PlaneSameSpinComponent (sosSpin h) (x.1, x.2, h x - 1) (y.1, y.2, h y - 1)
    exact hleft.trans (hmid.trans hright)

private theorem planeSquare_reachable (x y : Square) :
    TiltedIsing.Impl.Tetris.sqStarGraph.Reachable x y := by
  by_cases hxy : x = y
  · subst y
    exact .rfl
  · have hd : TiltedIsing.Impl.Tetris.sqStarGraph.dist x y ≠ 0 := by
      change TiltedIsing.Impl.Tetris.sqStarDist x y ≠ 0
      rw [TiltedIsing.Impl.Tetris.sqStarDist_eq_supDist]
      by_contra hz
      have hx : Int.natAbs (x.1 - y.1) = 0 := by omega
      have hy : Int.natAbs (x.2 - y.2) = 0 := by omega
      have hxf : x.1 = y.1 := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hx)
      have hyf : x.2 = y.2 := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hy)
      exact hxy (Prod.ext hxf hyf)
    exact SimpleGraph.Reachable.of_dist_ne_zero hd

private def planeCubeBox (c : Cube) : Finset Cube :=
  (Finset.Icc (c.1 - 1) (c.1 + 1)).product
    ((Finset.Icc (c.2.1 - 1) (c.2.1 + 1)).product
      (Finset.Icc (c.2.2 - 1) (c.2.2 + 1)))

private theorem planeStarAdj_mem_cubeBox {c d : Cube}
    (h : TiltedIsing.StarAdj c d) : c ∈ planeCubeBox d := by
  have hx : -1 ≤ c.1 - d.1 ∧ c.1 - d.1 ≤ 1 := by
    have hsq : (c.1 - d.1) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (c.2.1 - d.2.1), sq_nonneg (c.2.2 - d.2.2), h.2]
    have hlo : -2 < c.1 - d.1 := by nlinarith
    have hhi : c.1 - d.1 < 2 := by nlinarith
    omega
  have hy : -1 ≤ c.2.1 - d.2.1 ∧ c.2.1 - d.2.1 ≤ 1 := by
    have hsq : (c.2.1 - d.2.1) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (c.1 - d.1), sq_nonneg (c.2.2 - d.2.2), h.2]
    have hlo : -2 < c.2.1 - d.2.1 := by nlinarith
    have hhi : c.2.1 - d.2.1 < 2 := by nlinarith
    omega
  have hz : -1 ≤ c.2.2 - d.2.2 ∧ c.2.2 - d.2.2 ≤ 1 := by
    have hsq : (c.2.2 - d.2.2) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (c.1 - d.1), sq_nonneg (c.2.1 - d.2.1), h.2]
    have hlo : -2 < c.2.2 - d.2.2 := by nlinarith
    have hhi : c.2.2 - d.2.2 < 2 := by nlinarith
    omega
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private noncomputable def planePerturbationCarrier (σ : Cube → Bool) (h : Square → ℤ)
    (hpert : FiniteSOSPerturbation σ h) : Finset Cube := by
  classical
  have hf : (PlaneDiffCubes σ h).Finite := hpert
  letI : Fintype {c : Cube // c ∈ PlaneDiffCubes σ h} := hf.fintype
  let S := hf.toFinset
  exact (S ∪ S.biUnion planeCubeBox) ∪
    {planeSOSCanonical h true (0, 0), planeSOSCanonical h false (0, 0)}

private def PlanePathWithin (R : Cube → Cube → Prop) (D : Cube → Prop) (a b : Cube) : Prop :=
  Relation.ReflTransGen (fun x y => ¬ D x ∧ ¬ D y ∧ R x y) a b

private theorem planeSplitPathAtDiff {R : Cube → Cube → Prop} {D : Cube → Prop}
    {a b : Cube} (ha : ¬ D a) (p : Relation.ReflTransGen R a b) :
    (PlanePathWithin R D a b ∧ ¬ D b) ∨
      ∃ q y, PlanePathWithin R D a q ∧ ¬ D q ∧ R q y ∧ D y := by
  induction p with
  | refl => exact Or.inl ⟨.refl, ha⟩
  | @tail x y p hxy ih =>
    rcases ih with ⟨hp, hx⟩ | ⟨q, z, hp, hq, hqz, hz⟩
    · by_cases hy : D y
      · exact Or.inr ⟨x, y, hp, hx, hxy, hy⟩
      · exact Or.inl ⟨Relation.ReflTransGen.tail hp ⟨hx, hy, hxy⟩, hy⟩
    · exact Or.inr ⟨q, z, hp, hq, hqz, hz⟩

private theorem planePathWithin_toComponent {σ : Cube → Bool} {h : Square → ℤ}
    {a b : Cube} (p : PlanePathWithin
      (fun x y => sosSpin h x = sosSpin h y ∧ TiltedIsing.StarAdj x y)
      (fun c => c ∈ PlaneDiffCubes σ h) a b) :
    PlaneSameSpinComponent σ a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih =>
    have hx : σ x = sosSpin h x := by
      by_contra hn
      exact hxy.1 hn
    have hy : σ y = sosSpin h y := by
      by_contra hn
      exact hxy.2.1 hn
    exact Relation.ReflTransGen.tail ih ⟨hx.trans (hxy.2.2.1.trans hy.symm), hxy.2.2.2⟩

private theorem planeSOSCanonical_path (h : Square → ℤ) (s : Bool) {x y : Square}
    (p : TiltedIsing.Impl.Tetris.sqStarGraph.Walk x y) :
    PlaneSameSpinComponent (sosSpin h) (planeSOSCanonical h s x)
      (planeSOSCanonical h s y) := by
  induction p with
  | nil => exact .refl
  | @cons x y z hxy p ih =>
    exact (planeSOSCanonical_adjacent h hxy s).trans ih

/-- Each phase of an SOS graph is one `∗`-connected spin component. -/
private theorem sosSpin_sameSign_component (h : Square → ℤ) {c d : Cube} {s : Bool}
    (hc : sosSpin h c = s) (hd : sosSpin h d = s) :
    PlaneSameSpinComponent (sosSpin h) c d := by
  let x : Square := (c.1, c.2.1)
  let y : Square := (d.1, d.2.1)
  have hcVert : PlaneSameSpinComponent (sosSpin h) c (planeSOSCanonical h s x) := by
    cases s with
    | false =>
      have hcle : h x ≤ c.2.2 := by
        have hnot : ¬ c.2.2 < h x := by simpa [sosSpin, x] using hc
        omega
      have hp := planeSameSpin_vertical (sosSpin h) x c.2.2 (h x) false (by
        intro z hz _
        have hzmin : min c.2.2 (h x) = h x := min_eq_right hcle
        rw [hzmin] at hz
        simp [sosSpin, not_lt_of_ge hz])
      simpa [x, planeSOSCanonical] using hp
    | true =>
      have hclt : c.2.2 < h x := by simpa [sosSpin, x] using hc
      have hp := planeSameSpin_vertical (sosSpin h) x c.2.2 (h x - 1) true (by
        intro z _ hz
        have hzmax : max c.2.2 (h x - 1) = h x - 1 := by omega
        rw [hzmax] at hz
        have hzt : z < h x := by omega
        simp [sosSpin, hzt])
      simpa [x, planeSOSCanonical] using hp
  have hdVert : PlaneSameSpinComponent (sosSpin h) d (planeSOSCanonical h s y) := by
    cases s with
    | false =>
      have hdle : h y ≤ d.2.2 := by
        have hnot : ¬ d.2.2 < h y := by simpa [sosSpin, y] using hd
        omega
      have hp := planeSameSpin_vertical (sosSpin h) y d.2.2 (h y) false (by
        intro z hz _
        have hzmin : min d.2.2 (h y) = h y := min_eq_right hdle
        rw [hzmin] at hz
        simp [sosSpin, not_lt_of_ge hz])
      simpa [y, planeSOSCanonical] using hp
    | true =>
      have hdlt : d.2.2 < h y := by simpa [sosSpin, y] using hd
      have hp := planeSameSpin_vertical (sosSpin h) y d.2.2 (h y - 1) true (by
        intro z _ hz
        have hzmax : max d.2.2 (h y - 1) = h y - 1 := by omega
        rw [hzmax] at hz
        have hzt : z < h y := by omega
        simp [sosSpin, hzt])
      simpa [y, planeSOSCanonical] using hp
  have hxy := planeSquare_reachable x y
  obtain ⟨p⟩ := hxy
  have hcanon := planeSOSCanonical_path h s p
  exact hcVert.trans (hcanon.trans (planeSameSpin_symm hdVert))

private theorem planeComponent_has_carrier_representative (h : Square → ℤ) (σ : Cube → Bool)
    (hpert : FiniteSOSPerturbation σ h) (c : Cube) :
    ∃ d, d ∈ planePerturbationCarrier σ h hpert ∧ PlaneSameSpinComponent σ c d := by
  classical
  have hf : (PlaneDiffCubes σ h).Finite := hpert
  letI : Fintype {c : Cube // c ∈ PlaneDiffCubes σ h} := hf.fintype
  let s := σ c
  let a := planeSOSCanonical h s (0, 0)
  by_cases hc : c ∈ PlaneDiffCubes σ h
  · have hS : c ∈ hf.toFinset := Set.mem_toFinset.mpr hc
    exact ⟨c, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hS))), .refl⟩
  · have hclean : σ c = sosSpin h c := by
      by_contra hn
      exact hc hn
    have hpath := sosSpin_sameSign_component h
      (c := c) (d := a) (s := s)
      (by dsimp [s]; rw [hclean])
      (by dsimp [a]; exact planeSOSCanonical_spin h s (0, 0))
    have hp := planeSplitPathAtDiff (R := fun x y => sosSpin h x = sosSpin h y ∧
      TiltedIsing.StarAdj x y) (D := fun x => x ∈ PlaneDiffCubes σ h) (a := c) hc
      hpath
    rcases hp with ⟨p, _haClean⟩ | ⟨q, y, p, _hqClean, hqy, hyDiff⟩
    · refine ⟨a, ?_, ?_⟩
      · change a ∈ (planePerturbationCarrier σ h hpert)
        dsimp [planePerturbationCarrier]
        apply Finset.mem_union.mpr
        right
        change planeSOSCanonical h s (0, 0) ∈
          {planeSOSCanonical h true (0, 0), planeSOSCanonical h false (0, 0)}
        cases s <;> simp
      · exact planePathWithin_toComponent p
    · have hqComp := planePathWithin_toComponent p
      have hneighbor : q ∈ planeCubeBox y := planeStarAdj_mem_cubeBox hqy.2
      have hyS : y ∈ hf.toFinset := Set.mem_toFinset.mpr hyDiff
      refine ⟨q, ?_, hqComp⟩
      change q ∈ (hf.toFinset ∪ hf.toFinset.biUnion planeCubeBox) ∪
        {planeSOSCanonical h true (0, 0), planeSOSCanonical h false (0, 0)}
      exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_union.mpr <| Or.inr <|
        Finset.mem_biUnion.mpr ⟨y, hyS, hneighbor⟩

private theorem planePhaseGraph_finite_of_finitePerturbation (h : Square → ℤ) (σ : Cube → Bool)
    (hpert : FiniteSOSPerturbation σ h) : Finite (Quot (PlaneSameSpinComponent σ)) := by
  classical
  let S := planePerturbationCarrier σ h hpert
  have hS : (S : Set Cube).Finite := S.finite_toSet
  letI : Fintype {c : Cube // c ∈ S} := hS.fintype
  apply Finite.of_surjective (fun c : {c : Cube // c ∈ S} => Quot.mk _ c.1)
  intro C
  induction C using Quot.inductionOn with
  | h c =>
    obtain ⟨d, hd, hcd⟩ := planeComponent_has_carrier_representative h σ hpert c
    exact ⟨⟨d, hd⟩, Quot.sound (planeSameSpin_symm hcd)⟩

private def planeComponentSpin (σ : Cube → Bool) :
    Quot (PlaneSameSpinComponent σ) → Bool :=
  Quot.lift σ (fun _ _ h => planeSameSpinComponent_spin σ h)

private theorem planeSameSpin_square (σ : Cube → Bool) (c : Cube) (i j : Fin 3)
    (hij : i ≠ j) {v w : Cube}
    (hv : TiltedIsing.Impl.SquareVertex c i j v)
    (hw : TiltedIsing.Impl.SquareVertex c i j w) (hs : σ v = σ w) :
    PlaneSameSpinComponent σ v w := by
  by_cases he : v = w
  · subst w
    exact .refl
  · exact .single ⟨hs, ⟨he, TiltedIsing.Impl.squareVertex_dist c i j hij hv hw⟩⟩

/-- The endpoint of a disagreement bond with the requested spin. -/
private def planeSpinEndpoint (σ : Cube → Bool) (b : Bond) (s : Bool) : Cube :=
  if σ b.1 = s then b.1 else b.1 + TiltedIsing.unitVec b.2

private theorem planeSpinEndpoint_spin (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) (s : Bool) :
    σ (planeSpinEndpoint σ b s) = s := by
  unfold planeSpinEndpoint
  by_cases hs : σ b.1 = s
  · simp [hs]
  · have he : σ (b.1 + TiltedIsing.unitVec b.2) = s := by
      cases h₀ : σ b.1 <;> cases h₁ : σ (b.1 + TiltedIsing.unitVec b.2) <;>
        cases s <;> simp_all
    simp [hs, he]

private theorem planeSpinEndpoint_square (σ : Cube → Bool) (b : Bond) (s : Bool)
    (c : Cube) (i j : Fin 3)
    (hb : TiltedIsing.Impl.SquareVertex c i j b.1 ∧
      TiltedIsing.Impl.SquareVertex c i j (b.1 + TiltedIsing.unitVec b.2)) :
    TiltedIsing.Impl.SquareVertex c i j (planeSpinEndpoint σ b s) := by
  unfold planeSpinEndpoint
  split
  · exact hb.1
  · exact hb.2

private theorem planeSpinEndpoint_adj (σ : Cube → Bool) (b b' : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2))
    (h : TiltedIsing.PlaquetteAdj b b') (s : Bool) :
    PlaneSameSpinComponent σ (planeSpinEndpoint σ b s) (planeSpinEndpoint σ b' s) := by
  obtain ⟨_, c, i, j, hij, hbi, hb'i⟩ := h
  exact planeSameSpin_square σ c i j hij
    (planeSpinEndpoint_square σ b s c i j
      (TiltedIsing.Impl.squareBond_endpoints c i j hbi))
    (planeSpinEndpoint_square σ b' s c i j
      (TiltedIsing.Impl.squareBond_endpoints c i j hb'i))
    ((planeSpinEndpoint_spin σ b hb s).trans
      (planeSpinEndpoint_spin σ b' hb' s).symm)

/-- A plaquette-component chain preserves each sign's incident spin component. -/
private theorem planeSpinEndpoint_component (σ : Cube → Bool) {b b' : Bond}
    (h : PlaneSamePlaquetteComponent σ b b') (s : Bool) :
    PlaneSameSpinComponent σ (planeSpinEndpoint σ b s) (planeSpinEndpoint σ b' s) := by
  induction h with
  | refl => exact .refl
  | @tail b' b'' _ h ih =>
    exact ih.trans (planeSpinEndpoint_adj σ b' b'' h.1 h.2.1 h.2.2 s)

/-- The reference square lattice is connected by `∗`-steps. -/
private theorem planeSquare_path (x y : Square) : Relation.ReflTransGen SqStarAdj x y := by
  obtain ⟨p⟩ := planeSquare_reachable x y
  induction p with
  | nil => exact .refl
  | @cons a b c hab p ih => exact Relation.ReflTransGen.head hab ih

private theorem planeOccupiedTail_vertical (σ : Cube → Bool) (c : Cube) (x : Square) (L : ℤ)
    (hcx : c.1 = x.1) (hcy : c.2.1 = x.2) (hcz : c.2.2 < L)
    (htail : ∀ z < L, σ (x.1, x.2, z) = true) (z : ℤ) (hz : z < L) :
    PlaneSameSpinComponent σ c (x.1, x.2, z) := by
  have hp := planeSameSpin_vertical σ x c.2.2 z true (by
    intro w hw₁ hw₂
    exact htail w (by omega))
  have he : c = (x.1, x.2, c.2.2) := by
    ext <;> simp [hcx, hcy]
  rw [he]
  exact hp

private theorem planeVacantTail_vertical (σ : Cube → Bool) (c : Cube) (x : Square) (R : ℤ)
    (hcx : c.1 = x.1) (hcy : c.2.1 = x.2) (hcz : R ≤ c.2.2)
    (htail : ∀ z ≥ R, σ (x.1, x.2, z) = false) (z : ℤ) (hz : R ≤ z) :
    PlaneSameSpinComponent σ c (x.1, x.2, z) := by
  have hp := planeSameSpin_vertical σ x c.2.2 z false (by
    intro w hw₁ hw₂
    exact htail w (by omega))
  have he : c = (x.1, x.2, c.2.2) := by
    ext <;> simp [hcx, hcy]
  rw [he]
  exact hp

private theorem planeOccupiedTails_sameColumn (σ : Cube → Bool) {c d : Cube}
    (hc : InOccupiedLowerTail σ c) (hd : InOccupiedLowerTail σ d)
    (hcol : squareOfCube c = squareOfCube d) :
    PlaneSameSpinComponent σ c d := by
  rcases hc with ⟨x, Lx, hcx, hcy, hcz, htail⟩
  rcases hd with ⟨y, Ly, hdx, hdy, hdz, hdtail⟩
  have hxy : x = y := by
    apply Prod.ext
    · exact hcx.symm.trans ((congrArg Prod.fst hcol).trans hdx)
    · exact hcy.symm.trans ((congrArg Prod.snd hcol).trans hdy)
  subst y
  let z := min Lx Ly - 1
  have hz₁ : z < Lx := by dsimp [z]; omega
  have hz₂ : z < Ly := by dsimp [z]; omega
  have hcv := planeOccupiedTail_vertical σ c x Lx hcx hcy hcz htail z hz₁
  have hdv := planeOccupiedTail_vertical σ d x Ly hdx hdy hdz hdtail z hz₂
  exact hcv.trans (planeSameSpin_symm hdv)

private theorem planeVacantTails_sameColumn (σ : Cube → Bool) {c d : Cube}
    (hc : InVacantUpperTail σ c) (hd : InVacantUpperTail σ d)
    (hcol : squareOfCube c = squareOfCube d) :
    PlaneSameSpinComponent σ c d := by
  rcases hc with ⟨x, Rx, hcx, hcy, hcz, htail⟩
  rcases hd with ⟨y, Ry, hdx, hdy, hdz, hdtail⟩
  have hxy : x = y := by
    apply Prod.ext
    · exact hcx.symm.trans ((congrArg Prod.fst hcol).trans hdx)
    · exact hcy.symm.trans ((congrArg Prod.snd hcol).trans hdy)
  subst y
  let z := max Rx Ry + 1
  have hz₁ : Rx ≤ z := by dsimp [z]; omega
  have hz₂ : Ry ≤ z := by dsimp [z]; omega
  have hcv := planeVacantTail_vertical σ c x Rx hcx hcy hcz htail z hz₁
  have hdv := planeVacantTail_vertical σ d x Ry hdx hdy hdz hdtail z hz₂
  exact hcv.trans (planeSameSpin_symm hdv)

private theorem planeOccupiedTails_adjacent (σ : Cube → Bool) {c d : Cube}
    (hc : InOccupiedLowerTail σ c) (hd : InOccupiedLowerTail σ d)
    (hxy : SqStarAdj (squareOfCube c) (squareOfCube d)) :
    PlaneSameSpinComponent σ c d := by
  rcases hc with ⟨x, Lx, hcx, hcy, hcz, htail⟩
  rcases hd with ⟨y, Ly, hdx, hdy, hdz, hdtail⟩
  have hxy' : SqStarAdj x y := by simpa [hcx, hcy, hdx, hdy, squareOfCube] using hxy
  let z := min Lx Ly - 1
  have hz₁ : z < Lx := by dsimp [z]; omega
  have hz₂ : z < Ly := by dsimp [z]; omega
  have hcv := planeOccupiedTail_vertical σ c x Lx hcx hcy hcz htail z hz₁
  have hdv := planeOccupiedTail_vertical σ d y Ly hdx hdy hdz hdtail z hz₂
  have hmid : PlaneSameSpinComponent σ (x.1, x.2, z) (y.1, y.2, z) :=
    .single ⟨(htail z hz₁).trans (hdtail z hz₂).symm,
      starAdj_of_squareStar_sameHeight z hxy'⟩
  exact hcv.trans (hmid.trans (planeSameSpin_symm hdv))

private theorem planeVacantTails_adjacent (σ : Cube → Bool) {c d : Cube}
    (hc : InVacantUpperTail σ c) (hd : InVacantUpperTail σ d)
    (hxy : SqStarAdj (squareOfCube c) (squareOfCube d)) :
    PlaneSameSpinComponent σ c d := by
  rcases hc with ⟨x, Rx, hcx, hcy, hcz, htail⟩
  rcases hd with ⟨y, Ry, hdx, hdy, hdz, hdtail⟩
  have hxy' : SqStarAdj x y := by simpa [hcx, hcy, hdx, hdy, squareOfCube] using hxy
  let z := max Rx Ry + 1
  have hz₁ : Rx ≤ z := by dsimp [z]; omega
  have hz₂ : Ry ≤ z := by dsimp [z]; omega
  have hcv := planeVacantTail_vertical σ c x Rx hcx hcy hcz htail z hz₁
  have hdv := planeVacantTail_vertical σ d y Ry hdx hdy hdz hdtail z hz₂
  have hmid : PlaneSameSpinComponent σ (x.1, x.2, z) (y.1, y.2, z) :=
    .single ⟨(htail z hz₁).trans (hdtail z hz₂).symm,
      starAdj_of_squareStar_sameHeight z hxy'⟩
  exact hcv.trans (hmid.trans (planeSameSpin_symm hdv))

private theorem planeOccupiedTails_connected (σ : Cube → Bool)
    (hEnds : HasVerticalEnds σ) {x y : Square}
    (p : Relation.ReflTransGen SqStarAdj x y) {c d : Cube}
    (hc : InOccupiedLowerTail σ c) (hd : InOccupiedLowerTail σ d)
    (hcx : squareOfCube c = x) (hdy : squareOfCube d = y) :
    PlaneSameSpinComponent σ c d := by
  induction p generalizing c d with
  | refl => exact planeOccupiedTails_sameColumn σ hc hd (hcx.trans hdy.symm)
  | @tail y z p hyz ih =>
    obtain ⟨L, hL⟩ := (hEnds y).1
    let e : Cube := (y.1, y.2, L - 1)
    have hecol : squareOfCube e = y := rfl
    have hetail : InOccupiedLowerTail σ e := by
      refine ⟨y, L, rfl, rfl, by dsimp [e]; omega, ?_⟩
      intro w hw
      exact hL w hw
    have hleft := ih hc hetail hcx hecol
    have hright := planeOccupiedTails_adjacent σ hetail hd (by rw [hecol, hdy]; exact hyz)
    exact hleft.trans hright

private theorem planeVacantTails_connected (σ : Cube → Bool)
    (hEnds : HasVerticalEnds σ) {x y : Square}
    (p : Relation.ReflTransGen SqStarAdj x y) {c d : Cube}
    (hc : InVacantUpperTail σ c) (hd : InVacantUpperTail σ d)
    (hcx : squareOfCube c = x) (hdy : squareOfCube d = y) :
    PlaneSameSpinComponent σ c d := by
  induction p generalizing c d with
  | refl => exact planeVacantTails_sameColumn σ hc hd (hcx.trans hdy.symm)
  | @tail y z p hyz ih =>
    obtain ⟨R, hR⟩ := (hEnds y).2
    let e : Cube := (y.1, y.2, R)
    have hecol : squareOfCube e = y := rfl
    have hetail : InVacantUpperTail σ e := by
      refine ⟨y, R, rfl, rfl, by rfl, ?_⟩
      intro w hw
      exact hR w hw
    have hleft := ih hc hetail hcx hecol
    have hright := planeVacantTails_adjacent σ hetail hd (by rw [hecol, hdy]; exact hyz)
    exact hleft.trans hright

private theorem planeOccupiedPath_component (σ : Cube → Bool) {c d : Cube}
    (p : OccupiedPath σ c d) : PlaneSameSpinComponent σ c d := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
    exact Relation.ReflTransGen.tail ih ⟨hab.1.trans hab.2.1.symm, hab.2.2⟩

private theorem planeVacantPath_component (σ : Cube → Bool) {c d : Cube}
    (p : VacantPath σ c d) : PlaneSameSpinComponent σ c d := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
    exact Relation.ReflTransGen.tail ih ⟨hab.1.trans hab.2.1.symm, hab.2.2⟩

/-- Under the plane no-bubble condition every pair of cubes with the same spin belongs to one
spin component; all vertical tails connect through the connected square lattice
(the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem planeNoBubble_sameSpinComponent (σ : Cube → Bool) (hNB : PlaneNoBubble σ)
    {c d : Cube} (hcd : σ c = σ d) : PlaneSameSpinComponent σ c d := by
  by_cases hc : σ c = true
  · have hd : σ d = true := by rw [← hcd]; exact hc
    obtain ⟨c₀, pc, htc⟩ := hNB.2.1 c hc
    obtain ⟨d₀, pd, htd⟩ := hNB.2.1 d hd
    have htcWitness := htc
    have htdWitness := htd
    rcases htcWitness with ⟨xc, Lc, hcx, hcy, hcz, _⟩
    rcases htdWitness with ⟨xd, Ld, hdx, hdy, hdz, _⟩
    have hcx' : squareOfCube c₀ = xc := by simp [squareOfCube, hcx, hcy]
    have hdy' : squareOfCube d₀ = xd := by simp [squareOfCube, hdx, hdy]
    have htails := planeOccupiedTails_connected σ hNB.1 (planeSquare_path xc xd)
      htc htd hcx' hdy'
    exact (planeOccupiedPath_component σ pc).trans
      (htails.trans (planeSameSpin_symm (planeOccupiedPath_component σ pd)))
  · have hc' : σ c = false := Bool.eq_false_of_not_eq_true hc
    have hd : σ d = false := by rw [← hcd]; exact hc'
    obtain ⟨c₀, pc, htc⟩ := hNB.2.2 c hc'
    obtain ⟨d₀, pd, htd⟩ := hNB.2.2 d hd
    have htcWitness := htc
    have htdWitness := htd
    rcases htcWitness with ⟨xc, Rc, hcx, hcy, hcz, _⟩
    rcases htdWitness with ⟨xd, Rd, hdx, hdy, hdz, _⟩
    have hcx' : squareOfCube c₀ = xc := by simp [squareOfCube, hcx, hcy]
    have hdy' : squareOfCube d₀ = xd := by simp [squareOfCube, hdx, hdy]
    have htails := planeVacantTails_connected σ hNB.1 (planeSquare_path xc xd)
      htc htd hcx' hdy'
    exact (planeVacantPath_component σ pc).trans
      (htails.trans (planeSameSpin_symm (planeVacantPath_component σ pd)))

private theorem planeBool_other_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem planePhaseTree_incidence (σ : Cube → Bool) {b b' : Bond}
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2))
    (h : PlaneSamePlaquetteComponent σ b b') :
    (σ b.1 = σ b'.1 →
      PlaneSameSpinComponent σ b.1 b'.1 ∧
        PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2)
          (b'.1 + TiltedIsing.unitVec b'.2)) ∧
    (σ b.1 ≠ σ b'.1 →
      PlaneSameSpinComponent σ b.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
        PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2) b'.1) := by
  have ht := planeSpinEndpoint_component σ h true
  have hf := planeSpinEndpoint_component σ h false
  cases h₀ : σ b.1 <;> cases h₁ : σ (b.1 + TiltedIsing.unitVec b.2) <;>
    cases h₂ : σ b'.1 <;> cases h₃ : σ (b'.1 + TiltedIsing.unitVec b'.2) <;>
    simp_all [planeSpinEndpoint]

private noncomputable def planeComponentConfiguration (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) :
    Quot (PlaneSameSpinComponent σ) → Bool :=
  Quot.lift (planeCoverConfiguration σ b b.1)
    (fun _ _ h => planeCoverConfiguration_component_eq σ b hb b.1 h)

/-- Every edge where the component label changes is the selected plaquette edge. -/
private theorem planeComponentConfiguration_edge (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    {C D : Quot (PlaneSameSpinComponent σ)}
    (h : (planePhaseGraph σ).Adj C D)
    (hd : planeComponentConfiguration σ b hb C ≠ planeComponentConfiguration σ b hb D) :
    Sym2.mk C D = Sym2.mk (Quot.mk _ b.1) (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) := by
  have aux : ∀ c i, σ c ≠ σ (c + TiltedIsing.unitVec i) →
      planeComponentConfiguration σ b hb (Quot.mk (PlaneSameSpinComponent σ) c) ≠
        planeComponentConfiguration σ b hb
          (Quot.mk (PlaneSameSpinComponent σ) (c + TiltedIsing.unitVec i)) →
      Sym2.mk (Quot.mk (PlaneSameSpinComponent σ) c)
          (Quot.mk (PlaneSameSpinComponent σ) (c + TiltedIsing.unitVec i)) =
        Sym2.mk (Quot.mk (PlaneSameSpinComponent σ) b.1)
          (Quot.mk (PlaneSameSpinComponent σ) (b.1 + TiltedIsing.unitVec b.2)) := by
    intro c i hi hd'
    have hm := (planeCoverConfiguration_disagreement σ b hb b.1 (c, i)).mp hd'
    have hinc := planePhaseTree_incidence σ hb hi hm
    by_cases hs : σ b.1 = σ c
    · obtain ⟨h₁, h₂⟩ := hinc.1 hs
      rw [← Quot.sound h₁, ← Quot.sound h₂]
    · have hcross₁ : σ b.1 = σ (c + TiltedIsing.unitVec i) := by
        calc
          σ b.1 = !σ c := planeBool_other_eq_not (Ne.symm hs)
          _ = σ (c + TiltedIsing.unitVec i) :=
            (planeBool_other_eq_not hi).symm
      have hcross₂ : σ (b.1 + TiltedIsing.unitVec b.2) = σ c := by
        calc
          σ (b.1 + TiltedIsing.unitVec b.2) = !σ b.1 :=
            planeBool_other_eq_not hb
          _ = σ c := by rw [planeBool_other_eq_not hs]
      obtain ⟨h₁, h₂⟩ := hinc.2 hs
      rw [← Quot.sound h₁, ← Quot.sound h₂]
      exact Sym2.eq_swap
  rcases h.2 with ⟨c, i, hi, rfl, rfl⟩ | ⟨c, i, hi, rfl, rfl⟩
  · exact aux c i hi hd
  · exact Sym2.eq_swap.trans (aux c i hi hd.symm)

private theorem planePhaseGraph_face_reachable (σ : Cube → Bool) (c : Cube) (i : Fin 3) :
    (planePhaseGraph σ).Reachable (Quot.mk _ c)
      (Quot.mk _ (c + TiltedIsing.unitVec i)) := by
  by_cases hs : σ c = σ (c + TiltedIsing.unitVec i)
  · have hAdj : TiltedIsing.StarAdj c (c + TiltedIsing.unitVec i) := by
      rcases c with ⟨x, y, z⟩
      fin_cases i <;> norm_num [TiltedIsing.StarAdj, TiltedIsing.unitVec,
        Prod.mk.injEq]
    have hcomp : PlaneSameSpinComponent σ c (c + TiltedIsing.unitVec i) :=
      .single ⟨hs, hAdj⟩
    rw [Quot.sound hcomp]
  · apply SimpleGraph.Adj.reachable
    refine ⟨?_, Or.inl ⟨c, i, hs, rfl, rfl⟩⟩
    intro he
    have hspin := congrArg (planeComponentSpin σ) he
    exact hs (by simpa [planeComponentSpin] using hspin)

private theorem planePhaseGraph_origin_reachable (σ : Cube → Bool) (c : Cube) :
    (planePhaseGraph σ).Reachable (Quot.mk _ (0, 0, 0)) (Quot.mk _ c) := by
  have hx := TiltedIsing.Impl.integer_line_reachable (planePhaseGraph σ)
    (fun k => Quot.mk _ (k, 0, 0))
    (fun k => by simpa [TiltedIsing.unitVec] using planePhaseGraph_face_reachable σ (k, 0, 0) 0)
    c.1
  have hy := TiltedIsing.Impl.integer_line_reachable (planePhaseGraph σ)
    (fun k => Quot.mk _ (c.1, k, 0))
    (fun k => by simpa [TiltedIsing.unitVec] using planePhaseGraph_face_reachable σ (c.1, k, 0) 1)
    c.2.1
  have hz := TiltedIsing.Impl.integer_line_reachable (planePhaseGraph σ)
    (fun k => Quot.mk _ (c.1, c.2.1, k))
    (fun k => by simpa [TiltedIsing.unitVec] using
      planePhaseGraph_face_reachable σ (c.1, c.2.1, k) 2) c.2.2
  exact hx.trans (hy.trans hz)

/-- The plane phase graph is connected (the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem planePhaseGraph_connected (σ : Cube → Bool) :
    (planePhaseGraph σ).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Quot.mk _ (0, 0, 0), ?_⟩
  intro C
  induction C using Quot.inductionOn with
  | h c => exact planePhaseGraph_origin_reachable σ c

/-- Every edge of the plane phase graph is a bridge, witnessed by the integral of its
plaquette-component cochain. -/
private theorem planePhaseGraph_isBridge (σ : Cube → Bool)
    {C D : Quot (PlaneSameSpinComponent σ)} (h : (planePhaseGraph σ).Adj C D) :
    (planePhaseGraph σ).IsBridge (Sym2.mk C D) := by
  have aux : ∀ c i, σ c ≠ σ (c + TiltedIsing.unitVec i) →
      (planePhaseGraph σ).IsBridge
        (Sym2.mk (Quot.mk (PlaneSameSpinComponent σ) c)
          (Quot.mk (PlaneSameSpinComponent σ) (c + TiltedIsing.unitVec i))) := by
    intro c i hi
    let b : Bond := (c, i)
    have hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) := hi
    let f := planeComponentConfiguration σ b hb
    have hsep : f (Quot.mk (PlaneSameSpinComponent σ) b.1) ≠
        f (Quot.mk (PlaneSameSpinComponent σ) (b.1 + TiltedIsing.unitVec b.2)) := by
      change planeCoverConfiguration σ b b.1 b.1 ≠
        planeCoverConfiguration σ b b.1 (b.1 + TiltedIsing.unitVec b.2)
      exact (planeCoverConfiguration_disagreement σ b hb b.1 b).mpr .refl
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    exact TiltedIsing.Impl.walk_mem_edges_of_separating_map f _
      (fun hadj hdiff => planeComponentConfiguration_edge σ b hb hadj hdiff)
      p hsep
  rcases h.2 with ⟨c, i, hi, rfl, rfl⟩ | ⟨c, i, hi, rfl, rfl⟩
  · exact aux c i hi
  · simpa only [Sym2.eq_swap] using aux c i hi

/-- The plane phase graph is a tree for any spin configuration. Finite perturbations additionally
make it a finite tree (the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem planePhaseGraph_isTree (σ : Cube → Bool) :
    (planePhaseGraph σ).IsTree := by
  exact ⟨planePhaseGraph_connected σ,
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
      (fun _ _ h => planePhaseGraph_isBridge σ h)⟩

/-- The plane cochain has a unique integral once its value at one cube is fixed. -/
theorem plane_existsUnique_coverConfiguration (σ : Cube → Bool) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) (c₀ : Cube) :
    ∃! τ : Cube → Bool,
      (∀ a : Bond,
        τ a.1 ≠ τ (a.1 + TiltedIsing.unitVec a.2) ↔
          PlaneSamePlaquetteComponent σ b a) ∧ τ c₀ = true := by
  refine ⟨planeCoverConfiguration σ b c₀,
    ⟨planeCoverConfiguration_disagreement σ b hb c₀, planeCoverConfiguration_base σ b c₀⟩,
    ?_⟩
  intro τ hτ
  apply TiltedIsing.Impl.binary_eq_of_same_disagreements τ _ (fun c i => ?_) c₀
    (hτ.2.trans (planeCoverConfiguration_base σ b c₀).symm)
  exact (hτ.1 (c, i)).trans
    (planeCoverConfiguration_disagreement σ b hb c₀ (c, i)).symm

/-- The plane cochain certificate for a finite perturbation of an SOS graph. The normalization
point is the occupied endpoint of the selected plaquette (Lemma 2.9 [`lem:phase-tree`]; the proof of Lemma 2.9 [`lem:phase-tree`]). The label is constant on spin components, changes across its selected component,
and is unchanged across every other disagreement component. -/
theorem phaseTree_plane_cochain_certificate (h : Square → ℤ) (σ : Cube → Bool)
    (_hpert : FiniteSOSPerturbation σ h) (b : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) :
    ∃! τ : Cube → Bool,
      (∀ a : Bond,
        τ a.1 ≠ τ (a.1 + TiltedIsing.unitVec a.2) ↔
          PlaneSamePlaquetteComponent σ b a) ∧
      τ (if σ b.1 then b.1 else b.1 + TiltedIsing.unitVec b.2) = true ∧
      (∀ c d, PlaneSameSpinComponent σ c d → τ c = τ d) ∧
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
      (∀ a : Bond, σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) →
        ¬ PlaneSamePlaquetteComponent σ b a →
          τ a.1 = τ (a.1 + TiltedIsing.unitVec a.2)) := by
  let c₀ := if σ b.1 then b.1 else b.1 + TiltedIsing.unitVec b.2
  have hc₀ : σ c₀ = true := by
    dsimp [c₀]
    by_cases hs : σ b.1 = true
    · simp [hs]
    · have hs' : σ b.1 = false := Bool.eq_false_of_not_eq_true hs
      have ho : σ (b.1 + TiltedIsing.unitVec b.2) = true := by
        cases hs : σ b.1 <;> cases ht : σ (b.1 + TiltedIsing.unitVec b.2) <;>
          simp_all
      simp [hs', ho]
  obtain ⟨τ, hτ, huniq⟩ := plane_existsUnique_coverConfiguration σ b hb c₀
  have hτCover : τ = planeCoverConfiguration σ b c₀ := by
    symm
    apply huniq
    exact ⟨planeCoverConfiguration_disagreement σ b hb c₀,
      planeCoverConfiguration_base σ b c₀⟩
  have hspin : ∀ c d, PlaneSameSpinComponent σ c d → τ c = τ d := by
    intro c d hcd
    rw [hτCover]
    exact planeCoverConfiguration_component_eq σ b hb c₀ hcd
  have hcross : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) := by
    rw [hτCover]
    exact (planeCoverConfiguration_disagreement σ b hb c₀ b).mpr .refl
  have hother : ∀ a : Bond, σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) →
      ¬ PlaneSamePlaquetteComponent σ b a →
        τ a.1 = τ (a.1 + TiltedIsing.unitVec a.2) := by
    intro a ha hnot
    by_contra hneq
    exact hnot ((hτ.1 a).mp hneq)
  refine ⟨τ, ⟨hτ.1, hτ.2, hspin, hcross, hother⟩, ?_⟩
  intro τ' hτ'
  exact huniq τ' ⟨hτ'.1, hτ'.2.1⟩

/-- Two disagreement components cannot have the same incident pair of spin components.
This is the plane edge-to-component injectivity clause (the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem planePhaseTree_noMulti (h : Square → ℤ) (σ : Cube → Bool)
    (hpert : FiniteSOSPerturbation σ h) (b b' : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2))
    (hpair : (PlaneSameSpinComponent σ b.1 b'.1 ∧
        PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2)
          (b'.1 + TiltedIsing.unitVec b'.2)) ∨
      (PlaneSameSpinComponent σ b.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
        PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2) b'.1)) :
    PlaneSamePlaquetteComponent σ b b' := by
  obtain ⟨τ, hτ, _huniq⟩ := phaseTree_plane_cochain_certificate h σ hpert b hb
  have hspin := hτ.2.2.1
  have hcross := hτ.2.2.2.1
  have hdiff : τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) := by
    rcases hpair with ⟨hstart, hend⟩ | ⟨hstart, hend⟩
    · have hstart' := hspin b.1 b'.1 hstart
      have hend' := hspin (b.1 + TiltedIsing.unitVec b.2)
        (b'.1 + TiltedIsing.unitVec b'.2) hend
      intro heq
      apply hcross
      calc
        τ b.1 = τ b'.1 := hstart'
        _ = τ (b'.1 + TiltedIsing.unitVec b'.2) := heq
        _ = τ (b.1 + TiltedIsing.unitVec b.2) := hend'.symm
    · have hstart' := hspin b.1 (b'.1 + TiltedIsing.unitVec b'.2) hstart
      have hend' := hspin (b.1 + TiltedIsing.unitVec b.2) b'.1 hend
      intro heq
      apply hcross
      calc
        τ b.1 = τ (b'.1 + TiltedIsing.unitVec b'.2) := hstart'
        _ = τ b'.1 := heq.symm
        _ = τ (b.1 + TiltedIsing.unitVec b.2) := hend'.symm
  by_contra hnot
  exact hdiff (hτ.2.2.2.2 b' hb' hnot)

/-- Under plane no-bubble, every disagreement bond belongs to the selected plaquette
component. The binary label is constant on each of the two globally connected spin phases
(the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem planeNoBubble_samePlaquetteComponent (h : Square → ℤ) (σ : Cube → Bool)
    (hpert : FiniteSOSPerturbation σ h) (hNB : PlaneNoBubble σ)
    {b b' : Bond} (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2)) :
    PlaneSamePlaquetteComponent σ b b' := by
  obtain ⟨τ, hτ, _huniq⟩ := phaseTree_plane_cochain_certificate h σ hpert b hb
  have hspin := hτ.2.2.1
  have hcross := hτ.2.2.2.1
  let e := b.1 + TiltedIsing.unitVec b.2
  let e' := b'.1 + TiltedIsing.unitVec b'.2
  by_cases hs : σ b.1 = σ b'.1
  · have hs' : σ e = σ e' := by
      calc
        σ e = !σ b.1 := planeBool_other_eq_not hb
        _ = !σ b'.1 := by rw [hs]
        _ = σ e' := (planeBool_other_eq_not hb').symm
    have hleft := hspin b'.1 b.1
      (planeNoBubble_sameSpinComponent σ hNB hs.symm)
    have hright := hspin e' e
      (planeNoBubble_sameSpinComponent σ hNB hs'.symm)
    have hdiff : τ b'.1 ≠ τ e' := by
      intro heq
      apply hcross
      calc
        τ b.1 = τ b'.1 := hleft.symm
        _ = τ e' := heq
        _ = τ e := hright
    exact (hτ.1 b').mp hdiff
  · have hcross₁ : σ b.1 = σ e' := by
      have hsrev : σ b'.1 ≠ σ b.1 := fun heq => hs heq.symm
      calc
        σ b.1 = !σ b'.1 := planeBool_other_eq_not hsrev
        _ = σ e' := (planeBool_other_eq_not hb').symm
    have hcross₂ : σ e = σ b'.1 := by
      calc
        σ e = !σ b.1 := planeBool_other_eq_not hb
        _ = σ b'.1 := by rw [planeBool_other_eq_not hs]
    have hleft := hspin b'.1 e
      (planeNoBubble_sameSpinComponent σ hNB hcross₂.symm)
    have hright := hspin e' b.1
      (planeNoBubble_sameSpinComponent σ hNB hcross₁.symm)
    have hdiff : τ b'.1 ≠ τ e' := by
      intro heq
      apply hcross
      calc
        τ b.1 = τ e' := hright.symm
        _ = τ b'.1 := heq.symm
        _ = τ e := hleft
    exact (hτ.1 b').mp hdiff

/-- Under plane no-bubble, the normalized plane cochain is the indicator of the plus phase
(the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem planeNoBubble_tau_eq_sigma (h : Square → ℤ) (σ : Cube → Bool)
    (_hpert : FiniteSOSPerturbation σ h) (hNB : PlaneNoBubble σ) {b : Bond}
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (τ : Cube → Bool)
    (hτ : (∀ a : Bond,
      τ a.1 ≠ τ (a.1 + TiltedIsing.unitVec a.2) ↔
        PlaneSamePlaquetteComponent σ b a) ∧
      τ (if σ b.1 then b.1 else b.1 + TiltedIsing.unitVec b.2) = true ∧
      (∀ c d, PlaneSameSpinComponent σ c d → τ c = τ d) ∧
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
      (∀ a : Bond, σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) →
        ¬ PlaneSamePlaquetteComponent σ b a →
          τ a.1 = τ (a.1 + TiltedIsing.unitVec a.2))) :
    τ = σ := by
  have hspin := hτ.2.2.1
  have hcross := hτ.2.2.2.1
  let e := b.1 + TiltedIsing.unitVec b.2
  have hminus : τ (if σ b.1 then e else b.1) = false := by
    by_cases hs : σ b.1 = true
    · have hplus : τ b.1 = true := by simpa [hs, e] using hτ.2.1
      have hnot : τ e ≠ true := by
        intro he
        apply hcross
        simpa [e] using hplus.trans he.symm
      simpa [hs, e] using Bool.eq_false_of_not_eq_true hnot
    · have hs' : σ b.1 = false := Bool.eq_false_of_not_eq_true hs
      have hplus : τ e = true := by simpa [hs', e] using hτ.2.1
      have hnot : τ b.1 ≠ true := by
        intro hbval
        apply hcross
        simpa [e] using hbval.trans hplus.symm
      simpa [hs', e] using Bool.eq_false_of_not_eq_true hnot
  funext c
  by_cases hc : σ c = true
  · let cp := if σ b.1 then b.1 else b.1 + TiltedIsing.unitVec b.2
    have hcp : σ cp = true := by
      dsimp [cp]
      split
      · assumption
      · rename_i hfalse
        have hfalse' : σ b.1 = false := Bool.eq_false_of_not_eq_true hfalse
        have hend : σ (b.1 + TiltedIsing.unitVec b.2) = true := by
          cases ha : σ b.1 <;> cases hb' : σ (b.1 + TiltedIsing.unitVec b.2) <;>
            simp_all
        simpa [hfalse'] using hend
    have hcomp := planeNoBubble_sameSpinComponent σ hNB (hc.trans hcp.symm)
    have ht := hspin c cp hcomp
    have htc : τ c = true := ht.trans (by simpa [cp] using hτ.2.1)
    simpa [hc] using htc
  · have hc' : σ c = false := Bool.eq_false_of_not_eq_true hc
    let cm := if σ b.1 then b.1 + TiltedIsing.unitVec b.2 else b.1
    have hcm : σ cm = false := by
      dsimp [cm]
      split
      · rename_i hs
        have hend : σ (b.1 + TiltedIsing.unitVec b.2) = false := by
          cases ha : σ b.1 <;> cases hb' : σ (b.1 + TiltedIsing.unitVec b.2) <;>
            simp_all
        exact hend
      · rename_i hs
        exact Bool.eq_false_of_not_eq_true hs
    have hcomp := planeNoBubble_sameSpinComponent σ hNB (hc'.trans hcm.symm)
    have ht := hspin c cm hcomp
    have htc : τ c = false := ht.trans (by simpa [cm, e] using hminus)
    simpa [hc'] using htc

/-- The finite plane phase graph is a tree and its plaquette components have the stated
two-phase incidence (Lemma 2.9 [`lem:phase-tree`]; the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem phaseTree_plane_tree_and_incidence (h : Square → ℤ) (σ : Cube → Bool)
    (hpert : FiniteSOSPerturbation σ h) :
    (planePhaseGraph σ).IsTree ∧
    Finite (Quot (PlaneSameSpinComponent σ)) ∧
    (∀ b b' : Bond,
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
      PlaneSamePlaquetteComponent σ b b' →
      (σ b.1 = σ b'.1 →
        PlaneSameSpinComponent σ b.1 b'.1 ∧
          PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2)
            (b'.1 + TiltedIsing.unitVec b'.2)) ∧
      (σ b.1 ≠ σ b'.1 →
        PlaneSameSpinComponent σ b.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
          PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2) b'.1)) ∧
    (∀ b b' : Bond,
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
      ((PlaneSameSpinComponent σ b.1 b'.1 ∧
          PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2)
            (b'.1 + TiltedIsing.unitVec b'.2)) ∨
        (PlaneSameSpinComponent σ b.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
          PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2) b'.1)) →
      PlaneSamePlaquetteComponent σ b b') := by
  exact ⟨planePhaseGraph_isTree σ,
    planePhaseGraph_finite_of_finitePerturbation h σ hpert,
    fun b b' hb hb' hcomp => planePhaseTree_incidence σ hb hb' hcomp,
    fun b b' hb hb' hpair => planePhaseTree_noMulti h σ hpert b b' hb hb' hpair⟩

/-- The source plane case: finite perturbations of an SOS graph have a finite tree phase graph;
under no-bubble the disagreement surface is edge-connected and the normalized cochain is the
plus-phase indicator (or its complement) (Lemma 2.9 [`lem:phase-tree`]; the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem phaseTree_plane_case (h : Square → ℤ) (σ : Cube → Bool)
    (hpert : FiniteSOSPerturbation σ h) :
    (planePhaseGraph σ).IsTree ∧
    Finite (Quot (PlaneSameSpinComponent σ)) ∧
    (∀ b b' : Bond,
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
      PlaneSamePlaquetteComponent σ b b' →
      (σ b.1 = σ b'.1 →
        PlaneSameSpinComponent σ b.1 b'.1 ∧
          PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2)
            (b'.1 + TiltedIsing.unitVec b'.2)) ∧
      (σ b.1 ≠ σ b'.1 →
        PlaneSameSpinComponent σ b.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
          PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2) b'.1)) ∧
    (∀ b b' : Bond,
      σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
      ((PlaneSameSpinComponent σ b.1 b'.1 ∧
          PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2)
            (b'.1 + TiltedIsing.unitVec b'.2)) ∨
        (PlaneSameSpinComponent σ b.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
          PlaneSameSpinComponent σ (b.1 + TiltedIsing.unitVec b.2) b'.1)) →
      PlaneSamePlaquetteComponent σ b b') ∧
    (PlaneNoBubble σ →
      DisagreementSurfaceConnected σ ∧ AdmissibleOneStep σ ∧
      ∀ b : Bond, σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
        ∃! τ : Cube → Bool,
          ((∀ a : Bond,
            τ a.1 ≠ τ (a.1 + TiltedIsing.unitVec a.2) ↔
              PlaneSamePlaquetteComponent σ b a) ∧
            τ (if σ b.1 then b.1 else b.1 + TiltedIsing.unitVec b.2) = true ∧
            (∀ c d, PlaneSameSpinComponent σ c d → τ c = τ d) ∧
            τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
            (∀ a : Bond, σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) →
              ¬ PlaneSamePlaquetteComponent σ b a →
                τ a.1 = τ (a.1 + TiltedIsing.unitVec a.2))) ∧
          (τ = σ ∨ τ = fun c => !σ c)) := by
  rcases phaseTree_plane_tree_and_incidence h σ hpert with
    ⟨htree, hfinite, hinc, hnoMulti⟩
  refine ⟨htree, hfinite, hinc, hnoMulti, ?_⟩
  intro hNB
  have hconn : DisagreementSurfaceConnected σ := by
    intro b b' hb hb'
    change σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) at hb
    change σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) at hb'
    have hcomp := planeNoBubble_samePlaquetteComponent h σ hpert hNB hb hb'
    induction hcomp with
    | refl => exact .refl
    | @tail a a' p hstep ih =>
      exact Relation.ReflTransGen.tail (ih hstep.1)
        ⟨hstep.1, hstep.2.1, hstep.2.2⟩
  have hadm : AdmissibleOneStep σ :=
    (admissibleOneStep_iff_planeNoBubble σ).mpr ⟨hNB, hconn⟩
  refine ⟨hconn, hadm, ?_⟩
  intro b hb
  obtain ⟨τ, hτ, huniq⟩ := phaseTree_plane_cochain_certificate h σ hpert b hb
  refine ⟨τ, ⟨hτ, Or.inl (planeNoBubble_tau_eq_sigma h σ hpert hNB hb τ hτ)⟩, ?_⟩
  intro τ' hτ'
  exact huniq τ' hτ'.1

private theorem walk_label_eq_of_avoiding_edge {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (f : V → Bool) (e : Sym2 V)
    (hlocal : ∀ ⦃a b⦄, G.Adj a b → (f a ≠ f b ↔ Sym2.mk a b = e))
    (havoid : ∀ e', e' ∈ p.edges → e' ≠ e) : f u = f v := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    have hhead : Sym2.mk a b ≠ e := by
      intro he
      exact havoid (Sym2.mk a b) (by simp [SimpleGraph.Walk.edges_cons]) he
    have hsame : f a = f b := by
      by_contra hn
      exact hhead ((hlocal hab).mp hn)
    have htailAvoid : ∀ e', e' ∈ q.edges → e' ≠ e := by
      intro e' heq he
      exact havoid e' (List.mem_cons_of_mem _ heq) he
    exact hsame.trans (ih htailAvoid)

private theorem walk_label_ne_of_path_edge {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (f : V → Bool) (e : Sym2 V)
    (hpath : p.IsPath)
    (hlocal : ∀ ⦃a b⦄, G.Adj a b → (f a ≠ f b ↔ Sym2.mk a b = e))
    (he : e ∈ p.edges) : f u ≠ f v := by
  induction p with
  | nil => simp at he
  | @cons a b c hab q ih =>
    have hedges := SimpleGraph.Walk.edges_nodup_of_support_nodup hpath.support_nodup
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hedges
    rw [SimpleGraph.Walk.edges_cons] at he
    rcases List.mem_cons.mp he with hhead | htail
    · have hflip : f a ≠ f b := (hlocal hab).mpr hhead.symm
      have htailAvoid : ∀ e', e' ∈ q.edges → e' ≠ e := by
        intro e' heq hne
        subst e'
        have hheadEq : e = Sym2.mk a b := by simpa using hhead
        have hmem : Sym2.mk a b ∈ q.edges := by simpa [hheadEq] using heq
        exact hedges.1 hmem
      have htailEq := walk_label_eq_of_avoiding_edge q f e hlocal htailAvoid
      intro hEq
      exact hflip (hEq.trans htailEq.symm)
    · have hheadNe : Sym2.mk a b ≠ e := by
        intro hEq
        have hmem : Sym2.mk a b ∈ q.edges := by rw [hEq]; exact htail
        exact hedges.1 hmem
      have hheadEq : f a = f b := by
        by_contra hne
        exact hheadNe ((hlocal hab).mp hne)
      have hqpath : q.IsPath := by simpa using hpath.tail
      have htailNe := ih hqpath htail
      intro hEq
      exact htailNe (hheadEq.symm.trans hEq)

/-- A torus phase edge is the selected plaquette component exactly when its cochain label
changes across it. -/
private theorem phaseTree_torus_edge_label_iff (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ τ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : Bond) (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hτ : (∀ b' : Bond,
        τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
          TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
      τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true ∧
      (∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d) ∧
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2))
    {C D : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)}
    (hadj : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Adj C D) :
    (Quot.lift τ (fun a d h => hτ.2.2.1 a d h)) C ≠
        (Quot.lift τ (fun a d h => hτ.2.2.1 a d h)) D ↔
      Sym2.mk C D = Sym2.mk (Quot.mk
        (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) b.1)
        (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)
          (b.1 + TiltedIsing.unitVec b.2)) := by
  let R := TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
  let q := fun c : Cube => Quot.mk R c
  let f : Quot R → Bool := Quot.lift τ (fun a d h => hτ.2.2.1 a d h)
  let selectedEdge : Sym2 (Quot R) := Sym2.mk (q b.1) (q (b.1 + TiltedIsing.unitVec b.2))
  have hselected : f (q b.1) ≠ f (q (b.1 + TiltedIsing.unitVec b.2)) := by
    simpa [f, q, R] using hτ.2.2.2
  have hincidence := phaseTree_torus_tree_and_incidence n Θ₁ Θ₂ M σ hσ
  have aux : ∀ c i, σ c ≠ σ (c + TiltedIsing.unitVec i) →
      (f (q c) ≠ f (q (c + TiltedIsing.unitVec i)) ↔
        Sym2.mk (q c) (q (c + TiltedIsing.unitVec i)) = selectedEdge) := by
    intro c i hci
    have hiff := hτ.1 (c, i)
    constructor
    · intro hdiff
      have hcomp : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b (c, i) := by
        simpa [f, q, R] using hiff.mp hdiff
      have hpair := hincidence.2.2 b (c, i) hb hci hcomp
      by_cases hs : σ b.1 = σ c
      · have ⟨h₁, h₂⟩ := hpair.1 hs
        have hq₁ : Quot.mk R b.1 = Quot.mk R c :=
          Quot.sound (by simpa [R] using h₁)
        have hq₂ : Quot.mk R (b.1 + TiltedIsing.unitVec b.2) =
            Quot.mk R (c + TiltedIsing.unitVec i) :=
          Quot.sound (by simpa [R] using h₂)
        change Sym2.mk (Quot.mk R c) (Quot.mk R (c + TiltedIsing.unitVec i)) =
          Sym2.mk (Quot.mk R b.1) (Quot.mk R (b.1 + TiltedIsing.unitVec b.2))
        rw [← hq₁, ← hq₂]
      · have ⟨h₁, h₂⟩ := hpair.2 hs
        have hq₁ : Quot.mk R b.1 = Quot.mk R (c + TiltedIsing.unitVec i) :=
          Quot.sound (by simpa [R] using h₁)
        have hq₂ : Quot.mk R (b.1 + TiltedIsing.unitVec b.2) = Quot.mk R c :=
          Quot.sound (by simpa [R] using h₂)
        change Sym2.mk (Quot.mk R c) (Quot.mk R (c + TiltedIsing.unitVec i)) =
          Sym2.mk (Quot.mk R b.1) (Quot.mk R (b.1 + TiltedIsing.unitVec b.2))
        rw [← hq₁, ← hq₂]
        exact Sym2.eq_swap
    · intro he
      have he' := Sym2.eq_iff.mp he
      rcases he' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · intro hdiff
        exact hselected (by simpa [f, q, R, h₁, h₂] using hdiff)
      · intro hdiff
        exact hselected (by simpa [f, q, R, h₁, h₂] using hdiff.symm)
  rcases hadj.2 with ⟨c, i, hci, rfl, rfl⟩ | ⟨c, i, hci, rfl, rfl⟩
  · exact aux c i hci
  · constructor
    · intro hdiff
      have he := (aux c i hci).mp hdiff.symm
      simpa only [Sym2.eq_swap] using he
    · intro he
      have he' : Sym2.mk (Quot.mk R c) (Quot.mk R (c + TiltedIsing.unitVec i)) =
          Sym2.mk (Quot.mk R b.1) (Quot.mk R (b.1 + TiltedIsing.unitVec b.2)) := by
        simpa only [Sym2.eq_swap] using he
      exact (aux c i hci).mpr he' |>.symm

/-- If a selected torus plaquette-component edge lies on a simple path between the two end
vertices, its unique cochain has opposite values at the ends (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]; the phase-tree consequence following the proof of Lemma 2.9 [`lem:phase-tree`]). -/
theorem phaseTree_torus_endToEndPath (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    ∀ b : Bond, σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) →
      ∃! τ : Cube → Bool,
        ((∀ c : Cube,
          τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
            τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
        (∀ b' : Bond,
          τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
            TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
        τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true ∧
        (∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d) ∧
        τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
        (∀ b' : Bond, σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) →
          ¬ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' →
            τ b'.1 = τ (b'.1 + TiltedIsing.unitVec b'.2))) ∧
        ∀ p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Walk
          (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
          (Quot.mk _ (0, 0, (M : ℤ) + 1)),
          p.IsPath →
          Sym2.mk (Quot.mk _ b.1)
            (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2)) ∈ p.edges →
          τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) ≠
            τ (0, 0, (M : ℤ) + 1) := by
  intro b hb
  obtain ⟨τ, hτ, huniq⟩ :=
    phaseTree_torus_cochain_spin_and_incidence n Θ₁ Θ₂ M σ hσ b hb
  have hcore :
      (∀ b' : Bond,
        τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
          TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
      τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true ∧
      (∀ c d, TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d → τ c = τ d) ∧
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) :=
    ⟨hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1⟩
  let f : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) → Bool :=
    Quot.lift τ (fun c d h => hcore.2.2.1 c d h)
  let selectedEdge : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)) :=
    Sym2.mk (Quot.mk _ b.1) (Quot.mk _ (b.1 + TiltedIsing.unitVec b.2))
  have hpathSep : ∀ p : (TiltedIsing.phaseGraph n Θ₁ Θ₂ σ).Walk
      (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
      (Quot.mk _ (0, 0, (M : ℤ) + 1)),
      p.IsPath → selectedEdge ∈ p.edges →
      τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) ≠
        τ (0, 0, (M : ℤ) + 1) := by
    intro p hp he
    have hne := walk_label_ne_of_path_edge p f selectedEdge hp
      (fun {C D} hadj =>
        phaseTree_torus_edge_label_iff n Θ₁ Θ₂ M σ τ hσ b hb hcore
          (C := C) (D := D) hadj) he
    simpa [f, selectedEdge] using hne
  refine ⟨τ, ⟨hτ, hpathSep⟩, ?_⟩
  intro τ' hτ'
  exact huniq τ' hτ'.1

end TiltedIsing.Impl.Tetris

end
