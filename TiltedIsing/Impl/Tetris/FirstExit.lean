-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Excess
public import TiltedIsing.Impl.Tetris.PhaseTreeNodes
public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Frozen.Defs.IsBubbleFree

/-!
# First exit from a defect support

Formalization of the plane first-exit argument in the proof of Lemma 2.11 [`lem:polymer-factorization`]. Supports are viewed as sets of square columns, as in the source.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The square column below a cube. -/
def squareOfCube (c : Cube) : Square := (c.1, c.2.1)

/-- A path whose vertices remain in a set of square columns. -/
private def PathWithin (R : Cube → Cube → Prop) (D : Square → Prop) (a b : Cube) : Prop :=
  Relation.ReflTransGen
    (fun x y => D (squareOfCube x) ∧ D (squareOfCube y) ∧ R x y) a b

/-- Split a finite path at its first vertex outside a set of columns. -/
private theorem splitPathAtExit {R : Cube → Cube → Prop} {D : Square → Prop}
    {a b : Cube} (ha : D (squareOfCube a))
    (p : Relation.ReflTransGen R a b) :
    (PathWithin R D a b ∧ D (squareOfCube b)) ∨
      ∃ q y, PathWithin R D a q ∧ D (squareOfCube q) ∧ R q y ∧
        ¬ D (squareOfCube y) := by
  induction p with
  | refl => exact Or.inl ⟨.refl, ha⟩
  | @tail b c p hbc ih =>
      rcases ih with ⟨hp, hb⟩ | ⟨q, y, hp, hq, hqy, hy⟩
      · by_cases hc : D (squareOfCube c)
        · exact Or.inl ⟨Relation.ReflTransGen.tail hp ⟨hb, hc, hbc⟩, hc⟩
        · exact Or.inr ⟨b, c, hp, hb, hbc, hc⟩
      · exact Or.inr ⟨q, y, hp, hq, hqy, hy⟩

/-- The projection of a cube `∗`-step is either the same square or a square `∗`-step. -/
theorem starAdj_squareProjection {a b : Cube} (hab : TiltedIsing.StarAdj a b) :
    squareOfCube a = squareOfCube b ∨ SqStarAdj (squareOfCube a) (squareOfCube b) := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, bY, bz⟩
  rcases hab with ⟨hne, hdist⟩
  have hxSq : (ax - bx) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (ay - bY), sq_nonneg (az - bz)]
  have hySq : (ay - bY) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (ax - bx), sq_nonneg (az - bz)]
  have hxLt : ax - bx < 2 := by nlinarith
  have hxGt : -2 < ax - bx := by nlinarith
  have hyLt : ay - bY < 2 := by nlinarith
  have hyGt : -2 < ay - bY := by nlinarith
  have hxBound : -1 ≤ ax - bx ∧ ax - bx ≤ 1 := by omega
  have hyBound : -1 ≤ ay - bY ∧ ay - bY ≤ 1 := by omega
  have hxAbsZ : ((ax - bx).natAbs : ℤ) ≤ 1 := by
    by_cases h : 0 ≤ ax - bx
    · rw [Int.natAbs_of_nonneg h]
      exact hxBound.2
    · have hn : 0 ≤ -(ax - bx) := by omega
      rw [show ax - bx = -(-(ax - bx)) by omega, Int.natAbs_neg,
        Int.natAbs_of_nonneg hn]
      omega
  have hxAbs : Int.natAbs (ax - bx) ≤ 1 := by exact_mod_cast hxAbsZ
  have hyAbsZ : ((ay - bY).natAbs : ℤ) ≤ 1 := by
    by_cases h : 0 ≤ ay - bY
    · rw [Int.natAbs_of_nonneg h]
      exact hyBound.2
    · have hn : 0 ≤ -(ay - bY) := by omega
      rw [show ay - bY = -(-(ay - bY)) by omega, Int.natAbs_neg,
        Int.natAbs_of_nonneg hn]
      omega
  have hyAbs : Int.natAbs (ay - bY) ≤ 1 := by exact_mod_cast hyAbsZ
  by_cases hxy : (ax, ay) = (bx, bY)
  · left
    exact Prod.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  · right
    refine ⟨hxy, ?_⟩
    have hpos : 0 < max (Int.natAbs (ax - bx)) (Int.natAbs (ay - bY)) := by
      by_contra hn
      have hx0 : Int.natAbs (ax - bx) = 0 := by omega
      have hy0 : Int.natAbs (ay - bY) = 0 := by omega
      have hxeq : ax = bx := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hx0)
      have hyeq : ay = bY := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hy0)
      exact hxy (Prod.ext hxeq hyeq)
    have hmax : max (Int.natAbs (ax - bx)) (Int.natAbs (ay - bY)) = 1 := by
      apply le_antisymm
      · exact max_le hxAbs hyAbs
      · omega
    simpa [SqStarAdj, hxy, hmax]


/-- Columns on which a configuration differs from the SOS graph configuration
(the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
def PlaneDiffSupport (σ : Cube → Bool) (h : Square → ℤ) : Set Square :=
  {x | column σ x ≠ column (sosSpin h) x}

/-- A patch family is combined by using its modification on each supported column and the
reference graph configuration elsewhere. -/
noncomputable def combinePatches {k : ℕ} (h : Square → ℤ) (D : Fin k → Finset Square)
    (I : Fin k → Cube → Bool) (c : Cube) : Bool := by
  classical
  exact if hx : ∃ i, squareOfCube c ∈ D i then I (Classical.choose hx) c else sosSpin h c

/-- Every occupied cube in the SOS graph has its full lower vertical tail
(the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem sosSpin_occupiedTail (h : Square → ℤ) {c : Cube}
    (hc : sosSpin h c = true) : InOccupiedLowerTail (sosSpin h) c := by
  have hcz : c.2.2 < h (c.1, c.2.1) := by simpa [sosSpin] using hc
  refine ⟨(c.1, c.2.1), h (c.1, c.2.1), rfl, rfl, hcz, ?_⟩
  intro z hz
  simp [sosSpin, hz]

/-- Every vacant cube in the SOS graph has its full upper vertical tail
(the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem sosSpin_vacantTail (h : Square → ℤ) {c : Cube}
    (hc : sosSpin h c = false) : InVacantUpperTail (sosSpin h) c := by
  have hcz : h (c.1, c.2.1) ≤ c.2.2 := by
    have hnot : ¬ c.2.2 < h (c.1, c.2.1) := by simpa [sosSpin] using hc
    omega
  refine ⟨(c.1, c.2.1), h (c.1, c.2.1), rfl, rfl, hcz, ?_⟩
  intro z hz
  simp [sosSpin, not_lt.mpr hz]

private theorem occupiedTail_transfer {σ τ : Cube → Bool} {c : Cube}
    (hcol : ∀ z, σ (c.1, c.2.1, z) = τ (c.1, c.2.1, z))
    (ht : InOccupiedLowerTail σ c) : InOccupiedLowerTail τ c := by
  rcases ht with ⟨x, L, hx, hy, hz, htail⟩
  refine ⟨x, L, hx, hy, hz, ?_⟩
  intro z hL
  have hcol' : σ (x.1, x.2, z) = τ (x.1, x.2, z) := by
    rw [← hx, ← hy]
    exact hcol z
  rw [← hcol']
  exact htail z hL

private theorem vacantTail_transfer {σ τ : Cube → Bool} {c : Cube}
    (hcol : ∀ z, σ (c.1, c.2.1, z) = τ (c.1, c.2.1, z))
    (ht : InVacantUpperTail σ c) : InVacantUpperTail τ c := by
  rcases ht with ⟨x, L, hx, hy, hz, htail⟩
  refine ⟨x, L, hx, hy, hz, ?_⟩
  intro z hL
  have hcol' : σ (x.1, x.2, z) = τ (x.1, x.2, z) := by
    rw [← hx, ← hy]
    exact hcol z
  rw [← hcol']
  exact htail z hL

private theorem pathWithin_transfer {R S : Cube → Cube → Prop} {D : Square → Prop}
    {a b : Cube} (p : PathWithin R D a b)
    (hstep : ∀ x y, D (squareOfCube x) → D (squareOfCube y) → R x y → S x y) :
    PathWithin S D a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hxy.1, hxy.2.1, hstep x y hxy.1 hxy.2.1 hxy.2.2⟩


private theorem pathWithin_forget {R : Cube → Cube → Prop} {D : Square → Prop}
    {a b : Cube} (p : PathWithin R D a b) :
    Relation.ReflTransGen R a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih => exact Relation.ReflTransGen.tail ih hxy.2.2

private theorem separated_exit_outside {k : ℕ} (D : Fin k → Set Square)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j,
      ¬ (x = y ∨ SqStarAdj x y))
    {i : Fin k} {q y : Cube} (hq : squareOfCube q ∈ D i)
    (hy : squareOfCube y ∉ D i) (hstep : TiltedIsing.StarAdj q y) :
    ∀ j, squareOfCube y ∉ D j := by
  intro j hj
  by_cases hij : i = j
  · subst j
    exact hy hj
  · have hrel := starAdj_squareProjection hstep
    exact (hsep i j hij (squareOfCube q) hq (squareOfCube y) hj hrel).elim

private theorem occupiedPathWithin_transfer {σ τ : Cube → Bool} {D : Square → Prop}
    {a b : Cube} (p : PathWithin (fun x y => σ x = true ∧ σ y = true ∧
      TiltedIsing.StarAdj x y) D a b)
    (heq : ∀ c, D (squareOfCube c) → σ c = τ c) :
    PathWithin (fun x y => τ x = true ∧ τ y = true ∧ TiltedIsing.StarAdj x y) D a b := by
  apply pathWithin_transfer p
  intro x y hx hy hxy
  exact ⟨(heq x hx).symm.trans hxy.1, (heq y hy).symm.trans hxy.2.1, hxy.2.2⟩

private theorem vacantPathWithin_transfer {σ τ : Cube → Bool} {D : Square → Prop}
    {a b : Cube} (p : PathWithin (fun x y => σ x = false ∧ σ y = false ∧
      TiltedIsing.StarAdj x y) D a b)
    (heq : ∀ c, D (squareOfCube c) → σ c = τ c) :
    PathWithin (fun x y => τ x = false ∧ τ y = false ∧ TiltedIsing.StarAdj x y) D a b := by
  apply pathWithin_transfer p
  intro x y hx hy hxy
  exact ⟨(heq x hx).symm.trans hxy.1, (heq y hy).symm.trans hxy.2.1, hxy.2.2⟩

private theorem occupiedPath_end_true {σ : Cube → Bool} {c d : Cube}
    (p : OccupiedPath σ c d) (hc : σ c = true) : σ d = true := by
  induction p with
  | refl => exact hc
  | @tail a b p hxy ih => exact hxy.2.1

private theorem vacantPath_end_false {σ : Cube → Bool} {c d : Cube}
    (p : VacantPath σ c d) (hc : σ c = false) : σ d = false := by
  induction p with
  | refl => exact hc
  | @tail a b p hxy ih => exact hxy.2.1

private theorem occupiedPath_to_bubbleFreePath {σ : Cube → Bool} {c d : Cube}
    (hc : σ c = true) (p : OccupiedPath σ c d) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans hc.symm⟩

private theorem vacantPath_to_bubbleFreePath {σ : Cube → Bool} {c d : Cube}
    (hc : σ c = false) (p : VacantPath σ c d) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.2.2, hab.2.1.trans hc.symm⟩

private theorem constantPath_to_occupiedPath {σ : Cube → Bool} {c d : Cube}
    (hc : σ c = true)
    (p : Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d) :
    OccupiedPath σ c d := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      have ha : σ a = true := occupiedPath_end_true ih hc
      have hb : σ b = true := hab.2.trans hc
      exact Relation.ReflTransGen.tail ih ⟨ha, hb, hab.1⟩

private theorem constantPath_to_vacantPath {σ : Cube → Bool} {c d : Cube}
    (hc : σ c = false)
    (p : Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d) :
    VacantPath σ c d := by
  induction p with
  | refl => exact .refl
  | @tail a b p hab ih =>
      have ha : σ a = false := vacantPath_end_false ih hc
      have hb : σ b = false := hab.2.trans hc
      exact Relation.ReflTransGen.tail ih ⟨ha, hb, hab.1⟩

/-- The torus no-bubble predicate gives an occupied path to the lower slab. -/
theorem bubbleFree_occupiedPath {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ)
    {c : Cube} (hc : σ c = true) :
    ∃ d, OccupiedPath σ c d ∧ TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d := by
  have hreach := hBubble c
  have hreach' : ∃ d,
      Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d ∧
        TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d := by
    simpa [hc] using hreach
  rcases hreach' with ⟨d, p, hd⟩
  exact ⟨d, constantPath_to_occupiedPath hc p, hd⟩

/-- The torus no-bubble predicate gives a vacant path to the upper slab. -/
theorem bubbleFree_vacantPath {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ)
    {c : Cube} (hc : σ c = false) :
    ∃ d, VacantPath σ c d ∧ TiltedIsing.InTopSlab n Θ₁ Θ₂ M d := by
  have hreach := hBubble c
  have hreach' : ∃ d,
      Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ c) c d ∧
        TiltedIsing.InTopSlab n Θ₁ Θ₂ M d := by
    simpa [hc] using hreach
  rcases hreach' with ⟨d, p, hd⟩
  exact ⟨d, constantPath_to_vacantPath hc p, hd⟩

/-- First-exit transfer for occupied paths, under agreement on one support and agreement with
the SOS graph away from every support (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem firstExit_occupiedPath_iff {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (hsep : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j,
      ¬ (x = y ∨ SqStarAdj x y)) (i : Fin k) (σ τ : Cube → Bool) {c : Cube}
    (hc : squareOfCube c ∈ D i)
    (heq : ∀ q, squareOfCube q ∈ D i → σ q = τ q)
    (hout : ∀ q, (∀ j, squareOfCube q ∉ D j) →
      σ q = sosSpin h q ∧ τ q = sosSpin h q) :
    (∃ d, OccupiedPath σ c d ∧ InOccupiedLowerTail σ d) ↔
      (∃ d, OccupiedPath τ c d ∧ InOccupiedLowerTail τ d) := by
  constructor
  · rintro ⟨d, p, htail⟩
    have hR := splitPathAtExit (R := fun x y => σ x = true ∧ σ y = true ∧
      TiltedIsing.StarAdj x y) hc p
    rcases hR with ⟨pD, hdD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
    · have pτWithin := occupiedPathWithin_transfer pD (fun z hz => heq z hz)
      have pτ := pathWithin_forget pτWithin
      have hcol : ∀ z, σ (d.1, d.2.1, z) = τ (d.1, d.2.1, z) := by
        intro z
        exact heq (d.1, d.2.1, z) (by simpa [squareOfCube] using hdD)
      refine ⟨d, ?_, occupiedTail_transfer hcol htail⟩
      exact pτ
    · have houtside := separated_exit_outside D hsep hqD hyD hqy.2.2
      have pτWithin := occupiedPathWithin_transfer pD (fun z hz => heq z hz)
      have pτ := pathWithin_forget pτWithin
      have hqEq := heq q hqD
      have hYBase := hout y houtside
      have hqτ : τ q = true := by rw [← hqEq]; exact hqy.1
      have hyτ : τ y = true := hYBase.2.trans (hYBase.1.symm.trans hqy.2.1)
      have edgeτ : τ q = true ∧ τ y = true ∧ TiltedIsing.StarAdj q y :=
        ⟨hqτ, hyτ, hqy.2.2⟩
      have p' : OccupiedPath τ c y := Relation.ReflTransGen.tail pτ edgeτ
      have hbaseTrue : sosSpin h y = true := hYBase.1.symm.trans hqy.2.1
      have hbaseTail := sosSpin_occupiedTail h hbaseTrue
      have hcol : ∀ z, sosSpin h (y.1, y.2.1, z) = τ (y.1, y.2.1, z) := by
        intro z
        have ho := hout (y.1, y.2.1, z) (by simpa [squareOfCube] using houtside)
        exact ho.2.symm
      exact ⟨y, p', occupiedTail_transfer hcol hbaseTail⟩
  · rintro ⟨d, p, htail⟩
    have hR := splitPathAtExit (R := fun x y => τ x = true ∧ τ y = true ∧
      TiltedIsing.StarAdj x y) hc p
    rcases hR with ⟨pD, hdD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
    · have pσWithin := occupiedPathWithin_transfer pD (fun z hz => (heq z hz).symm)
      have pσ := pathWithin_forget pσWithin
      have hcol : ∀ z, τ (d.1, d.2.1, z) = σ (d.1, d.2.1, z) := by
        intro z
        exact (heq (d.1, d.2.1, z) (by simpa [squareOfCube] using hdD)).symm
      refine ⟨d, ?_, occupiedTail_transfer hcol htail⟩
      exact pσ
    · have houtside := separated_exit_outside D hsep hqD hyD hqy.2.2
      have pσWithin := occupiedPathWithin_transfer pD (fun z hz => (heq z hz).symm)
      have pσ := pathWithin_forget pσWithin
      have hqEq := (heq q hqD).symm
      have hYBase := hout y houtside
      have hqσ : σ q = true := by rw [← hqEq]; exact hqy.1
      have hyσ : σ y = true := hYBase.1.trans (hYBase.2.symm.trans hqy.2.1)
      have edgeσ : σ q = true ∧ σ y = true ∧ TiltedIsing.StarAdj q y :=
        ⟨hqσ, hyσ, hqy.2.2⟩
      have p' : OccupiedPath σ c y := Relation.ReflTransGen.tail pσ edgeσ
      have hbaseTrue : sosSpin h y = true := hYBase.2.symm.trans hqy.2.1
      have hbaseTail := sosSpin_occupiedTail h hbaseTrue
      have hcol : ∀ z, σ (y.1, y.2.1, z) = sosSpin h (y.1, y.2.1, z) := by
        intro z
        have ho := hout (y.1, y.2.1, z) (by simpa [squareOfCube] using houtside)
        exact ho.1
      exact ⟨y, p', occupiedTail_transfer (fun z => (hcol z).symm) hbaseTail⟩


/-- First-exit transfer for vacant paths, under agreement on one support and agreement with
the SOS graph away from every support (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem firstExit_vacantPath_iff {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (hsep : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j,
      ¬ (x = y ∨ SqStarAdj x y)) (i : Fin k) (σ τ : Cube → Bool) {c : Cube}
    (hc : squareOfCube c ∈ D i)
    (heq : ∀ q, squareOfCube q ∈ D i → σ q = τ q)
    (hout : ∀ q, (∀ j, squareOfCube q ∉ D j) →
      σ q = sosSpin h q ∧ τ q = sosSpin h q) :
    (∃ d, VacantPath σ c d ∧ InVacantUpperTail σ d) ↔
      (∃ d, VacantPath τ c d ∧ InVacantUpperTail τ d) := by
  constructor
  · rintro ⟨d, p, htail⟩
    have hR := splitPathAtExit (R := fun x y => σ x = false ∧ σ y = false ∧
      TiltedIsing.StarAdj x y) hc p
    rcases hR with ⟨pD, hdD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
    · have pτWithin := vacantPathWithin_transfer pD (fun z hz => heq z hz)
      have pτ := pathWithin_forget pτWithin
      have hcol : ∀ z, σ (d.1, d.2.1, z) = τ (d.1, d.2.1, z) := by
        intro z
        exact heq (d.1, d.2.1, z) (by simpa [squareOfCube] using hdD)
      refine ⟨d, ?_, vacantTail_transfer hcol htail⟩
      exact pτ
    · have houtside := separated_exit_outside D hsep hqD hyD hqy.2.2
      have pτWithin := vacantPathWithin_transfer pD (fun z hz => heq z hz)
      have pτ := pathWithin_forget pτWithin
      have hqEq := heq q hqD
      have hYBase := hout y houtside
      have hqτ : τ q = false := by rw [← hqEq]; exact hqy.1
      have hyτ : τ y = false := hYBase.2.trans (hYBase.1.symm.trans hqy.2.1)
      have edgeτ : τ q = false ∧ τ y = false ∧ TiltedIsing.StarAdj q y :=
        ⟨hqτ, hyτ, hqy.2.2⟩
      have p' : VacantPath τ c y := Relation.ReflTransGen.tail pτ edgeτ
      have hbaseFalse : sosSpin h y = false := hYBase.1.symm.trans hqy.2.1
      have hbaseTail := sosSpin_vacantTail h hbaseFalse
      have hcol : ∀ z, sosSpin h (y.1, y.2.1, z) = τ (y.1, y.2.1, z) := by
        intro z
        have ho := hout (y.1, y.2.1, z) (by simpa [squareOfCube] using houtside)
        exact ho.2.symm
      exact ⟨y, p', vacantTail_transfer hcol hbaseTail⟩
  · rintro ⟨d, p, htail⟩
    have hR := splitPathAtExit (R := fun x y => τ x = false ∧ τ y = false ∧
      TiltedIsing.StarAdj x y) hc p
    rcases hR with ⟨pD, hdD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
    · have pσWithin := vacantPathWithin_transfer pD (fun z hz => (heq z hz).symm)
      have pσ := pathWithin_forget pσWithin
      have hcol : ∀ z, τ (d.1, d.2.1, z) = σ (d.1, d.2.1, z) := by
        intro z
        exact (heq (d.1, d.2.1, z) (by simpa [squareOfCube] using hdD)).symm
      refine ⟨d, ?_, vacantTail_transfer hcol htail⟩
      exact pσ
    · have houtside := separated_exit_outside D hsep hqD hyD hqy.2.2
      have pσWithin := vacantPathWithin_transfer pD (fun z hz => (heq z hz).symm)
      have pσ := pathWithin_forget pσWithin
      have hqEq := (heq q hqD).symm
      have hYBase := hout y houtside
      have hqσ : σ q = false := by rw [← hqEq]; exact hqy.1
      have hyσ : σ y = false := hYBase.1.trans (hYBase.2.symm.trans hqy.2.1)
      have edgeσ : σ q = false ∧ σ y = false ∧ TiltedIsing.StarAdj q y :=
        ⟨hqσ, hyσ, hqy.2.2⟩
      have p' : VacantPath σ c y := Relation.ReflTransGen.tail pσ edgeσ
      have hbaseFalse : sosSpin h y = false := hYBase.2.symm.trans hqy.2.1
      have hbaseTail := sosSpin_vacantTail h hbaseFalse
      have hcol : ∀ z, σ (y.1, y.2.1, z) = sosSpin h (y.1, y.2.1, z) := by
        intro z
        have ho := hout (y.1, y.2.1, z) (by simpa [squareOfCube] using houtside)
        exact ho.1
      exact ⟨y, p', vacantTail_transfer (fun z => (hcol z).symm) hbaseTail⟩



/-- An admissible plane modification of the SOS graph with exact support `D`
(Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
def IsPlaneModification (I : Cube → Bool) (h : Square → ℤ) (D : Finset Square) : Prop :=
  IsAdmissiblePreimage I h ∧ PlaneDiffSupport I h = (D : Set Square)

/-- Supports are pairwise disjoint and have no square `∗`-adjacency between them
(Lemma 2.11 [`lem:polymer-factorization`]). -/
def PairwiseSeparatedSupports {k : ℕ} (D : Fin k → Finset Square) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, ¬ (x = y ∨ SqStarAdj x y)

private theorem combinePatches_on_support {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hsep : PairwiseSeparatedSupports D) {i : Fin k} {c : Cube}
    (hc : squareOfCube c ∈ D i) : combinePatches h D I c = I i c := by
  classical
  unfold combinePatches
  by_cases he : ∃ j, squareOfCube c ∈ D j
  · simp only [dif_pos he]
    have hj : squareOfCube c ∈ D (Classical.choose he) := Classical.choose_spec he
    have hchoose : Classical.choose he = i := by
      by_contra hne
      exact hsep (Classical.choose he) i hne (squareOfCube c) hj
        (squareOfCube c) hc (Or.inl rfl)
    rw [hchoose]
  · exact False.elim (he ⟨i, hc⟩)

private theorem combinePatches_eq_reference {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool) (c : Cube)
    (hc : ∀ i, squareOfCube c ∉ D i) : combinePatches h D I c = sosSpin h c := by
  classical
  unfold combinePatches
  have hn : ¬ ∃ i, squareOfCube c ∈ D i := by
    rintro ⟨i, hi⟩
    exact hc i hi
  simp [hn]

private theorem planeModification_eq_reference {I : Cube → Bool} {h : Square → ℤ}
    {D : Finset Square} (hI : IsPlaneModification I h D) {c : Cube}
    (hc : squareOfCube c ∉ D) : I c = sosSpin h c := by
  have hnot : squareOfCube c ∉ PlaneDiffSupport I h := by
    rw [hI.2]
    exact hc
  have hcol : column I (squareOfCube c) = column (sosSpin h) (squareOfCube c) := by
    by_contra hn
    exact hnot hn
  have hp := congrFun hcol c.2.2
  simpa [column, fiber, setCubeCoord, squareOfCube] using hp

/-- The plane no-bubble first-exit result. For a finite family of finite, `∗`-connected,
pairwise separated supports and admissible modifications, each same-sign cube in a support
reaches its required end in the combined configuration exactly when it does in the isolated
modification (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_noBubbleFirstExit {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hconnected : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsPlaneModification (I i) h (D i)) :
    (∀ i c, squareOfCube c ∈ D i →
      ((∃ d, OccupiedPath (combinePatches h D I) c d ∧
          InOccupiedLowerTail (combinePatches h D I) d) ↔
        (∃ d, OccupiedPath (I i) c d ∧ InOccupiedLowerTail (I i) d)) ∧
      ((∃ d, VacantPath (combinePatches h D I) c d ∧
          InVacantUpperTail (combinePatches h D I) d) ↔
        (∃ d, VacantPath (I i) c d ∧ InVacantUpperTail (I i) d))) ∧
    PlaneNoBubble (combinePatches h D I) := by
  classical
  have hpaths :
      ∀ i c, squareOfCube c ∈ D i →
        ((∃ d, OccupiedPath (combinePatches h D I) c d ∧
            InOccupiedLowerTail (combinePatches h D I) d) ↔
          (∃ d, OccupiedPath (I i) c d ∧ InOccupiedLowerTail (I i) d)) ∧
        ((∃ d, VacantPath (combinePatches h D I) c d ∧
            InVacantUpperTail (combinePatches h D I) d) ↔
          (∃ d, VacantPath (I i) c d ∧ InVacantUpperTail (I i) d)) := by
    intro i c hc
    have heq : ∀ q, squareOfCube q ∈ D i → combinePatches h D I q = I i q :=
      fun q hq => combinePatches_on_support h D I hsep hq
    have hout : ∀ q, (∀ j, squareOfCube q ∉ D j) →
        combinePatches h D I q = sosSpin h q ∧ I i q = sosSpin h q := by
      intro q hq
      exact ⟨combinePatches_eq_reference h D I q hq,
        planeModification_eq_reference (hpatch i) (hq i)⟩
    let DS : Fin k → Set Square := fun j => D j
    have hsepSet : ∀ i j, i ≠ j → ∀ x ∈ DS i, ∀ y ∈ DS j,
        ¬ (x = y ∨ SqStarAdj x y) := by
      intro i j hij x hx y hy
      exact hsep i j hij x (by simpa [DS] using hx) y (by simpa [DS] using hy)
    have heqSet : ∀ q, squareOfCube q ∈ DS i → combinePatches h D I q = I i q := by
      intro q hq
      exact heq q (by simpa [DS] using hq)
    have houtSet : ∀ q, (∀ j, squareOfCube q ∉ DS j) →
        combinePatches h D I q = sosSpin h q ∧ I i q = sosSpin h q := by
      intro q hq
      apply hout q
      intro j hj
      exact hq j (by simpa [DS] using hj)
    exact ⟨firstExit_occupiedPath_iff h DS hsepSet i _ _ hc heqSet houtSet,
      firstExit_vacantPath_iff h DS hsepSet i _ _ hc heqSet houtSet⟩
  have hpatchNB (i : Fin k) : PlaneNoBubble (I i) :=
    ((admissibleOneStep_iff_planeNoBubble (I i)).mp ((hpatch i).1.1)).1
  have hcombined : PlaneNoBubble (combinePatches h D I) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases hx : ∃ i, x ∈ D i
      · obtain ⟨i, hi⟩ := hx
        have hcolumn : column (combinePatches h D I) x = column (I i) x := by
          funext z
          change combinePatches h D I (x.1, x.2, z) = I i (x.1, x.2, z)
          exact combinePatches_on_support h D I hsep
            (c := (x.1, x.2, z)) (by simpa [squareOfCube] using hi)
        rw [hcolumn]
        exact (hpatchNB i).1 x
      · have hcolumn : column (combinePatches h D I) x = column (sosSpin h) x := by
          funext z
          apply combinePatches_eq_reference h D I (x.1, x.2, z)
          intro i hi
          exact hx ⟨i, hi⟩
        rw [hcolumn]
        exact sosSpin_hasVerticalEnds h x
    · intro c hc
      by_cases hinside : ∃ i, squareOfCube c ∈ D i
      · obtain ⟨i, hi⟩ := hinside
        have hpatchEq := combinePatches_on_support h D I hsep hi
        have hI : I i c = true := by rw [← hpatchEq]; exact hc
        obtain ⟨d, hp, ht⟩ := (hpatchNB i).2.1 c hI
        exact (hpaths i c hi).1.mpr ⟨d, hp, ht⟩
      · have href : combinePatches h D I c = sosSpin h c := by
          apply combinePatches_eq_reference h D I c
          intro i hi
          exact hinside ⟨i, hi⟩
        have hsos : sosSpin h c = true := href.symm.trans hc
        have ht := sosSpin_occupiedTail h hsos
        have hcolumn : ∀ z,
            sosSpin h (c.1, c.2.1, z) = combinePatches h D I (c.1, c.2.1, z) := by
          intro z
          have houtside : ∀ i, squareOfCube (c.1, c.2.1, z) ∉ D i := by
            intro i hi
            have hsquare : squareOfCube (c.1, c.2.1, z) = squareOfCube c := by
              simp [squareOfCube]
            exact hinside ⟨i, hsquare ▸ hi⟩
          exact (combinePatches_eq_reference h D I _ houtside).symm
        exact ⟨c, Relation.ReflTransGen.refl,
          occupiedTail_transfer hcolumn ht⟩
    · intro c hc
      have hfalse : combinePatches h D I c = false := hc
      have hnot : ¬ combinePatches h D I c = true := by
        rw [hfalse]
        decide
      by_cases hinside : ∃ i, squareOfCube c ∈ D i
      · obtain ⟨i, hi⟩ := hinside
        have hpatchEq := combinePatches_on_support h D I hsep hi
        have hI : I i c = false := by
          cases h : I i c with
          | false => rfl
          | true => exact False.elim (hnot (hpatchEq.trans h))
        obtain ⟨d, hp, ht⟩ := (hpatchNB i).2.2 c hI
        exact (hpaths i c hi).2.mpr ⟨d, hp, ht⟩
      · have href : combinePatches h D I c = sosSpin h c := by
          apply combinePatches_eq_reference h D I c
          intro i hi
          exact hinside ⟨i, hi⟩
        have hsos : sosSpin h c = false := by
          cases hh : sosSpin h c with
          | false => rfl
          | true => exact False.elim (hnot (href.trans hh))
        have ht := sosSpin_vacantTail h hsos
        have hcolumn : ∀ z,
            sosSpin h (c.1, c.2.1, z) = combinePatches h D I (c.1, c.2.1, z) := by
          intro z
          have houtside : ∀ i, squareOfCube (c.1, c.2.1, z) ∉ D i := by
            intro i hi
            have hsquare : squareOfCube (c.1, c.2.1, z) = squareOfCube c := by
              simp [squareOfCube]
            exact hinside ⟨i, hsquare ▸ hi⟩
          exact (combinePatches_eq_reference h D I _ houtside).symm
        exact ⟨c, Relation.ReflTransGen.refl,
          vacantTail_transfer hcolumn ht⟩
  exact ⟨hpaths, hcombined⟩

/-- A lifted square support on the torus is invariant under both transverse periods
(Lemma 2.11 [`lem:polymer-factorization`]). -/
def TorusPeriodicSupport (n : ℕ+) (D : Set Square) : Prop :=
  (∀ x : Square, D (x.1 + ((n : ℕ) : ℤ), x.2) ↔ D x) ∧
  (∀ x : Square, D (x.1, x.2 + ((n : ℕ) : ℤ)) ↔ D x)

/-- One adjacency step in the quotient square torus, expressed on the periodic cover. -/
def TorusSupportStep (n : ℕ+) (x y : Square) : Prop :=
  ∃ a b : ℤ,
    SqStarAdj x (y.1 + ((n : ℕ) : ℤ) * a, y.2 + ((n : ℕ) : ℤ) * b)

/-- Connectivity of a lifted support modulo the two torus periods. -/
def TorusSupportPath (n : ℕ+) (D : Set Square) (x y : Square) : Prop :=
  Relation.ReflTransGen (fun a b => D a ∧ D b ∧ TorusSupportStep n a b) x y

/-- A support is connected as a subset of the square torus. -/
def TorusConnectedSupport (n : ℕ+) (D : Set Square) : Prop :=
  ∀ x y, D x → D y → TorusSupportPath n D x y

/-- Distinct supports have disjoint, non-adjacent lifts, which is the quotient-torus
incompatibility condition (Lemma 2.11 [`lem:polymer-factorization`]). -/
def TorusPairwiseSeparatedSupports {k : ℕ} (D : Fin k → Set Square) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, ¬ (x = y ∨ SqStarAdj x y)

/-- An admissible modification of the reference SOS graph whose exact lifted defect support is
`D`; periodicity of `D` makes this a torus support (Lemma 2.11 [`lem:polymer-factorization`]). -/
def IsTorusModification (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : Cube → Bool)
    (h : Square → ℤ) (D : Set Square) : Prop :=
  I ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
  TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M I ∧
  (∀ x, charge (fiber 2 I (x.1, x.2, 0)) = h x) ∧
  PlaneDiffSupport I h = D

/-- Combine torus patches using their unique support at each lifted square. -/
noncomputable def combineTorusPatches {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool) (c : Cube) : Bool := by
  classical
  exact if hx : ∃ i, D i (squareOfCube c) then I (Classical.choose hx) c else sosSpin h c

private theorem combineTorusPatches_on_support {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hsep : TorusPairwiseSeparatedSupports D) {i : Fin k} {c : Cube}
    (hc : D i (squareOfCube c)) : combineTorusPatches h D I c = I i c := by
  classical
  unfold combineTorusPatches
  by_cases he : ∃ j, D j (squareOfCube c)
  · simp only [dif_pos he]
    have hj : D (Classical.choose he) (squareOfCube c) := Classical.choose_spec he
    have hchoose : Classical.choose he = i := by
      by_contra hne
      exact hsep (Classical.choose he) i hne (squareOfCube c) hj
        (squareOfCube c) hc (Or.inl rfl)
    rw [hchoose]
  · exact False.elim (he ⟨i, hc⟩)

private theorem combineTorusPatches_eq_reference {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool) (c : Cube)
    (hc : ∀ i, ¬ D i (squareOfCube c)) :
    combineTorusPatches h D I c = sosSpin h c := by
  classical
  unfold combineTorusPatches
  have hn : ¬ ∃ i, D i (squareOfCube c) := by
    rintro ⟨i, hi⟩
    exact hc i hi
  simp [hn]

private theorem torusModification_eq_reference {I : Cube → Bool} {h : Square → ℤ}
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {D : Set Square}
    (hI : IsTorusModification n Θ₁ Θ₂ M I h D) {c : Cube}
    (hc : ¬ D (squareOfCube c)) : I c = sosSpin h c := by
  have hnot : squareOfCube c ∉ PlaneDiffSupport I h := by
    rw [hI.2.2.2]
    exact hc
  have hcol : column I (squareOfCube c) = column (sosSpin h) (squareOfCube c) := by
    change ¬ (column I (squareOfCube c) ≠ column (sosSpin h) (squareOfCube c)) at hnot
    by_contra hn
    exact hnot hn
  have hp := congrFun hcol c.2.2
  simpa [column, fiber, setCubeCoord, squareOfCube] using hp

private theorem bottomSlab_downward {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {x y z z' : ℤ}
    (hzz : z' ≤ z) (hz : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x, y, z)) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x, y, z') := by
  unfold TiltedIsing.InBottomSlab at *
  have hcast : (z' : ℝ) ≤ z := by exact_mod_cast hzz
  linarith

private theorem topSlab_upward {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {x y z z' : ℤ}
    (hzz : z ≤ z') (hz : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x, y, z)) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x, y, z') := by
  unfold TiltedIsing.InTopSlab at *
  have hcast : (z : ℝ) ≤ z' := by exact_mod_cast hzz
  linarith

private theorem bottomSlab_tail_of_tiltedConfigs {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) {d : Cube}
    (hd : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d) : InOccupiedLowerTail σ d := by
  have hcfg := hσ
  simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hcfg
  rcases hcfg with ⟨_hperiod, hbottom, _htop⟩
  refine ⟨(d.1, d.2.1), d.2.2 + 1, rfl, rfl, by omega, ?_⟩
  intro z hz
  have hzd : z ≤ d.2.2 := by omega
  have hslab : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (d.1, d.2.1, z) :=
    bottomSlab_downward hzd hd
  exact hbottom _ hslab

private theorem topSlab_tail_of_tiltedConfigs {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) {d : Cube}
    (hd : TiltedIsing.InTopSlab n Θ₁ Θ₂ M d) : InVacantUpperTail σ d := by
  have hcfg := hσ
  simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hcfg
  rcases hcfg with ⟨_hperiod, _hbottom, htop⟩
  refine ⟨(d.1, d.2.1), d.2.2, rfl, rfl, le_rfl, ?_⟩
  intro z hz
  have hslab : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (d.1, d.2.1, z) :=
    topSlab_upward hz hd
  exact htop _ hslab

private theorem starAdj_verticalUp (x : Square) (z : ℤ) :
    TiltedIsing.StarAdj (x.1, x.2, z) (x.1, x.2, z + 1) := by
  constructor
  · intro he
    have hz := congrArg (fun c : Cube => c.2.2) he
    simp at hz
  · simp [TiltedIsing.StarAdj]

private theorem starAdj_symmetric {a b : Cube} (hab : TiltedIsing.StarAdj a b) :
    TiltedIsing.StarAdj b a := by
  rcases hab with ⟨hne, hdist⟩
  refine ⟨hne.symm, ?_⟩
  nlinarith [hdist]

private theorem sameSpinVerticalPathUp (σ : Cube → Bool) (x : Square) (s : Bool)
    (lo hi : ℤ) (hlo : lo ≤ hi)
    (hspin : ∀ z, lo ≤ z → z ≤ hi → σ (x.1, x.2, z) = s) :
    Relation.ReflTransGen
      (fun a b => σ a = s ∧ σ b = s ∧ TiltedIsing.StarAdj a b)
      (x.1, x.2, lo) (x.1, x.2, hi) := by
  let k : ℕ := (hi - lo).toNat
  have hk : (k : ℤ) = hi - lo := by
    dsimp [k]
    exact Int.toNat_of_nonneg (by omega)
  have heq : lo + (k : ℤ) = hi := by omega
  have hpath : ∀ k : ℕ,
      (∀ j : ℕ, j ≤ k → σ (x.1, x.2, lo + (j : ℤ)) = s) →
      Relation.ReflTransGen
        (fun a b => σ a = s ∧ σ b = s ∧ TiltedIsing.StarAdj a b)
        (x.1, x.2, lo) (x.1, x.2, lo + (k : ℤ)) := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using (Relation.ReflTransGen.refl :
          Relation.ReflTransGen
            (fun a b => σ a = s ∧ σ b = s ∧ TiltedIsing.StarAdj a b)
            (x.1, x.2, lo) (x.1, x.2, lo))
    | succ k ih =>
        intro hvalues
        have hprev : ∀ j : ℕ, j ≤ k → σ (x.1, x.2, lo + (j : ℤ)) = s := by
          intro j hj
          exact hvalues j (by omega)
        have hp := ih hprev
        have hlast := hvalues k (by omega)
        have hnext := hvalues (k + 1) (by omega)
        have hstep : TiltedIsing.StarAdj
            (x.1, x.2, lo + (k : ℤ)) (x.1, x.2, lo + ((k + 1 : ℕ) : ℤ)) := by
          simpa only [Nat.cast_succ, Int.ofNat_one, add_assoc] using
            starAdj_verticalUp x (lo + (k : ℤ))
        exact Relation.ReflTransGen.tail hp ⟨hlast, hnext, hstep⟩
  have hvalues : ∀ j : ℕ, j ≤ k → σ (x.1, x.2, lo + (j : ℤ)) = s := by
    intro j hj
    apply hspin
    · omega
    · rw [← heq]
      omega
  have hp := hpath k hvalues
  simpa [heq] using hp

private theorem reverseSameSpinPath {σ : Cube → Bool} {s : Bool} {a b : Cube}
    (p : Relation.ReflTransGen
      (fun x y => σ x = s ∧ σ y = s ∧ TiltedIsing.StarAdj x y) a b) :
    Relation.ReflTransGen
      (fun x y => σ x = s ∧ σ y = s ∧ TiltedIsing.StarAdj x y) b a := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih =>
      exact Relation.ReflTransGen.head
        ⟨hxy.2.1, hxy.1, starAdj_symmetric hxy.2.2⟩ ih

private theorem sameSpinVerticalPathDown (σ : Cube → Bool) (x : Square) (s : Bool)
    (lo hi : ℤ) (hlo : lo ≤ hi)
    (hspin : ∀ z, lo ≤ z → z ≤ hi → σ (x.1, x.2, z) = s) :
    Relation.ReflTransGen
      (fun a b => σ a = s ∧ σ b = s ∧ TiltedIsing.StarAdj a b)
      (x.1, x.2, hi) (x.1, x.2, lo) := by
  exact reverseSameSpinPath (sameSpinVerticalPathUp σ x s lo hi hlo hspin)

private theorem exists_bottomSlab_below (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (x : Square)
    (R : ℤ) : ∃ z : ℤ, z ≤ R ∧ TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x.1, x.2, z) := by
  let bound : ℝ := -(M : ℝ) -
    ((((Θ₁ : ℕ) : ℝ) * ((x.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((x.2 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) - 1 / 2
  let z : ℤ := min R (Int.floor bound - 1)
  have hzR : z ≤ R := min_le_left _ _
  have hzbound : (z : ℝ) < bound := by
    have hmin : z ≤ Int.floor bound - 1 := min_le_right _ _
    have hfloor : (Int.floor bound : ℝ) ≤ bound := Int.floor_le bound
    have hzmin : (z : ℝ) ≤ (Int.floor bound : ℝ) - 1 := by exact_mod_cast hmin
    have hsub : (Int.floor bound : ℝ) - 1 < (Int.floor bound : ℝ) := by linarith
    exact hzmin.trans_lt (hsub.trans_le hfloor)
  refine ⟨z, hzR, ?_⟩
  unfold TiltedIsing.InBottomSlab
  dsimp [bound] at hzbound
  linarith

private theorem exists_topSlab_above (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (x : Square)
    (R : ℤ) : ∃ z : ℤ, R ≤ z ∧ TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x.1, x.2, z) := by
  let bound : ℝ := (M : ℝ) -
    ((((Θ₁ : ℕ) : ℝ) * ((x.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((x.2 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) - 1 / 2
  let z : ℤ := max R (Int.floor bound + 2)
  have hzR : R ≤ z := le_max_left _ _
  have hzbound : bound < (z : ℝ) := by
    have hfloor : bound < (Int.floor bound : ℝ) + 2 := by
      have hfloor' := Int.floor_le_iff.mp
        (show Int.floor bound ≤ Int.floor bound + 1 by omega)
      have hcast : ((Int.floor bound + 1 : ℤ) : ℝ) + 1 =
          (Int.floor bound : ℝ) + 2 := by
        simp only [Int.cast_add, Int.cast_one]
        ring
      rw [hcast] at hfloor'
      exact hfloor'
    have hmax : Int.floor bound + 2 ≤ z := by dsimp [z]; exact le_max_right _ _
    exact hfloor.trans_le (by exact_mod_cast hmax)
  refine ⟨z, hzR, ?_⟩
  unfold TiltedIsing.InTopSlab
  dsimp [bound] at hzbound
  linarith

/-- An occupied path ending in the lower vertical tail can be continued to the bottom slab. -/
theorem occupiedTailPath_to_bottomSlab {σ : Cube → Bool} {c d : Cube}
    (p : OccupiedPath σ c d) (htail : InOccupiedLowerTail σ d)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    ∃ e, OccupiedPath σ c e ∧ TiltedIsing.InBottomSlab n Θ₁ Θ₂ M e := by
  rcases htail with ⟨x, L, hx, hy, hbelow, htrue⟩
  obtain ⟨z, hzR, hzslab⟩ := exists_bottomSlab_below n Θ₁ Θ₂ M x d.2.2
  have hcoords : d = (x.1, x.2, d.2.2) := by
    rcases d with ⟨a, b, q⟩
    simp_all
  have hvertical : OccupiedPath σ d (x.1, x.2, z) := by
    rw [hcoords]
    apply sameSpinVerticalPathDown σ x true z (d.2.2) hzR
    intro q hqz hzd
    exact htrue q (by omega)
  exact ⟨(x.1, x.2, z), Relation.ReflTransGen.trans p hvertical, hzslab⟩

/-- A vacant path ending in the upper vertical tail can be continued to the top slab. -/
theorem vacantTailPath_to_topSlab {σ : Cube → Bool} {c d : Cube}
    (p : VacantPath σ c d) (htail : InVacantUpperTail σ d)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    ∃ e, VacantPath σ c e ∧ TiltedIsing.InTopSlab n Θ₁ Θ₂ M e := by
  rcases htail with ⟨x, R, hx, hy, habove, hfalse⟩
  obtain ⟨z, hzR, hzslab⟩ := exists_topSlab_above n Θ₁ Θ₂ M x d.2.2
  have hcoords : d = (x.1, x.2, d.2.2) := by
    rcases d with ⟨a, b, q⟩
    simp_all
  have hvertical : VacantPath σ d (x.1, x.2, z) := by
    rw [hcoords]
    change Relation.ReflTransGen
      (fun a b => σ a = false ∧ σ b = false ∧ TiltedIsing.StarAdj a b)
      (x.1, x.2, d.2.2) (x.1, x.2, z)
    apply sameSpinVerticalPathUp σ x false (d.2.2) z (by omega)
    intro q hqz hzq
    exact hfalse q (by omega)
  exact ⟨(x.1, x.2, z), Relation.ReflTransGen.trans p hvertical, hzslab⟩

/-- For a tilted torus configuration, reaching the bottom slab is equivalent to reaching the
lower tail. -/
theorem occupiedSlabPath_iff_tail {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (c : Cube) :
    (∃ d, OccupiedPath σ c d ∧ TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d) ↔
      ∃ d, OccupiedPath σ c d ∧ InOccupiedLowerTail σ d := by
  constructor
  · rintro ⟨d, hp, hslab⟩
    exact ⟨d, hp, bottomSlab_tail_of_tiltedConfigs hσ hslab⟩
  · rintro ⟨d, hp, htail⟩
    exact occupiedTailPath_to_bottomSlab hp htail n Θ₁ Θ₂ M

/-- For a tilted torus configuration, reaching the top slab is equivalent to reaching the upper
tail. -/
theorem vacantSlabPath_iff_tail {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (c : Cube) :
    (∃ d, VacantPath σ c d ∧ TiltedIsing.InTopSlab n Θ₁ Θ₂ M d) ↔
      ∃ d, VacantPath σ c d ∧ InVacantUpperTail σ d := by
  constructor
  · rintro ⟨d, hp, hslab⟩
    exact ⟨d, hp, topSlab_tail_of_tiltedConfigs hσ hslab⟩
  · rintro ⟨d, hp, htail⟩
    exact vacantTailPath_to_topSlab hp htail n Θ₁ Θ₂ M

private theorem combineTorusPatches_mem_tiltedConfigs {k : ℕ} (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (h : Square → ℤ) (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) :
    combineTorusPatches h D I ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  classical
  have hb := hbase
  simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hb
  rcases hb with ⟨hbper, hbbottom, hbtop⟩
  have hiper : ∀ i c,
      I i (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = I i c ∧
      I i (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = I i c := by
    intro i c
    have hi := (hpatch i).1
    simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hi
    exact hi.1 c
  have hfirst : ∀ c,
      combineTorusPatches h D I
        (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        combineTorusPatches h D I c := by
    intro c
    let c' : Cube :=
      (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ))
    have hD (i : Fin k) :
        D i (squareOfCube c') ↔ D i (squareOfCube c) := by
      simpa [c', squareOfCube] using (hperiod i).1 (squareOfCube c)
    by_cases he : ∃ i, D i (squareOfCube c)
    · obtain ⟨i, hi⟩ := he
      have hi' : D i (squareOfCube c') := (hD i).2 hi
      rw [combineTorusPatches_on_support h D I hsep hi',
        combineTorusPatches_on_support h D I hsep hi]
      exact (hiper i c).1
    · have he' : ∀ i, ¬ D i (squareOfCube c') := by
        intro i hi
        exact he ⟨i, (hD i).1 hi⟩
      rw [combineTorusPatches_eq_reference h D I c' he',
        combineTorusPatches_eq_reference h D I c (by simpa using he)]
      exact (hbper c).1
  have hsecond : ∀ c,
      combineTorusPatches h D I
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        combineTorusPatches h D I c := by
    intro c
    let c' : Cube :=
      (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ))
    have hD (i : Fin k) :
        D i (squareOfCube c') ↔ D i (squareOfCube c) := by
      simpa [c', squareOfCube] using (hperiod i).2 (squareOfCube c)
    by_cases he : ∃ i, D i (squareOfCube c)
    · obtain ⟨i, hi⟩ := he
      have hi' : D i (squareOfCube c') := (hD i).2 hi
      rw [combineTorusPatches_on_support h D I hsep hi',
        combineTorusPatches_on_support h D I hsep hi]
      exact (hiper i c).2
    · have he' : ∀ i, ¬ D i (squareOfCube c') := by
        intro i hi
        exact he ⟨i, (hD i).1 hi⟩
      rw [combineTorusPatches_eq_reference h D I c' he',
        combineTorusPatches_eq_reference h D I c (by simpa using he)]
      exact (hbper c).2
  have hbottom : ∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      combineTorusPatches h D I c = true := by
    intro c hc
    by_cases he : ∃ i, D i (squareOfCube c)
    · obtain ⟨i, hi⟩ := he
      rw [combineTorusPatches_on_support h D I hsep hi]
      have hcfg := (hpatch i).1
      simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hcfg
      exact hcfg.2.1 c hc
    · rw [combineTorusPatches_eq_reference h D I c (by simpa using he)]
      exact hbbottom c hc
  have htop : ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      combineTorusPatches h D I c = false := by
    intro c hc
    by_cases he : ∃ i, D i (squareOfCube c)
    · obtain ⟨i, hi⟩ := he
      rw [combineTorusPatches_on_support h D I hsep hi]
      have hcfg := (hpatch i).1
      simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hcfg
      exact hcfg.2.2 c hc
    · rw [combineTorusPatches_eq_reference h D I c (by simpa using he)]
      exact hbtop c hc
  change
    (∀ c, combineTorusPatches h D I
      (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        combineTorusPatches h D I c ∧
      combineTorusPatches h D I
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
          combineTorusPatches h D I c) ∧
      (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
        combineTorusPatches h D I c = true) ∧
      ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
        combineTorusPatches h D I c = false
  exact ⟨fun c => ⟨hfirst c, hsecond c⟩, hbottom, htop⟩

/-- Torus first-exit transfer: for finitely many periodic, torus-connected, pairwise separated
supports and admissible modifications of the SOS graph, a same-sign cube reaches its required
end in the combined configuration exactly when it does in its isolated patch. The periodic lift
allows a support equal to the whole torus (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
private theorem torusFirstExit_tailTransfer {k : ℕ} (n : ℕ+)
    (Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
    (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hconnected : ∀ i, TorusConnectedSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) :
    ∀ i c, D i (squareOfCube c) →
      ((∃ d, OccupiedPath (combineTorusPatches h D I) c d ∧
          InOccupiedLowerTail (combineTorusPatches h D I) d) ↔
        (∃ d, OccupiedPath (I i) c d ∧ InOccupiedLowerTail (I i) d)) ∧
      ((∃ d, VacantPath (combineTorusPatches h D I) c d ∧
          InVacantUpperTail (combineTorusPatches h D I) d) ↔
        (∃ d, VacantPath (I i) c d ∧ InVacantUpperTail (I i) d)) := by
  classical
  intro i c hc
  have heq : ∀ q, D i (squareOfCube q) → combineTorusPatches h D I q = I i q :=
    fun q hq => combineTorusPatches_on_support h D I hsep hq
  have hout : ∀ q, (∀ j, ¬ D j (squareOfCube q)) →
      combineTorusPatches h D I q = sosSpin h q ∧ I i q = sosSpin h q := by
    intro q hq
    exact ⟨combineTorusPatches_eq_reference h D I q hq,
      torusModification_eq_reference (hpatch i) (hq i)⟩
  exact ⟨firstExit_occupiedPath_iff h D hsep i _ _ hc heq hout,
    firstExit_vacantPath_iff h D hsep i _ _ hc heq hout⟩

/-- Torus first-exit transfer: for periodic, torus-connected, pairwise separated defect supports
and admissible torus modifications, each same-sign cube reaches its required slab in the
combined configuration exactly when it does in the isolated patch. Periodic lifts include a
support equal to the whole torus (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_noBubbleFirstExit_torus {k : ℕ} (n : ℕ+)
    (Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
    (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hconnected : ∀ i, TorusConnectedSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) :
    (∀ i c, D i (squareOfCube c) →
      ((∃ d, OccupiedPath (combineTorusPatches h D I) c d ∧
          TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d) ↔
        (∃ d, OccupiedPath (I i) c d ∧
          TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d)) ∧
      ((∃ d, VacantPath (combineTorusPatches h D I) c d ∧
          TiltedIsing.InTopSlab n Θ₁ Θ₂ M d) ↔
        (∃ d, VacantPath (I i) c d ∧
          TiltedIsing.InTopSlab n Θ₁ Θ₂ M d))) ∧
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M (combineTorusPatches h D I) := by
  have hcombined := combineTorusPatches_mem_tiltedConfigs n Θ₁ Θ₂ M h hbase D I
    hperiod hsep hpatch
  have hpaths : ∀ i c, D i (squareOfCube c) →
      ((∃ d, OccupiedPath (combineTorusPatches h D I) c d ∧
          TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d) ↔
        (∃ d, OccupiedPath (I i) c d ∧
          TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d)) ∧
      ((∃ d, VacantPath (combineTorusPatches h D I) c d ∧
          TiltedIsing.InTopSlab n Θ₁ Θ₂ M d) ↔
        (∃ d, VacantPath (I i) c d ∧
          TiltedIsing.InTopSlab n Θ₁ Θ₂ M d)) := by
    intro i c hc
    have htail := torusFirstExit_tailTransfer n Θ₁ Θ₂ M h hbase D I
      hperiod hconnected hsep hpatch i c hc
    have hpatchConfig : I i ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
      (hpatch i).1
    have hoccupied := occupiedSlabPath_iff_tail hcombined c
    have hoccupiedPatch := occupiedSlabPath_iff_tail hpatchConfig c
    have hvacant := vacantSlabPath_iff_tail hcombined c
    have hvacantPatch := vacantSlabPath_iff_tail hpatchConfig c
    exact ⟨hoccupied.trans (htail.1.trans hoccupiedPatch.symm),
      hvacant.trans (htail.2.trans hvacantPatch.symm)⟩
  have hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
      (combineTorusPatches h D I) := by
    intro c
    by_cases hc : combineTorusPatches h D I c = true
    · by_cases hinside : ∃ i, D i (squareOfCube c)
      · obtain ⟨i, hi⟩ := hinside
        have hpatchEq := combineTorusPatches_on_support h D I hsep hi
        have hItrue : I i c = true := by rw [← hpatchEq]; exact hc
        obtain ⟨d, hp, hd⟩ := bubbleFree_occupiedPath (hpatch i).2.1 hItrue
        rcases (hpaths i c hi).1.mpr ⟨d, hp, hd⟩ with ⟨e, pe, he⟩
        have hresult : ∃ e : Cube,
            Relation.ReflTransGen
              (fun a b => TiltedIsing.StarAdj a b ∧
                combineTorusPatches h D I b = combineTorusPatches h D I c) c e ∧
              TiltedIsing.InBottomSlab n Θ₁ Θ₂ M e :=
          ⟨e, occupiedPath_to_bubbleFreePath hc pe, he⟩
        simpa [hc] using hresult
      · have houtside : ∀ j, ¬ D j (squareOfCube c) := by
          intro j hj
          exact hinside ⟨j, hj⟩
        have hEq := combineTorusPatches_eq_reference h D I c houtside
        have hbaseTrue : sosSpin h c = true := hEq.symm.trans hc
        rcases sosSpin_occupiedTail h hbaseTrue with ⟨x, L, hx, hy, hbelow, htrue⟩
        have hcol : ∀ z, sosSpin h (x.1, x.2, z) =
            combineTorusPatches h D I (x.1, x.2, z) := by
          intro z
          have hcube : squareOfCube (x.1, x.2, z) = squareOfCube c := by
            simp [squareOfCube, hx, hy]
          have hout : ∀ j, ¬ D j (squareOfCube (x.1, x.2, z)) := by
            intro j hj
            exact houtside j (by simpa [hcube] using hj)
          exact (combineTorusPatches_eq_reference h D I _ hout).symm
        have htail : InOccupiedLowerTail (combineTorusPatches h D I) c := by
          refine ⟨x, L, hx, hy, hbelow, ?_⟩
          intro z hz
          rw [← hcol z]
          exact htrue z hz
        rcases occupiedTailPath_to_bottomSlab (Relation.ReflTransGen.refl) htail
            n Θ₁ Θ₂ M with ⟨d, hp, hd⟩
        have hresult : ∃ d : Cube,
            Relation.ReflTransGen
              (fun a b => TiltedIsing.StarAdj a b ∧
                combineTorusPatches h D I b = combineTorusPatches h D I c) c d ∧
              TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d :=
          ⟨d, occupiedPath_to_bubbleFreePath hc hp, hd⟩
        simpa [hc] using hresult
    · have hfalse : combineTorusPatches h D I c = false :=
        Bool.eq_false_of_not_eq_true hc
      by_cases hinside : ∃ i, D i (squareOfCube c)
      · obtain ⟨i, hi⟩ := hinside
        have hpatchEq := combineTorusPatches_on_support h D I hsep hi
        have hIfalse : I i c = false := by
          cases h : I i c with
          | false => rfl
          | true => exact False.elim (hc (hpatchEq.trans h))
        obtain ⟨d, hp, hd⟩ := bubbleFree_vacantPath (hpatch i).2.1 hIfalse
        rcases (hpaths i c hi).2.mpr ⟨d, hp, hd⟩ with ⟨e, pe, he⟩
        have hresult : ∃ e : Cube,
            Relation.ReflTransGen
              (fun a b => TiltedIsing.StarAdj a b ∧
                combineTorusPatches h D I b = combineTorusPatches h D I c) c e ∧
              TiltedIsing.InTopSlab n Θ₁ Θ₂ M e :=
          ⟨e, vacantPath_to_bubbleFreePath hfalse pe, he⟩
        simpa [hfalse] using hresult
      · have houtside : ∀ j, ¬ D j (squareOfCube c) := by
          intro j hj
          exact hinside ⟨j, hj⟩
        have hEq := combineTorusPatches_eq_reference h D I c houtside
        have hbaseFalse : sosSpin h c = false := hEq.symm.trans hfalse
        rcases sosSpin_vacantTail h hbaseFalse with ⟨x, R, hx, hy, habove, hfalseTail⟩
        have hcol : ∀ z, sosSpin h (x.1, x.2, z) =
            combineTorusPatches h D I (x.1, x.2, z) := by
          intro z
          have hcube : squareOfCube (x.1, x.2, z) = squareOfCube c := by
            simp [squareOfCube, hx, hy]
          have hout : ∀ j, ¬ D j (squareOfCube (x.1, x.2, z)) := by
            intro j hj
            exact houtside j (by simpa [hcube] using hj)
          exact (combineTorusPatches_eq_reference h D I _ hout).symm
        have htail : InVacantUpperTail (combineTorusPatches h D I) c := by
          refine ⟨x, R, hx, hy, habove, ?_⟩
          intro z hz
          rw [← hcol z]
          exact hfalseTail z hz
        rcases vacantTailPath_to_topSlab (Relation.ReflTransGen.refl) htail
            n Θ₁ Θ₂ M with ⟨d, hp, hd⟩
        have hresult : ∃ d : Cube,
            Relation.ReflTransGen
              (fun a b => TiltedIsing.StarAdj a b ∧
                combineTorusPatches h D I b = combineTorusPatches h D I c) c d ∧
              TiltedIsing.InTopSlab n Θ₁ Θ₂ M d :=
          ⟨d, vacantPath_to_bubbleFreePath hfalse hp, hd⟩
        simpa [hfalse] using hresult
  exact ⟨hpaths, hBubble⟩

end TiltedIsing.Impl.Tetris

end
