-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.PolymerDeletion
public import TiltedIsing.Impl.Tetris.SortingPeriodic

@[expose] public section

namespace TiltedIsing.Impl.Tetris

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

private theorem polymerTorus_bubbleFree_occupiedPath {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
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

private theorem polymerTorus_bubbleFree_vacantPath {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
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

private theorem polymerTorus_occupiedTailPath_to_bottomSlab {σ : Cube → Bool} {c d : Cube}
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

private theorem polymerTorus_vacantTailPath_to_topSlab {σ : Cube → Bool} {c d : Cube}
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

private theorem polymerTorus_occupiedSlabPath_iff_tail {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (c : Cube) :
    (∃ d, OccupiedPath σ c d ∧ TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d) ↔
      ∃ d, OccupiedPath σ c d ∧ InOccupiedLowerTail σ d := by
  constructor
  · rintro ⟨d, hp, hslab⟩
    exact ⟨d, hp, bottomSlab_tail_of_tiltedConfigs hσ hslab⟩
  · rintro ⟨d, hp, htail⟩
    exact polymerTorus_occupiedTailPath_to_bottomSlab hp htail n Θ₁ Θ₂ M

private theorem polymerTorus_vacantSlabPath_iff_tail {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (c : Cube) :
    (∃ d, VacantPath σ c d ∧ TiltedIsing.InTopSlab n Θ₁ Θ₂ M d) ↔
      ∃ d, VacantPath σ c d ∧ InVacantUpperTail σ d := by
  constructor
  · rintro ⟨d, hp, hslab⟩
    exact ⟨d, hp, topSlab_tail_of_tiltedConfigs hσ hslab⟩
  · rintro ⟨d, hp, htail⟩
    exact polymerTorus_vacantTailPath_to_topSlab hp htail n Θ₁ Θ₂ M

private theorem polymerTorusDeletion_sosSpin_occupiedTail (h : Square → ℤ) {c : Cube}
    (hc : sosSpin h c = true) : InOccupiedLowerTail (sosSpin h) c := by
  have hcz : c.2.2 < h (c.1, c.2.1) := by simpa [sosSpin] using hc
  refine ⟨(c.1, c.2.1), h (c.1, c.2.1), rfl, rfl, hcz, ?_⟩
  intro z hz
  simp [sosSpin, hz]

private theorem polymerTorusDeletion_sosSpin_vacantTail (h : Square → ℤ) {c : Cube}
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


/-- Complete a restriction on a periodic lifted support by the reference graph
(Lemma 2.11 [`lem:polymer-factorization`]). -/
noncomputable def isolateTorusPatch (h : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (c : Cube) : Bool := by
  classical
  exact if squareOfCube c ∈ D then σ c else sosSpin h c

/-- Completing a restriction on a periodic support preserves its transverse periods and
slab boundary conditions (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem isolateTorusPatch_mem_tiltedConfigs {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {h : Square → ℤ} {D : Set Square} {σ : Cube → Bool}
    (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (hD : TorusPeriodicSupport n D) :
    isolateTorusPatch h D σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  classical
  rcases hbase with ⟨hbp, hbb, hbt⟩
  rcases hσ with ⟨hσp, hσb, hσt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · have hm : (c.1 + ((n : ℕ) : ℤ), c.2.1) ∈ D ↔ (c.1, c.2.1) ∈ D :=
        hD.1 (c.1, c.2.1)
      change (if (c.1 + ((n : ℕ) : ℤ), c.2.1) ∈ D then
        σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) else
        sosSpin h (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ))) =
        if (c.1, c.2.1) ∈ D then σ c else sosSpin h c
      by_cases hc : (c.1, c.2.1) ∈ D
      · rw [if_pos (hm.mpr hc), if_pos hc]
        exact (hσp c).1
      · rw [if_neg (fun hh => hc (hm.mp hh)), if_neg hc]
        exact (hbp c).1
    · have hm : (c.1, c.2.1 + ((n : ℕ) : ℤ)) ∈ D ↔ (c.1, c.2.1) ∈ D :=
        hD.2 (c.1, c.2.1)
      change (if (c.1, c.2.1 + ((n : ℕ) : ℤ)) ∈ D then
        σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) else
        sosSpin h (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ))) =
        if (c.1, c.2.1) ∈ D then σ c else sosSpin h c
      by_cases hc : (c.1, c.2.1) ∈ D
      · rw [if_pos (hm.mpr hc), if_pos hc]
        exact (hσp c).2
      · rw [if_neg (fun hh => hc (hm.mp hh)), if_neg hc]
        exact (hbp c).2
  · intro c hc
    simp [isolateTorusPatch, hσb c hc, hbb c hc]
  · intro c hc
    simp [isolateTorusPatch, hσt c hc, hbt c hc]

/-- Independent deletion preserves torus no-bubble, with no contractibility requirement
on the chosen support (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem isolateTorusPatch_bubbleFree {k : ℕ} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (h : Square → ℤ) (D : Fin k → Set Square) (σ : Cube → Bool)
    (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hb : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hsupport : PlaneDiffSupport σ h = ⋃ i, D i) (i : Fin k) :
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M (isolateTorusPatch h (D i) σ) := by
  classical
  let τ := isolateTorusPatch h (D i) σ
  have hτ : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    isolateTorusPatch_mem_tiltedConfigs hbase hσ (hperiod i)
  have heq (c : Cube) (hc : squareOfCube c ∈ D i) : σ c = τ c := by
    simp [τ, isolateTorusPatch, hc]
  have hout (c : Cube) (hc : ∀ j, squareOfCube c ∉ D j) :
      σ c = sosSpin h c ∧ τ c = sosSpin h c := by
    refine ⟨eq_sosSpin_of_not_mem_diffSupport ?_, ?_⟩
    · rw [hsupport]
      simpa only [Set.mem_iUnion, not_exists] using hc
    · simp [τ, isolateTorusPatch, hc i]
  change TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M τ
  intro c
  by_cases hc : τ c = true
  · have hp : ∃ d, OccupiedPath τ c d ∧ TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d := by
      apply (polymerTorus_occupiedSlabPath_iff_tail hτ c).mpr
      by_cases hi : squareOfCube c ∈ D i
      · apply (polymerFactorization_tailTransfer h D hsep i σ τ hi heq hout).1.mp
        exact (polymerTorus_occupiedSlabPath_iff_tail hσ c).mp
          (polymerTorus_bubbleFree_occupiedPath hb ((heq c hi).trans hc))
      · have hcol : ∀ z, sosSpin h (c.1, c.2.1, z) = τ (c.1, c.2.1, z) := by
          intro z
          simp [τ, isolateTorusPatch, squareOfCube,
            show (c.1, c.2.1) ∉ D i from hi]
        have href : sosSpin h c = true := by simpa [τ, isolateTorusPatch, hi] using hc
        exact ⟨c, .refl, occupiedTail_transfer hcol (polymerTorusDeletion_sosSpin_occupiedTail h href)⟩
    obtain ⟨d, hd, hs⟩ := hp
    have hresult : ∃ e : Cube, Relation.ReflTransGen
        (fun a b => TiltedIsing.StarAdj a b ∧ τ b = τ c) c e ∧
        TiltedIsing.InBottomSlab n Θ₁ Θ₂ M e :=
      ⟨d, occupiedPath_to_bubbleFreePath hc hd, hs⟩
    simpa [hc] using hresult
  · have hc' : τ c = false := Bool.eq_false_of_not_eq_true hc
    have hp : ∃ d, VacantPath τ c d ∧ TiltedIsing.InTopSlab n Θ₁ Θ₂ M d := by
      apply (polymerTorus_vacantSlabPath_iff_tail hτ c).mpr
      by_cases hi : squareOfCube c ∈ D i
      · apply (polymerFactorization_tailTransfer h D hsep i σ τ hi heq hout).2.mp
        exact (polymerTorus_vacantSlabPath_iff_tail hσ c).mp
          (polymerTorus_bubbleFree_vacantPath hb ((heq c hi).trans hc'))
      · have hcol : ∀ z, sosSpin h (c.1, c.2.1, z) = τ (c.1, c.2.1, z) := by
          intro z
          simp [τ, isolateTorusPatch, squareOfCube,
            show (c.1, c.2.1) ∉ D i from hi]
        have href : sosSpin h c = false := by simpa [τ, isolateTorusPatch, hi] using hc'
        exact ⟨c, .refl, vacantTail_transfer hcol (polymerTorusDeletion_sosSpin_vacantTail h href)⟩
    obtain ⟨d, hd, hs⟩ := hp
    have hresult : ∃ e : Cube, Relation.ReflTransGen
        (fun a b => TiltedIsing.StarAdj a b ∧ τ b = τ c) c e ∧
        TiltedIsing.InTopSlab n Θ₁ Θ₂ M e :=
      ⟨d, vacantPath_to_bubbleFreePath hc' hd, hs⟩
    simpa [hc'] using hresult

/-- Completing the restriction keeps exactly the intersection of the old lifted support
with the chosen support (Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem isolateTorusPatch_support (h : Square → ℤ) (D : Set Square) (σ : Cube → Bool) :
    PlaneDiffSupport (isolateTorusPatch h D σ) h = D ∩ PlaneDiffSupport σ h := by
  classical
  ext x
  by_cases hx : x ∈ D
  · have hcol : column (isolateTorusPatch h D σ) x = column σ x := by
      funext z
      simp [column, fiber, setCubeCoord, isolateTorusPatch, squareOfCube, hx]
    simp [PlaneDiffSupport, hcol, hx]
  · have hcol : column (isolateTorusPatch h D σ) x = column (sosSpin h) x := by
      funext z
      simp [column, fiber, setCubeCoord, isolateTorusPatch, squareOfCube, hx]
    simp [PlaneDiffSupport, hcol, hx]

/-- An admissible preimage on a separated torus union gives admissible isolated
modifications by deletion, also when a support wraps or is the whole torus
(the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_torus_deletion {k : ℕ} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (h : Square → ℤ) (D : Fin k → Set Square) (σ : Cube → Bool)
    (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hσ : IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i)) (i : Fin k) :
    IsTorusModification n Θ₁ Θ₂ M (isolateTorusPatch h (D i) σ) h (D i) := by
  refine ⟨isolateTorusPatch_mem_tiltedConfigs hbase hσ.1 (hperiod i),
    isolateTorusPatch_bubbleFree n Θ₁ Θ₂ M h D σ hbase hσ.1 hσ.2.1
      hperiod hsep hσ.2.2.2 i, ?_, ?_⟩
  · intro x
    classical
    by_cases hx : x ∈ D i
    · have hcol : fiber 2 (isolateTorusPatch h (D i) σ) (x.1, x.2, 0) =
          fiber 2 σ (x.1, x.2, 0) := by
        funext z
        simp [fiber, setCubeCoord, isolateTorusPatch, squareOfCube, hx]
      rw [hcol]
      exact hσ.2.2.1 x
    · have hcol : fiber 2 (isolateTorusPatch h (D i) σ) (x.1, x.2, 0) =
          fun z => decide (z < h x) := by
        funext z
        simp [fiber, setCubeCoord, isolateTorusPatch, squareOfCube, hx, sosSpin]
      rw [hcol]
      exact charge_graphColumn (h x)
  · rw [isolateTorusPatch_support, hσ.2.2.2]
    exact Set.inter_eq_left.mpr (Set.subset_iUnion D i)

/-- The completed torus restrictions recombine to the initial preimage (Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem combineTorusPatches_isolateTorusPatch {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (σ : Cube → Bool)
    (hsupport : PlaneDiffSupport σ h ⊆ ⋃ i, D i) :
    combineTorusPatches h D (fun i => isolateTorusPatch h (D i) σ) = σ := by
  classical
  funext c
  unfold combineTorusPatches
  split_ifs with hc
  · have hchoose : squareOfCube c ∈ D (Classical.choose hc) := Classical.choose_spec hc
    simp [isolateTorusPatch, hchoose]
  · have hout : squareOfCube c ∉ PlaneDiffSupport σ h := by
      intro hmem
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsupport hmem)
      exact hc ⟨i, hi⟩
    exact (eq_sosSpin_of_not_mem_diffSupport hout).symm

/-- Every isolated torus patch can be recovered from the combined preimage (Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem isolateTorusPatch_combineTorusPatches {k : ℕ} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (h : Square → ℤ) (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) (i : Fin k) :
    isolateTorusPatch h (D i) (combineTorusPatches h D I) = I i := by
  classical
  funext c
  by_cases hc : squareOfCube c ∈ D i
  · simp only [isolateTorusPatch, if_pos hc]
    unfold combineTorusPatches
    have he : ∃ j, D j (squareOfCube c) := ⟨i, hc⟩
    rw [dif_pos he]
    have hchoose : Classical.choose he = i := by
      by_contra hn
      exact hsep _ i hn _ (Classical.choose_spec he) _ hc (Or.inl rfl)
    rw [hchoose]
  · simp only [isolateTorusPatch, if_neg hc]
    apply (eq_sosSpin_of_not_mem_diffSupport ?_).symm
    rw [(hpatch i).2.2.2]
    exact hc

/-- Every torus preimage on the separated union has a unique family of admissible
isolated modifications (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_torus_unique_decomposition {k : ℕ} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (h : Square → ℤ) (D : Fin k → Set Square) (σ : Cube → Bool)
    (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hσ : IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i)) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) ∧
        combineTorusPatches h D I = σ := by
  let I := fun i => isolateTorusPatch h (D i) σ
  refine ⟨I, ⟨fun i => polymerFactorization_torus_deletion n Θ₁ Θ₂ M h D σ
    hbase hperiod hsep hσ i,
    combineTorusPatches_isolateTorusPatch h D σ hσ.2.2.2.subset⟩, ?_⟩
  intro J hJ
  funext i
  have he := isolateTorusPatch_combineTorusPatches n Θ₁ Θ₂ M h D J hsep hJ.1 i
  rw [hJ.2] at he
  exact he.symm

end TiltedIsing.Impl.Tetris

end
