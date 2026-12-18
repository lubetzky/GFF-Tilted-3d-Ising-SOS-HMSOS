-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarLiftAdmissible

/-! # The no-bubble transfer from the plane to the cylinder

`lem:interface-perturbed-anchored-lifting` part 3, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] ("Transport a same-sign
first-exit path, including its possible edge-step, using the anchored coordinates. Its finite portion within the support is unchanged; its first exterior cube has the same
spin and lies on an unchanged column of the transported graph `S`. Continue vertically there to the appropriate
end").  `interfaceLiftSpin_admissible` is the transfer from the cylinder to the plane; this module proves the
transfer from the plane to the cylinder, which is what the copy of a planar history needs in order to land in the
periodic history carrier (the field `interfaceAdmissible` of `CompleteInterfaceHistory` and the field
`periodicBubbleFree` of `AxisTorusDefect`).

PROVEN here: `interfaceCopy_isBubbleFree`: the copy `J = fun c => (copy lifted).1 (qCube c)` through a sheet `S` of
a planar plane-no-bubble configuration `I` is bubble-free on the cylinder (for every slab cutoff `M`), provided the
transverse chart `V` of the vertical axis, the vertical monotonicity of the planar reference `F` of the stage and of
the periodic reference `φ`, and `I = F` off the sheet.  No bound on the heights of changed cubes is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

section Vertical

theorem interfaceStarVerticalSub (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z - 1) := by
  have hne : (x, y, z) ≠ (x, y, z - 1) := by
    intro h
    have hz : z = z - 1 := by simpa using congrArg (fun c : Cube => c.2.2) h
    omega
  refine ⟨hne, ?_⟩
  change (x - x) ^ 2 + (y - y) ^ 2 + (z - (z - 1)) ^ 2 ≤ 2
  have hz : z - (z - 1) = 1 := by omega
  rw [hz]
  norm_num

theorem interfaceStarVerticalAdd (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z + 1) := by
  have hne : (x, y, z) ≠ (x, y, z + 1) := by
    intro h
    have hz : z = z + 1 := by simpa using congrArg (fun c : Cube => c.2.2) h
    omega
  refine ⟨hne, ?_⟩
  change (x - x) ^ 2 + (y - y) ^ 2 + (z - (z + 1)) ^ 2 ≤ 2
  have hz : z - (z + 1) = -1 := by omega
  rw [hz]
  norm_num

/-- A vertical `∗`-path downward along a column on which the configuration is constant. -/
theorem interfaceColumn_pathDown (J : Cube → Bool) (s : Bool) (x y z₁ : ℤ) (k : ℕ)
    (h : ∀ z, z₁ - k ≤ z → z ≤ z₁ → J (x, y, z) = s) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ J b = s)
      (x, y, z₁) (x, y, z₁ - k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, sub_zero]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    have h1 : ∀ z, z₁ - k ≤ z → z ≤ z₁ → J (x, y, z) = s := fun z hz hz' =>
      h z (by push_cast at hz ⊢; omega) hz'
    refine (ih h1).tail ⟨?_, h (z₁ - ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)⟩
    have e : z₁ - ((k + 1 : ℕ) : ℤ) = z₁ - (k : ℤ) - 1 := by push_cast; ring
    rw [e]
    exact interfaceStarVerticalSub x y (z₁ - k)

/-- A vertical `∗`-path upward along a column on which the configuration is constant. -/
theorem interfaceColumn_pathUp (J : Cube → Bool) (s : Bool) (x y z₀ : ℤ) (k : ℕ)
    (h : ∀ z, z₀ ≤ z → z ≤ z₀ + k → J (x, y, z) = s) :
    Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ J b = s)
      (x, y, z₀) (x, y, z₀ + k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    have h1 : ∀ z, z₀ ≤ z → z ≤ z₀ + k → J (x, y, z) = s := fun z hz hz' =>
      h z hz (by push_cast at hz' ⊢; omega)
    refine (ih h1).tail ⟨?_, h (z₀ + ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)⟩
    have e : z₀ + ((k + 1 : ℕ) : ℤ) = z₀ + (k : ℤ) + 1 := by push_cast; ring
    rw [e]
    exact interfaceStarVerticalAdd x y (z₀ + k)

/-- **A column with a constant tail reaches the slab of its sign by a vertical same-sign path** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`],
"continue vertically there to the appropriate end"): the occupied lower tail ends in the bottom slab, the vacant
upper tail in the top slab, for every cutoff `M`. -/
theorem interfaceColumn_toSlab (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (J : Cube → Bool) (e : Cube)
    (htail : (J e = true → ∃ L : ℤ, e.2.2 < L ∧ ∀ z < L, J (e.1, e.2.1, z) = true) ∧
      (J e = false → ∃ R : ℤ, R ≤ e.2.2 ∧ ∀ z ≥ R, J (e.1, e.2.1, z) = false)) :
    ∃ c', Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ J b = J e) e c' ∧
      (if J e = true then TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c'
        else TiltedIsing.InTopSlab n Θ₁ Θ₂ M c') := by
  obtain ⟨x, y, z⟩ := e
  by_cases hc : J (x, y, z) = true
  · obtain ⟨L, hzL, hL⟩ := htail.1 hc
    have hzL' : z < L := hzL
    let b : ℝ := -(M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
    let Ls : ℤ := Int.floor (b - 1 / 2) - 1
    have hLs : (Ls : ℝ) + 1 / 2 < b := by
      calc
        (Ls : ℝ) + 1 / 2 = (Int.floor (b - 1 / 2) : ℝ) - 1 / 2 := by
          dsimp [Ls]
          push_cast
          ring
        _ ≤ (b - 1 / 2) - 1 / 2 := by linarith [Int.floor_le (b - 1 / 2)]
        _ < b := by linarith
    have hbottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x, y, min z Ls) := by
      unfold TiltedIsing.InBottomSlab
      dsimp only
      simp only [Int.cast_min]
      have hcoord : min (z : ℝ) (Ls : ℝ) ≤ (Ls : ℝ) := min_le_right _ _
      calc
        min (z : ℝ) (Ls : ℝ) + 1 / 2 ≤ (Ls : ℝ) + 1 / 2 := by linarith
        _ < -(M : ℝ) -
          ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
            ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) := by
          simpa [b] using hLs
    have hk : z - ((z - min z Ls).toNat : ℕ) = min z Ls := by
      have : 0 ≤ z - min z Ls := by have := min_le_left z Ls; omega
      rw [Int.toNat_of_nonneg this]
      ring
    have hp := interfaceColumn_pathDown J true x y z (z - min z Ls).toNat (by
      intro z' hz' hz''
      apply hL
      have := Int.toNat_of_nonneg (show 0 ≤ z - min z Ls by have := min_le_left z Ls; omega)
      omega)
    rw [hk] at hp
    refine ⟨(x, y, min z Ls), ?_, by simpa [hc] using hbottom⟩
    exact Relation.ReflTransGen.mono (p := fun a b => TiltedIsing.StarAdj a b ∧
      J b = J (x, y, z)) (fun a b hab => ⟨hab.1, hab.2.trans hc.symm⟩) _ _ hp
  · have hcf : J (x, y, z) = false := Bool.eq_false_of_not_eq_true hc
    obtain ⟨R, hRz, hR⟩ := htail.2 hcf
    have hRz' : R ≤ z := hRz
    let b : ℝ := (M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
    let Rs : ℤ := Int.ceil (b - 1 / 2) + 1
    have hRs : b < (Rs : ℝ) + 1 / 2 := by
      calc
        b = (b - 1 / 2) + 1 / 2 := by ring
        _ ≤ (Int.ceil (b - 1 / 2) : ℝ) + 1 / 2 := by
          linarith [Int.le_ceil (b - 1 / 2)]
        _ < (Rs : ℝ) + 1 / 2 := by
          dsimp [Rs]
          push_cast
          linarith
    have htop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x, y, max z Rs) := by
      unfold TiltedIsing.InTopSlab
      dsimp only
      simp only [Int.cast_max]
      have hcoord : (Rs : ℝ) ≤ max (z : ℝ) (Rs : ℝ) := le_max_right _ _
      calc
        (M : ℝ) -
          ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
            ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) <
            (Rs : ℝ) + 1 / 2 := by simpa [b] using hRs
        _ ≤ max (z : ℝ) (Rs : ℝ) + 1 / 2 := by linarith
    have hk : z + ((max z Rs - z).toNat : ℕ) = max z Rs := by
      have : 0 ≤ max z Rs - z := by have := le_max_left z Rs; omega
      rw [Int.toNat_of_nonneg this]
      ring
    have hp := interfaceColumn_pathUp J false x y z (max z Rs - z).toNat (by
      intro z' hz' hz''
      apply hR
      have := Int.toNat_of_nonneg (show 0 ≤ max z Rs - z by have := le_max_left z Rs; omega)
      have h2 : max z Rs ≥ Rs := le_max_right _ _
      omega)
    rw [hk] at hp
    refine ⟨(x, y, max z Rs), ?_, by simpa [hcf] using htop⟩
    exact Relation.ReflTransGen.mono (p := fun a b => TiltedIsing.StarAdj a b ∧
      J b = J (x, y, z)) (fun a b hab => ⟨hab.1, hab.2.trans hcf.symm⟩) _ _ hp

/-- The column tail data of a configuration at a cube: the occupied lower tail if the spin is `+1`, the vacant
upper tail if it is `-1`. -/
def InterfaceColumnTail (J : Cube → Bool) (e : Cube) : Prop :=
  (J e = true → ∃ L : ℤ, e.2.2 < L ∧ ∀ z < L, J (e.1, e.2.1, z) = true) ∧
    (J e = false → ∃ R : ℤ, R ≤ e.2.2 ∧ ∀ z ≥ R, J (e.1, e.2.1, z) = false)

/-- An antitone column has the column tail data at each of its cubes. -/
theorem interfaceColumnTail_of_antitone (J : Cube → Bool) (e : Cube)
    (hanti : ∀ z, J (e.1, e.2.1, z + 1) ≤ J (e.1, e.2.1, z)) : InterfaceColumnTail J e := by
  have key : ∀ z z' : ℤ, z ≤ z' → J (e.1, e.2.1, z') ≤ J (e.1, e.2.1, z) := by
    intro z z' hzz
    induction z', hzz using Int.leInduction with
    | base => exact le_rfl
    | succ z' _ ih => exact (hanti z').trans ih
  have h2 : J e = J (e.1, e.2.1, e.2.2) := rfl
  refine ⟨fun h => ⟨e.2.2 + 1, by omega, fun z hz => ?_⟩, fun h => ⟨e.2.2, le_rfl, fun z hz => ?_⟩⟩
  · rw [h2] at h
    exact Bool.le_iff_imp.mp (key z e.2.2 (by omega)) h
  · rw [h2] at h
    have h1 := key e.2.2 z hz
    cases hJ : J (e.1, e.2.1, z)
    · rfl
    · have := Bool.le_iff_imp.mp h1 hJ
      rw [h] at this
      exact absurd this (by decide)

/-- **From a same-sign path to a cube with column tail data to the slab** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem interface_bubblePath_of_tail (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (J : Cube → Bool) (c e : Cube)
    (hpath : Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ J b = J c) c e)
    (hJe : J e = J c) (htail : InterfaceColumnTail J e) :
    ∃ c', Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ J b = J c) c c' ∧
      (if J c = true then TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c'
        else TiltedIsing.InTopSlab n Θ₁ Θ₂ M c') := by
  obtain ⟨c', hp', hslab⟩ := interfaceColumn_toSlab n Θ₁ Θ₂ M J e htail
  refine ⟨c', hpath.trans (Relation.ReflTransGen.mono (p := fun a b => TiltedIsing.StarAdj a b ∧
    J b = J c) (fun a b hab => ⟨hab.1, hab.2.trans hJe⟩) _ _ hp'), ?_⟩
  rw [← hJe]
  exact hslab

/-- Translating a pair of `∗`-adjacent cubes. -/
theorem interface_starAdj_add (a b t : Cube) (h : TiltedIsing.StarAdj a b) :
    TiltedIsing.StarAdj (a + t) (b + t) := by
  obtain ⟨hne, hd⟩ := h
  refine ⟨fun h' => hne (add_right_cancel h'), ?_⟩
  simpa [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using hd

/-- A same-sign path translates along a period of the configuration. -/
theorem interface_path_translate (J : Cube → Bool) (γ : Cube) (hper : ∀ c, J (c + γ) = J c)
    (s : Bool) {a b : Cube}
    (h : Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ J y = s) a b) :
    Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ J y = s) (a + γ) (b + γ) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact ih.tail ⟨interface_starAdj_add _ _ _ hbc.1, (hper _).trans hbc.2⟩

/-- The column tail data translate along a period of the configuration. -/
theorem interfaceColumnTail_translate (J : Cube → Bool) (γ : Cube) (hper : ∀ c, J (c + γ) = J c)
    (d : Cube) (h : InterfaceColumnTail J d) : InterfaceColumnTail J (d + γ) := by
  have hcol : ∀ z, J ((d + γ).1, (d + γ).2.1, z) = J (d.1, d.2.1, z - γ.2.2) := by
    intro z
    have := hper (d.1, d.2.1, z - γ.2.2)
    rw [← this]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    ext <;> simp
  have hJ : J (d + γ) = J d := hper d
  refine ⟨fun ht => ?_, fun hf => ?_⟩
  · obtain ⟨L, hL, hall⟩ := h.1 (hJ ▸ ht)
    refine ⟨L + γ.2.2, by simp only [Prod.snd_add]; omega, fun z hz => ?_⟩
    rw [hcol]
    exact hall _ (by omega)
  · obtain ⟨R, hR, hall⟩ := h.2 (hJ ▸ hf)
    refine ⟨R + γ.2.2, by simp only [Prod.snd_add]; omega, fun z hz => ?_⟩
    rw [hcol]
    exact hall _ (by omega)

/-- **First exit of a same-sign planar path from a set of columns** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]): a planar
same-sign path `I` starting over `D` either stays over `D` or leaves it for the first time through a `∗`-edge;
if `I = J` over `D` and at the exit cube (which then lies over `V`), the path is a same-sign path of `J`. -/
theorem interfacePath_copy_or_exit (I J : Cube → Bool) (s : Bool) (D V : Set Square) {a b : Cube}
    (ha : squareOfCube a ∈ D)
    (p : Relation.ReflTransGen (fun x y => I x = s ∧ I y = s ∧ TiltedIsing.StarAdj x y) a b)
    (hcopy : ∀ c, squareOfCube c ∈ D → I c = J c)
    (hexit : ∀ c d, squareOfCube c ∈ D → squareOfCube d ∉ D → TiltedIsing.StarAdj c d →
      I d = J d ∧ squareOfCube d ∈ V) :
    (squareOfCube b ∈ D ∧
      Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ J y = s) a b) ∨
    ∃ d, squareOfCube d ∉ D ∧ squareOfCube d ∈ V ∧ J d = s ∧
      Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ J y = s) a d := by
  induction p with
  | refl => exact Or.inl ⟨ha, Relation.ReflTransGen.refl⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨hc, hp⟩ | h
    · by_cases hd : squareOfCube d ∈ D
      · exact Or.inl ⟨hd, hp.tail ⟨hcd.2.2, (hcopy d hd).symm.trans hcd.2.1⟩⟩
      · obtain ⟨hid, hV⟩ := hexit c d hc hd hcd.2.2
        have hds : J d = s := hid.symm.trans hcd.2.1
        exact Or.inr ⟨d, hd, hV, hds, hp.tail ⟨hcd.2.2, hds⟩⟩
    · exact Or.inr h

/-- The column tail data from the occupied lower tail of a planar configuration agreeing with `J` on the column. -/
theorem interfaceColumnTail_of_occupied (I J : Cube → Bool) (b : Cube)
    (hcol : ∀ z, J (b.1, b.2.1, z) = I (b.1, b.2.1, z)) (h : InOccupiedLowerTail I b) :
    J b = true ∧ InterfaceColumnTail J b := by
  obtain ⟨x, L, hx1, hx2, hL, hall⟩ := h
  have hb : J b = true := by
    have h1 : I (x.1, x.2, b.2.2) = true := hall b.2.2 hL
    have : J b = J (b.1, b.2.1, b.2.2) := rfl
    rw [this, hcol, hx1, hx2]
    exact h1
  refine ⟨hb, fun _ => ⟨L, hL, fun z hz => ?_⟩, fun hf => absurd hb (by simp [hf])⟩
  rw [hcol, hx1, hx2]
  exact hall z hz

/-- The column tail data from the vacant upper tail of a planar configuration agreeing with `J` on the column. -/
theorem interfaceColumnTail_of_vacant (I J : Cube → Bool) (b : Cube)
    (hcol : ∀ z, J (b.1, b.2.1, z) = I (b.1, b.2.1, z)) (h : InVacantUpperTail I b) :
    J b = false ∧ InterfaceColumnTail J b := by
  obtain ⟨x, R, hx1, hx2, hR, hall⟩ := h
  have hb : J b = false := by
    have h1 : I (x.1, x.2, b.2.2) = false := hall b.2.2 hR
    have : J b = J (b.1, b.2.1, b.2.2) := rfl
    rw [this, hcol, hx1, hx2]
    exact h1
  refine ⟨hb, fun ht => absurd hb (by simp [ht]), fun _ => ⟨R, hR, fun z hz => ?_⟩⟩
  rw [hcol, hx1, hx2]
  exact hall z hz

end Vertical

section Copy

variable {n Θ₁ Θ₂ : ℕ+}

/-- The copy reads the reference on a cube whose image is not the image of a sheet cube. -/
theorem interfaceCopy_apply_of_not_exists (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (I : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (c : Cube) (h : ∀ s ∈ S, (QuotientAddGroup.mk s : Cube ⧸ physicalLattice n Θ₁ Θ₂) ≠
      QuotientAddGroup.mk c) :
    (LocalCopy.copy _ _ S I).1 (QuotientAddGroup.mk c) = φ.1 c := by
  have hh : ¬ ∃ x ∈ S, (QuotientAddGroup.mk x : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
      QuotientAddGroup.mk c := fun ⟨x, hx, hxc⟩ => h x hx hxc
  simp only [LocalCopy.copy, hh, ↓reduceDIte]
  rfl

/-- **The no-bubble transfer from the plane to the cylinder** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).  Let `I`, `F` be planar
configurations equal to the reference off the sheet `S` (`LiftedState`), `I` plane-no-bubble and `F` vertically
monotone, `φ` vertically monotone, and `V` a transverse chart of the vertical axis containing the squares of the
sheet and the `∗`-neighbours of those squares.  Then the copy `J` of `I` through `S` satisfies the no-bubble test
`IsBubbleFree` of the cylinder, for every slab cutoff `M`.  First exit: a planar same-sign path from a cube over
the changed columns stays in the copy until its first cube leaving them, which lies over an unchanged column of
the copy of `F` (vertically monotone), along which the path continues vertically into the slab; a cube over no
translate of a chart square lies on a column of the periodic reference `φ`.  No bound on the heights of
changed cubes is used. -/
theorem interfaceCopy_isBubbleFree (M : ℕ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : AntitoneIn 2 φ.1) (S : Set Cube)
    (hSinj : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) S)
    (V : Set Square)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) V)
    (hSV : S ⊆ axisPlanePoint 2 ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint 2 '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (I F : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (hI : PlaneNoBubble I.1) (hF : AntitoneIn 2 F.1) :
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
      (fun c => (LocalCopy.copy _ _ S I).1 (QuotientAddGroup.mk c)) := by
  let J : Cube → Bool := fun c => (LocalCopy.copy _ _ S I).1 (QuotientAddGroup.mk c)
  have hper : ∀ γ ∈ physicalLattice n Θ₁ Θ₂, ∀ c, J (c + γ) = J c := by
    intro γ hγ c
    have : (QuotientAddGroup.mk (c + γ) : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
        QuotientAddGroup.mk c := QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hγ)
    simp only [J, this]
  have hinj := sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ 2 V hV
  have hJI : ∀ c, squareOfCube c ∈ V → J c = I.1 c := by
    intro c hc
    by_cases hcS : c ∈ S
    · exact LocalCopy.copy_on_patch _ _ S hSinj I hcS
    · have hnex : ∀ s' ∈ S, (QuotientAddGroup.mk s' : Cube ⧸ physicalLattice n Θ₁ Θ₂) ≠
          QuotientAddGroup.mk c := by
        intro s' hs' h
        exact hcS (hinj (hSV hs') hc h ▸ hs')
      have h1 := interfaceCopy_apply_of_not_exists φ S I c hnex
      exact h1.trans ((I.2 c hcS).trans (sosSmallLocality_surfaceSpin_mk φ c)).symm
  -- the planar support of the stage
  let Dp : Set Square := {x | ∃ z, I.1 (x.1, x.2, z) ≠ F.1 (x.1, x.2, z)}
  have hDpS : ∀ x ∈ Dp, x ∈ axisPlanePoint 2 '' S := by
    rintro x ⟨z, hz⟩
    by_cases hmem : (x.1, x.2, z) ∈ S
    · exact ⟨_, hmem, rfl⟩
    · exact absurd ((I.2 _ hmem).trans (F.2 _ hmem).symm) hz
  have hDpV : ∀ x ∈ Dp, x ∈ V := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := hDpS x hx
    exact hsx ▸ hSV hs
  -- over `V \ Dp` the copy has the vertically monotone column of `F`
  have hFcol : ∀ d : Cube, squareOfCube d ∈ V → squareOfCube d ∉ Dp →
      ∀ z, J (d.1, d.2.1, z + 1) ≤ J (d.1, d.2.1, z) := by
    intro d hdV hdD z
    have hIF : ∀ z', I.1 (d.1, d.2.1, z') = F.1 (d.1, d.2.1, z') := by
      intro z'
      by_contra hne
      exact hdD ⟨z', hne⟩
    rw [hJI (d.1, d.2.1, z + 1) hdV, hJI (d.1, d.2.1, z) hdV, hIF, hIF]
    exact hF (d.1, d.2.1, z)
  intro c
  by_cases hα : ∃ γ ∈ physicalLattice n Θ₁ Θ₂, squareOfCube (c - γ) ∈ V
  · obtain ⟨γ, hγ, hc0⟩ := hα
    have hperJ := hper γ hγ
    have hcc : (c - γ) + γ = c := sub_add_cancel c γ
    have hJc : J c = J (c - γ) := by rw [← hperJ (c - γ), hcc]
    by_cases hD : squareOfCube (c - γ) ∈ Dp
    · -- planar path from the translated cube
      have hcopy : ∀ c', squareOfCube c' ∈ Dp → I.1 c' = J c' := fun c' hc' =>
        (hJI c' (hDpV _ hc')).symm
      have hexit : ∀ c' d, squareOfCube c' ∈ Dp → squareOfCube d ∉ Dp → TiltedIsing.StarAdj c' d →
          I.1 d = J d ∧ squareOfCube d ∈ V := by
        intro c' d hc' hd hadj
        have hdV : squareOfCube d ∈ V := by
          rcases starAdj_squareProjection hadj with heq | hsq
          · exact absurd (heq ▸ hc') hd
          · exact hstar _ (hDpS _ hc') _ hsq
        exact ⟨(hJI d hdV).symm, hdV⟩
      have hI0 : I.1 (c - γ) = J c := (hJI _ hc0).symm.trans hJc.symm
      -- a planar same-sign path to the tail
      have hpl : ∃ s : Bool, J c = s ∧ ∃ d, Relation.ReflTransGen
          (fun x y => I.1 x = s ∧ I.1 y = s ∧ TiltedIsing.StarAdj x y) (c - γ) d ∧
          ((s = true ∧ InOccupiedLowerTail I.1 d) ∨ (s = false ∧ InVacantUpperTail I.1 d)) := by
        cases hs : J c
        · obtain ⟨d, hp, ht⟩ := hI.2.2 (c - γ) (hI0.trans hs)
          exact ⟨false, rfl, d, hp, Or.inr ⟨rfl, ht⟩⟩
        · obtain ⟨d, hp, ht⟩ := hI.2.1 (c - γ) (hI0.trans hs)
          exact ⟨true, rfl, d, hp, Or.inl ⟨rfl, ht⟩⟩
      obtain ⟨s, hsc, b, hp, htl⟩ := hpl
      rcases interfacePath_copy_or_exit I.1 J s Dp V hD hp hcopy hexit with
        ⟨hbD, hpJ⟩ | ⟨d, hdD, hdV, hds, hpJ⟩
      · -- the path stays over the support: tail of the planar configuration
        have hcolb : ∀ z, J (b.1, b.2.1, z) = I.1 (b.1, b.2.1, z) := fun z =>
          hJI _ (hDpV _ hbD)
        have htb : J b = s ∧ InterfaceColumnTail J b := by
          rcases htl with ⟨hs1, ht⟩ | ⟨hs1, ht⟩
          · obtain ⟨h1, h2⟩ := interfaceColumnTail_of_occupied I.1 J b hcolb ht
            exact ⟨h1.trans hs1.symm, h2⟩
          · obtain ⟨h1, h2⟩ := interfaceColumnTail_of_vacant I.1 J b hcolb ht
            exact ⟨h1.trans hs1.symm, h2⟩
        have hpath := interface_path_translate J γ hperJ s hpJ
        rw [hcc] at hpath
        rw [← hsc] at hpath
        exact interface_bubblePath_of_tail n Θ₁ Θ₂ M J c (b + γ) hpath
          ((hperJ b).trans (htb.1.trans hsc.symm))
          (interfaceColumnTail_translate J γ hperJ b htb.2)
      · -- the path leaves the support over an unchanged column of the copy of `F`
        have hdtail := interfaceColumnTail_of_antitone J d (hFcol d hdV hdD)
        have hpath := interface_path_translate J γ hperJ s hpJ
        rw [hcc] at hpath
        rw [← hsc] at hpath
        exact interface_bubblePath_of_tail n Θ₁ Θ₂ M J c (d + γ) hpath
          ((hperJ d).trans (hds.trans hsc.symm))
          (interfaceColumnTail_translate J γ hperJ d hdtail)
    · -- over an unchanged column of the copy of `F`
      have htail := interfaceColumnTail_of_antitone J (c - γ) (hFcol (c - γ) hc0 hD)
      have htail' := interfaceColumnTail_translate J γ hperJ (c - γ) htail
      rw [hcc] at htail'
      exact interface_bubblePath_of_tail n Θ₁ Θ₂ M J c c Relation.ReflTransGen.refl rfl htail'
  · -- over no translate of a chart square: a column of the periodic reference
    push Not at hα
    have hcol : ∀ z, J (c.1, c.2.1, z) = φ.1 (c.1, c.2.1, z) := by
      intro z
      apply interfaceCopy_apply_of_not_exists φ S I
      intro s' hs' hq
      obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq
      refine hα (physicalPeriods n Θ₁ Θ₂ (-p)) ⟨-p, rfl⟩ ?_
      have hsq : squareOfCube (c - physicalPeriods n Θ₁ Θ₂ (-p)) = axisPlanePoint 2 s' := by
        rw [map_neg, sub_neg_eq_add, hp]
        ext <;> simp [squareOfCube, axisPlanePoint]
      exact hsq ▸ hSV hs'
    have hanti : ∀ z, J (c.1, c.2.1, z + 1) ≤ J (c.1, c.2.1, z) := by
      intro z
      rw [hcol, hcol]
      exact hφ (c.1, c.2.1, z)
    exact interface_bubblePath_of_tail n Θ₁ Θ₂ M J c c Relation.ReflTransGen.refl rfl
      (interfaceColumnTail_of_antitone J c hanti)

end Copy

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceCopy_isBubbleFree`

Source: `lem:interface-perturbed-anchored-lifting` part 3, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (copied components pass the same
admissibility tests, in particular the no-bubble test: first-exit path, unchanged exterior column, vertical
continuation; no restriction on the heights of changed cubes).  Lean: fix a torus, a slab cutoff `M`, a reference
`φ` vertically monotone (`hφ`), a finite sheet `S` on which the physical projection is injective (`hSinj`), a transverse
chart `V` of the vertical axis (injective into `AxisSquareTorus n Θ₁ Θ₂ 2`, containing the squares of `S`
(`hSV`) and the `∗`-neighbours of those squares (`hstar`)), and two planar configurations `I`, `F` equal to the
lifted reference off `S` (`LiftedState`), `I` plane-no-bubble (`hI`; for an `AdmissibleOneStep` configuration
this is `admissibleOneStep_iff_planeNoBubble`) and `F` vertically monotone (`hF`; the stage reference, an SOS spin).
Conclusion: the copy `fun c => (LocalCopy.copy _ _ S I).1 (qCube c)` of `I` satisfies `IsBubbleFree n Θ₁ Θ₂ M`,
for every `M`.  Quantifier order: `M`, `φ`, `S`, `V`, `I`, `F`.  Constants: none.  No premise is a source premise:
the hypotheses are the chart data of the two-step lift and the first-exit setting.  This is the transfer from the plane
to the cylinder; `interfaceLiftSpin_admissible` is the transfer from the cylinder to the plane.
-/
