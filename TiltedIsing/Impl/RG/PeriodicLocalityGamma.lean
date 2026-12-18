-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicReferenceMatching
public import TiltedIsing.Impl.Lattice.IntrinsicLift

/-!
# The physical period class of a periodic reference

The source calls a periodic monotone surface with the physical period lattice a
member of the physical sector (§4.1.1 [`sec:canonical-extension`]).  The
matching carrier stores this fact as an equality for its integrated diagonal
height.  This file derives that equality from the reference surface itself.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lattice

noncomputable section

private theorem monotone3_coord_step (σ : Cube → Bool) (hσ : Monotone3 σ)
    (c : Cube) (i : Fin 3) (z : ℤ) :
    σ (setCubeCoord c i (z + 1)) ≤ σ (setCubeCoord c i z) := by
  change σ (setCubeCoord c i (z + 1)) ≤ σ (setCubeCoord c i z)
  cases hh : σ (setCubeCoord c i (z + 1)) with
  | false => simp
  | true =>
      have hl := hσ (setCubeCoord c i (z + 1)) i hh
      have heq : setCubeCoord c i (z + 1) - TiltedIsing.unitVec i =
          setCubeCoord c i z := by
        fin_cases i <;> ext <;> simp [setCubeCoord, TiltedIsing.unitVec] <;> omega
      rw [heq] at hl
      simp [hh, hl]

private theorem monotone3_coord_antitone (σ : Cube → Bool) (hσ : Monotone3 σ)
    (c : Cube) (i : Fin 3) (a b : ℤ) (hab : a ≤ b) :
    σ (setCubeCoord c i b) ≤ σ (setCubeCoord c i a) := by
  have hsteps : ∀ n : ℕ,
      σ (setCubeCoord c i (a + (n : ℤ))) ≤ σ (setCubeCoord c i a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hs := monotone3_coord_step σ hσ c i (a + (n : ℤ))
        have heq : a + (n : ℤ) + 1 = a + ((n + 1 : ℕ) : ℤ) := by omega
        rw [heq] at hs
        exact le_trans hs ih
  have heq : b = a + ((b - a).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
    omega
  rw [heq]
  simpa using hsteps (b - a).toNat

private theorem monotone3_antitone_coords (σ : Cube → Bool) (hσ : Monotone3 σ)
    (a b : Cube) (h₁ : a.1 ≤ b.1) (h₂ : a.2.1 ≤ b.2.1)
    (h₃ : a.2.2 ≤ b.2.2) : σ b ≤ σ a := by
  have h0 : σ (b.1, b.2.1, b.2.2) ≤ σ (a.1, b.2.1, b.2.2) :=
    monotone3_coord_antitone σ hσ (0, b.2.1, b.2.2) 0 a.1 b.1 h₁
  have h1 : σ (a.1, b.2.1, b.2.2) ≤ σ (a.1, a.2.1, b.2.2) :=
    monotone3_coord_antitone σ hσ (a.1, 0, b.2.2) 1 a.2.1 b.2.1 h₂
  have h2 : σ (a.1, a.2.1, b.2.2) ≤ σ a :=
    monotone3_coord_antitone σ hσ (a.1, a.2.1, 0) 2 a.2.2 b.2.2 h₃
  exact h0.trans (h1.trans h2)

/-- The unique diagonal-fiber cutoff of a reference surface.  This is the
canonical height whose occupied half-line is the reference surface on that
diagonal fiber (§4.1.1 [`sec:canonical-extension`]). -/
theorem PeriodicFootprintReference.exists_diagonalHeight {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    ∃ H : ℤ, ∀ k : ℤ,
      φ.spin (matchingCube p k) = true ↔ k ≤ H := by
  classical
  obtain ⟨L₀, hL₀⟩ := (φ.ends 0 (0, 0, 0)).1
  obtain ⟨R₀, hR₀⟩ := (φ.ends 0 (0, 0, 0)).2
  have hlowBase : φ.spin (L₀ - 1, 0, 0) = true := hL₀ (L₀ - 1) (by omega)
  have hhighBase : φ.spin (R₀, 0, 0) = false := hR₀ R₀ le_rfl
  let L : ℤ := min (L₀ - p.1) (min (-p.2) 0)
  let R : ℤ := max (R₀ - p.1) (max (-p.2) 0)
  have hlow : ∀ k, k < L → φ.spin (matchingCube p k) = true := by
    intro k hk
    have hk₁ : k < L₀ - p.1 := lt_of_lt_of_le hk (min_le_left _ _)
    have hk₂ : k < -p.2 := lt_of_lt_of_le hk (le_trans (min_le_right _ _) (min_le_left _ _))
    have hk₃ : k < 0 := lt_of_lt_of_le hk (le_trans (min_le_right _ _) (min_le_right _ _))
    have hc := monotone3_antitone_coords φ.spin φ.monotone
      (matchingCube p k) (L₀ - 1, 0, 0) (by simp [matchingCube]; omega)
      (by simp [matchingCube]; omega) (by simp [matchingCube]; omega)
    have hle : true ≤ φ.spin (matchingCube p k) := by simpa [hlowBase] using hc
    cases hv : φ.spin (matchingCube p k) with
    | false =>
      exact False.elim ((by decide : ¬ (true : Bool) ≤ false) (by simpa [hv] using hle))
    | true => rfl
  have hhigh : ∀ k, R ≤ k → φ.spin (matchingCube p k) = false := by
    intro k hk
    have hk₁ : R₀ - p.1 ≤ k := le_trans (le_max_left _ _) hk
    have hR₂ : -p.2 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR₃ : 0 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have hk₂ : -p.2 ≤ k := hR₂.trans hk
    have hk₃ : 0 ≤ k := hR₃.trans hk
    have hc := monotone3_antitone_coords φ.spin φ.monotone
      (R₀, 0, 0) (matchingCube p k) (by simp [matchingCube]; omega)
      (by simp [matchingCube]; omega) (by simp [matchingCube]; omega)
    have hle : φ.spin (matchingCube p k) ≤ false := by simpa [hhighBase] using hc
    cases hv : φ.spin (matchingCube p k) with
    | false => rfl
    | true =>
      exact False.elim ((by decide : ¬ (true : Bool) ≤ false) (by simpa [hv] using hle))
  let ω : ℤ → Bool := fun k => φ.spin (matchingCube p k)
  have hω : HasEnds ω := ⟨⟨L, fun k hk => hlow k hk⟩, ⟨R, fun k hk => hhigh k hk⟩⟩
  have hstep : ∀ k, ω (k + 1) ≤ ω k := by
    intro k
    have h := monotone3_antitone_coords φ.spin φ.monotone
      (matchingCube p k) (matchingCube p (k + 1)) (by simp [matchingCube])
      (by simp [matchingCube]) (by simp [matchingCube])
    simpa [ω] using h
  have hanti : Antitone ω := antitone_int_of_succ_le hstep
  have hsorted := sorted_unique ω hω ω hω hanti rfl
  refine ⟨charge ω - 1, ?_⟩
  intro k
  have hgraph : ω k = decide (k < charge ω) := by
    have h := congrFun hsorted k
    simpa [sorted] using h
  change ω k = true ↔ k ≤ charge ω - 1
  rw [hgraph]
  simp only [decide_eq_true_eq]
  omega

/-- The diagonal height of the reference, defined on its entire honeycomb
carrier by the unique occupied cutoff. -/
noncomputable def PeriodicFootprintReference.diagonalHeight {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) : ℤ :=
  Classical.choose (φ.exists_diagonalHeight p)

theorem PeriodicFootprintReference.diagonalHeight_graph {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) (k : ℤ) :
    φ.spin (matchingCube p k) = true ↔ k ≤ φ.diagonalHeight p :=
  (Classical.choose_spec (φ.exists_diagonalHeight p)) k

private theorem PeriodicFootprintReference.diagonalHeight_east_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    φ.diagonalHeight (p + (1, 0)) ≤ φ.diagonalHeight p := by
  apply le_of_not_gt
  intro h
  have hocc := (φ.diagonalHeight_graph (p + (1, 0)) (φ.diagonalHeight (p + (1, 0)))).2 le_rfl
  have hleft := monotone3_antitone_coords φ.spin φ.monotone
    (matchingCube p (φ.diagonalHeight (p + (1, 0))))
    (matchingCube (p + (1, 0)) (φ.diagonalHeight (p + (1, 0)))) (by simp [matchingCube])
    (by simp [matchingCube]) (by simp [matchingCube])
  have hle : true ≤ φ.spin (matchingCube p (φ.diagonalHeight (p + (1, 0)))) := by
    calc
      true = φ.spin (matchingCube (p + (1, 0)) (φ.diagonalHeight (p + (1, 0)))) := hocc.symm
      _ ≤ φ.spin (matchingCube p (φ.diagonalHeight (p + (1, 0)))) := hleft
  have htrue : φ.spin (matchingCube p (φ.diagonalHeight (p + (1, 0)))) = true := by
    cases hv : φ.spin (matchingCube p (φ.diagonalHeight (p + (1, 0)))) with
    | false => exact False.elim ((by decide : ¬ (true : Bool) ≤ false) (by simpa [hv] using hle))
    | true => rfl
  have hcut := (φ.diagonalHeight_graph p (φ.diagonalHeight (p + (1, 0)))).mp htrue
  omega

private theorem PeriodicFootprintReference.diagonalHeight_north_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    φ.diagonalHeight (p + (0, 1)) ≤ φ.diagonalHeight p := by
  apply le_of_not_gt
  intro h
  have hocc := (φ.diagonalHeight_graph (p + (0, 1)) (φ.diagonalHeight (p + (0, 1)))).2 le_rfl
  have hleft := monotone3_antitone_coords φ.spin φ.monotone
    (matchingCube p (φ.diagonalHeight (p + (0, 1))))
    (matchingCube (p + (0, 1)) (φ.diagonalHeight (p + (0, 1)))) (by simp [matchingCube])
    (by simp [matchingCube]) (by simp [matchingCube])
  have hle : true ≤ φ.spin (matchingCube p (φ.diagonalHeight (p + (0, 1)))) := by
    calc
      true = φ.spin (matchingCube (p + (0, 1)) (φ.diagonalHeight (p + (0, 1)))) := hocc.symm
      _ ≤ φ.spin (matchingCube p (φ.diagonalHeight (p + (0, 1)))) := hleft
  have htrue : φ.spin (matchingCube p (φ.diagonalHeight (p + (0, 1)))) = true := by
    cases hv : φ.spin (matchingCube p (φ.diagonalHeight (p + (0, 1)))) with
    | false => exact False.elim ((by decide : ¬ (true : Bool) ≤ false) (by simpa [hv] using hle))
    | true => rfl
  have hcut := (φ.diagonalHeight_graph p (φ.diagonalHeight (p + (0, 1)))).mp htrue
  omega

private theorem PeriodicFootprintReference.diagonalHeight_east_ge {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    φ.diagonalHeight p - 1 ≤ φ.diagonalHeight (p + (1, 0)) := by
  have hocc := (φ.diagonalHeight_graph p (φ.diagonalHeight p)).2 le_rfl
  have h := monotone3_antitone_coords φ.spin φ.monotone
    (matchingCube (p + (1, 0)) (φ.diagonalHeight p - 1)) (matchingCube p (φ.diagonalHeight p))
    (by simp [matchingCube])
    (by simp [matchingCube]) (by simp [matchingCube])
  have htrue : φ.spin (matchingCube (p + (1, 0)) (φ.diagonalHeight p - 1)) = true := by
    have hle : true ≤ φ.spin (matchingCube (p + (1, 0)) (φ.diagonalHeight p - 1)) := by
      calc
        true = φ.spin (matchingCube p (φ.diagonalHeight p)) := hocc.symm
        _ ≤ φ.spin (matchingCube (p + (1, 0)) (φ.diagonalHeight p - 1)) := h
    cases hv : φ.spin (matchingCube (p + (1, 0)) (φ.diagonalHeight p - 1)) with
    | false => exact False.elim ((by decide : ¬ (true : Bool) ≤ false) (by simpa [hv] using hle))
    | true => rfl
  exact (φ.diagonalHeight_graph (p + (1, 0)) _).mp htrue

private theorem PeriodicFootprintReference.diagonalHeight_north_ge {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    φ.diagonalHeight p - 1 ≤ φ.diagonalHeight (p + (0, 1)) := by
  have hocc := (φ.diagonalHeight_graph p (φ.diagonalHeight p)).2 le_rfl
  have h := monotone3_antitone_coords φ.spin φ.monotone
    (matchingCube (p + (0, 1)) (φ.diagonalHeight p - 1)) (matchingCube p (φ.diagonalHeight p))
    (by simp [matchingCube]) (by simp [matchingCube]) (by simp [matchingCube])
  have hle : true ≤ φ.spin (matchingCube (p + (0, 1)) (φ.diagonalHeight p - 1)) := by
    calc
      true = φ.spin (matchingCube p (φ.diagonalHeight p)) := hocc.symm
      _ ≤ φ.spin (matchingCube (p + (0, 1)) (φ.diagonalHeight p - 1)) := h
  have htrue : φ.spin (matchingCube (p + (0, 1)) (φ.diagonalHeight p - 1)) = true := by
    cases hv : φ.spin (matchingCube (p + (0, 1)) (φ.diagonalHeight p - 1)) with
    | false => exact False.elim ((by decide : ¬ (true : Bool) ≤ false) (by simpa [hv] using hle))
    | true => rfl
  exact (φ.diagonalHeight_graph (p + (0, 1)) _).mp htrue

private def blackFaceBase (p : HexCoord) (i : Fin 3) : HexCoord :=
  if i = 0 then p else if i = 1 then p + (1, 0) else p + (1, 1)

private theorem cube_eq_matchingCube_of_diagProj (c : Cube) (p : HexCoord)
    (h : diagProj c = p) : c = matchingCube p c.2.2 := by
  rcases c with ⟨x, y, z⟩
  rcases p with ⟨u, v⟩
  simp [diagProj, matchingCube] at h ⊢
  omega

private theorem PeriodicFootprintReference.faceAt_black_data {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    let q := φ.faceAt (blackVertex p)
    (surfacePlaquetteEdge φ.spin q).1 = blackVertex p ∧
      φ.matching.val (blackVertex p) = q.val.2 := by
  classical
  let q := φ.faceAt (blackVertex p)
  have hinc := φ.faceAt_incident (blackVertex p)
  have hwhite : (surfacePlaquetteEdge φ.spin (φ.faceAt (blackVertex p))).2.2 = false := by
    rcases φ.faceAt (blackVertex p) with ⟨⟨c, i⟩, hq⟩
    fin_cases i <;> rfl
  have hfirst : (surfacePlaquetteEdge φ.spin q).1 = blackVertex p := by
    rcases hinc with h | h
    · exact h.symm
    · have hc := congrArg (fun v : HexVertex => v.2) h
      rw [hwhite] at hc
      simp [blackVertex] at hc
  have hmatch := φ.matching_agreement (surfacePlaquetteEdge φ.spin q) ⟨q, rfl⟩
  refine ⟨hfirst, ?_⟩
  change φ.orientation (blackVertex p) = q.val.2
  have horient : edgeOrientation (surfacePlaquetteEdge φ.spin q).1
      (surfacePlaquetteEdge φ.spin q).2 = q.val.2 := by
    simpa [surfacePlaquetteEdge] using plaquetteEdge_orientation q.val.1 q.val.2
  have hmatch' : φ.matching.val (blackVertex p) = q.val.2 := by
    calc
      φ.matching.val (blackVertex p) = φ.matching.val
          (surfacePlaquetteEdge φ.spin q).1 := by rw [hfirst]
      _ = edgeOrientation (surfacePlaquetteEdge φ.spin q).1
          (surfacePlaquetteEdge φ.spin q).2 := hmatch
      _ = q.val.2 := horient
  simpa [PeriodicFootprintReference.orientation, q] using hmatch'

private theorem surfaceFace_cube_eq_blackBase {σ : Cube → Bool}
    (q : SurfacePlaquette σ) (p : HexCoord)
    (hfirst : (surfacePlaquetteEdge σ q).1 = blackVertex p) :
    q.val.1 = matchingCube (blackFaceBase p q.val.2) q.val.1.2.2 := by
  rcases q with ⟨⟨c, i⟩, hq⟩
  have he := congrArg (fun v : HexVertex => v.1) hfirst
  have hdiag : diagProj c = blackFaceBase p i := by
    rcases c with ⟨x, y, z⟩
    rcases p with ⟨a, b⟩
    fin_cases i <;>
      simp [surfacePlaquetteEdge, plaquetteEdge, blackVertex, blackFaceBase,
        diagProj] at he ⊢ <;> omega
  simpa using cube_eq_matchingCube_of_diagProj c (blackFaceBase p i) hdiag

private theorem monotone3_true_lower (σ : Cube → Bool) (hσ : Monotone3 σ)
    (a b : Cube) (h₁ : a.1 ≤ b.1) (h₂ : a.2.1 ≤ b.2.1)
    (h₃ : a.2.2 ≤ b.2.2) (hb : σ b = true) : σ a = true := by
  have h := monotone3_antitone_coords σ hσ a b h₁ h₂ h₃
  cases ha : σ a with
  | false =>
    have hbad : (true : Bool) ≤ false := by simpa [hb, ha] using h
    exact False.elim ((by decide : ¬ (true : Bool) ≤ false) hbad)
  | true => rfl

private theorem monotone3_false_upper (σ : Cube → Bool) (hσ : Monotone3 σ)
    (a b : Cube) (h₁ : a.1 ≤ b.1) (h₂ : a.2.1 ≤ b.2.1)
    (h₃ : a.2.2 ≤ b.2.2) (ha : σ a = false) : σ b = false := by
  have h := monotone3_antitone_coords σ hσ a b h₁ h₂ h₃
  cases hb : σ b with
  | false => rfl
  | true =>
    have hbad : (true : Bool) ≤ false := by simpa [ha, hb] using h
    exact False.elim ((by decide : ¬ (true : Bool) ≤ false) hbad)

private theorem diagonalHeight_true_at {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) (k : ℤ)
    (h : φ.spin (matchingCube p k) = true) : k ≤ φ.diagonalHeight p :=
  (φ.diagonalHeight_graph p k).mp h

private theorem diagonalHeight_false_at {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) (k : ℤ)
    (h : φ.spin (matchingCube p k) = false) : φ.diagonalHeight p < k := by
  by_contra hn
  have hk : k ≤ φ.diagonalHeight p := le_of_not_gt hn
  have ht := (φ.diagonalHeight_graph p k).mpr hk
  rw [h] at ht
  cases ht

private theorem PeriodicFootprintReference.diagonalHeight_east_step {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    φ.diagonalHeight (p + (1, 0)) = φ.diagonalHeight p +
      matchingEastStep φ.matching p := by
  classical
  let q := φ.faceAt (blackVertex p)
  have hdata := φ.faceAt_black_data p
  have hfirst : (surfacePlaquetteEdge φ.spin q).1 = blackVertex p := by
    simpa [q] using hdata.1
  have hmatch : φ.matching.val (blackVertex p) = q.val.2 := by
    simpa [q] using hdata.2
  have hcube := surfaceFace_cube_eq_blackBase q p hfirst
  have hsurf : φ.spin q.val.1 = true ∧
      φ.spin (q.val.1 + unitVec q.val.2) = false := q.property
  by_cases hzero : φ.matching.val (blackVertex p) = 0
  · have hnorm : q.val.2 = 0 := hmatch.symm.trans hzero
    have hbase : q.val.1 = matchingCube p q.val.1.2.2 := by
      simpa [blackFaceBase, hnorm] using hcube
    let k := q.val.1.2.2
    have hsurf' := hsurf
    rw [hbase] at hsurf'
    have ht : φ.spin (matchingCube p k) = true := by simpa [k] using hsurf'.1
    have hf : φ.spin (matchingCube (p + (1, 0)) k) = false := by
      have heq : q.val.1 + unitVec q.val.2 = matchingCube (p + (1, 0)) k := by
        rw [hbase, hnorm]
        ext <;> simp [matchingCube, unitVec] <;> ring
      rw [← heq]
      simpa [hnorm] using hsurf.2
    have h₁ := diagonalHeight_true_at φ p k ht
    have h₂ := diagonalHeight_false_at φ (p + (1, 0)) k hf
    have h₃ := φ.diagonalHeight_east_ge p
    simp [matchingEastStep, hzero]
    omega
  · have hnotzero : φ.matching.val (blackVertex p) ≠ 0 := hzero
    have hcases : φ.matching.val (blackVertex p) = 1 ∨
        φ.matching.val (blackVertex p) = 2 := by
      have hv : (φ.matching.val (blackVertex p)).val < 3 :=
        (φ.matching.val (blackVertex p)).isLt
      have hv' : (φ.matching.val (blackVertex p)).val = 0 ∨
          (φ.matching.val (blackVertex p)).val = 1 ∨
          (φ.matching.val (blackVertex p)).val = 2 := by omega
      rcases hv' with hv' | hv' | hv'
      · exact False.elim (hnotzero (Fin.ext hv'))
      · exact Or.inl (Fin.ext hv')
      · exact Or.inr (Fin.ext hv')
    rcases hcases with hone | htwo
    · have hnorm : q.val.2 = 1 := hmatch.symm.trans hone
      have hbase : q.val.1 = matchingCube (p + (1, 0)) q.val.1.2.2 := by
        simpa [blackFaceBase, hnorm] using hcube
      let k := q.val.1.2.2
      have hsurf' := hsurf
      rw [hbase] at hsurf'
      have hrtrue : φ.spin (matchingCube (p + (1, 0)) k) = true := by
        simpa [k] using hsurf'.1
      have hfface : φ.spin (matchingCube (p + (1, 1)) k) = false := by
        have heq : q.val.1 + unitVec q.val.2 = matchingCube (p + (1, 1)) k := by
          rw [hbase, hnorm]
          ext <;> simp [matchingCube, unitVec] <;> ring
        rw [← heq]
        simpa [hnorm] using hsurf.2
      have hptr : φ.spin (matchingCube p k) = true :=
        monotone3_true_lower φ.spin φ.monotone (matchingCube p k)
          (matchingCube (p + (1, 0)) k) (by simp [matchingCube] <;> omega)
          (by simp [matchingCube] <;> omega) (by simp [matchingCube] <;> omega) hrtrue
      have hpf : φ.spin (matchingCube p (k + 1)) = false :=
        monotone3_false_upper φ.spin φ.monotone (matchingCube (p + (1, 1)) k)
          (matchingCube p (k + 1)) (by simp [matchingCube] <;> omega)
          (by simp [matchingCube] <;> omega) (by simp [matchingCube] <;> omega) hfface
      have hrtf : φ.spin (matchingCube (p + (1, 0)) (k + 1)) = false :=
        monotone3_false_upper φ.spin φ.monotone (matchingCube (p + (1, 1)) k)
          (matchingCube (p + (1, 0)) (k + 1)) (by simp [matchingCube] <;> omega)
          (by simp [matchingCube] <;> omega) (by simp [matchingCube] <;> omega) hfface
      have hp₁ := diagonalHeight_true_at φ p k hptr
      have hp₂ := diagonalHeight_false_at φ p (k + 1) hpf
      have hr₁ := diagonalHeight_true_at φ (p + (1, 0)) k hrtrue
      have hr₂ := diagonalHeight_false_at φ (p + (1, 0)) (k + 1) hrtf
      simp [matchingEastStep, hzero]
      omega
    · have hnorm : q.val.2 = 2 := hmatch.symm.trans htwo
      have hbase : q.val.1 = matchingCube (p + (1, 1)) q.val.1.2.2 := by
        simpa [blackFaceBase, hnorm] using hcube
      let k := q.val.1.2.2
      have hsurf' := hsurf
      rw [hbase] at hsurf'
      have hrtrue : φ.spin (matchingCube (p + (1, 1)) k) = true := by
        simpa [k] using hsurf'.1
      have hpf : φ.spin (matchingCube p (k + 1)) = false := by
        have heq : q.val.1 + unitVec q.val.2 = matchingCube p (k + 1) := by
          rw [hbase, hnorm]
          ext <;> simp [matchingCube, unitVec] <;> ring
        rw [← heq]
        simpa [hnorm] using hsurf.2
      have hptr : φ.spin (matchingCube p k) = true :=
        monotone3_true_lower φ.spin φ.monotone (matchingCube p k)
          (matchingCube (p + (1, 1)) k) (by simp [matchingCube] <;> omega)
          (by simp [matchingCube] <;> omega) (by simp [matchingCube] <;> omega) hrtrue
      have hp₁ := diagonalHeight_true_at φ p k hptr
      have hp₂ := diagonalHeight_false_at φ p (k + 1) hpf
      have hr₁ := diagonalHeight_true_at φ (p + (1, 1)) k hrtrue
      have hle₁ := φ.diagonalHeight_north_le (p + (1, 0))
      have hle₂ := φ.diagonalHeight_east_le p
      have hpath : p + (1, 0) + (0, 1) = p + (1, 1) := by
        ext <;> simp
      rw [hpath] at hle₁
      simp [matchingEastStep, hzero]
      omega

private theorem PeriodicFootprintReference.diagonalHeight_north_step {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    φ.diagonalHeight (p + (0, 1)) = φ.diagonalHeight p +
      matchingNorthStep φ.matching p := by
  classical
  by_cases hone : φ.matching.val (whiteVertex p) = 1
  · let r := p - (1, 0)
    have hneighbor : lozengeNeighbor (blackVertex r) 1 = whiteVertex p := by
      simp [r, lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex]
    have hblack : φ.matching.val (blackVertex r) = 1 := by
      have h := φ.matching.choice_neighbor_iff (blackVertex r) 1
      rw [hneighbor] at h
      exact h.mp hone
    let q := φ.faceAt (blackVertex r)
    have hdata := φ.faceAt_black_data r
    have hfirst : (surfacePlaquetteEdge φ.spin q).1 = blackVertex r := by
      simpa [q] using hdata.1
    have hmatch : φ.matching.val (blackVertex r) = q.val.2 := by
      simpa [q] using hdata.2
    have hcube := surfaceFace_cube_eq_blackBase q r hfirst
    have hnorm : q.val.2 = 1 := hmatch.symm.trans hblack
    have hrp : r + (1, 0) = p := by
      dsimp [r]
      ext <;> simp
    have hbase : q.val.1 = matchingCube p q.val.1.2.2 := by
      simpa [blackFaceBase, hnorm, hrp] using hcube
    let k := q.val.1.2.2
    have hsurf : φ.spin q.val.1 = true ∧
        φ.spin (q.val.1 + unitVec q.val.2) = false := q.property
    have hsurf' := hsurf
    rw [hbase] at hsurf'
    have ht : φ.spin (matchingCube p k) = true := by simpa [k] using hsurf'.1
    have hf : φ.spin (matchingCube (p + (0, 1)) k) = false := by
      have heq : q.val.1 + unitVec q.val.2 = matchingCube (p + (0, 1)) k := by
        rw [hbase, hnorm]
        ext <;> simp [matchingCube, unitVec] <;> ring
      rw [← heq]
      simpa [hnorm] using hsurf.2
    have h₁ := diagonalHeight_true_at φ p k ht
    have h₂ := diagonalHeight_false_at φ (p + (0, 1)) k hf
    have h₃ := φ.diagonalHeight_north_ge p
    simp [matchingNorthStep, hone]
    omega
  · have hnotone : φ.matching.val (whiteVertex p) ≠ 1 := hone
    have hcases : φ.matching.val (whiteVertex p) = 0 ∨
        φ.matching.val (whiteVertex p) = 2 := by
      have hv : (φ.matching.val (whiteVertex p)).val < 3 :=
        (φ.matching.val (whiteVertex p)).isLt
      have hv' : (φ.matching.val (whiteVertex p)).val = 0 ∨
          (φ.matching.val (whiteVertex p)).val = 1 ∨
          (φ.matching.val (whiteVertex p)).val = 2 := by omega
      rcases hv' with hv' | hv' | hv'
      · exact Or.inl (Fin.ext hv')
      · exact False.elim (hnotone (Fin.ext hv'))
      · exact Or.inr (Fin.ext hv')
    rcases hcases with hzero | htwo
    · let r := p + (0, 1)
      have hneighbor : lozengeNeighbor (blackVertex r) 0 = whiteVertex p := by
        simp [r, lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex]
      have hblack : φ.matching.val (blackVertex r) = 0 := by
        have h := φ.matching.choice_neighbor_iff (blackVertex r) 0
        rw [hneighbor] at h
        exact h.mp hzero
      let q := φ.faceAt (blackVertex r)
      have hdata := φ.faceAt_black_data r
      have hfirst : (surfacePlaquetteEdge φ.spin q).1 = blackVertex r := by
        simpa [q] using hdata.1
      have hmatch : φ.matching.val (blackVertex r) = q.val.2 := by
        simpa [q] using hdata.2
      have hcube := surfaceFace_cube_eq_blackBase q r hfirst
      have hnorm : q.val.2 = 0 := hmatch.symm.trans hblack
      have hbase : q.val.1 = matchingCube r q.val.1.2.2 := by
        simpa [blackFaceBase, hnorm] using hcube
      let k := q.val.1.2.2
      have hsurf : φ.spin q.val.1 = true ∧
          φ.spin (q.val.1 + unitVec q.val.2) = false := q.property
      have hsurf' := hsurf
      rw [hbase] at hsurf'
      have ht : φ.spin (matchingCube r k) = true := by simpa [k] using hsurf'.1
      have hf : φ.spin (matchingCube (r + (1, 0)) k) = false := by
        have heq : q.val.1 + unitVec q.val.2 = matchingCube (r + (1, 0)) k := by
          rw [hbase, hnorm]
          ext <;> simp [matchingCube, unitVec] <;> ring
        rw [← heq]
        simpa [hnorm] using hsurf.2
      have htp : φ.spin (matchingCube p k) = true :=
        monotone3_true_lower φ.spin φ.monotone (matchingCube p k)
          (matchingCube r k) (by simp [r, matchingCube] <;> omega)
          (by simp [r, matchingCube] <;> omega) (by simp [r, matchingCube] <;> omega) ht
      have hfp : φ.spin (matchingCube p (k + 1)) = false :=
        monotone3_false_upper φ.spin φ.monotone (matchingCube (r + (1, 0)) k)
          (matchingCube p (k + 1)) (by simp [r, matchingCube] <;> omega)
          (by simp [r, matchingCube] <;> omega) (by simp [r, matchingCube] <;> omega) hf
      have hfr : φ.spin (matchingCube r (k + 1)) = false :=
        monotone3_false_upper φ.spin φ.monotone (matchingCube (r + (1, 0)) k)
          (matchingCube r (k + 1)) (by simp [r, matchingCube] <;> omega)
          (by simp [r, matchingCube] <;> omega) (by simp [r, matchingCube] <;> omega) hf
      have hp₁ := diagonalHeight_true_at φ p k htp
      have hp₂ := diagonalHeight_false_at φ p (k + 1) hfp
      have hr₁ := diagonalHeight_true_at φ r k ht
      have hr₂ := diagonalHeight_false_at φ r (k + 1) hfr
      simp [r] at hr₁ hr₂
      simp [matchingNorthStep, hone]
      omega
    · have hneighbor : lozengeNeighbor (blackVertex p) 2 = whiteVertex p := by
        simp [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex]
      have hblack : φ.matching.val (blackVertex p) = 2 := by
        have h := φ.matching.choice_neighbor_iff (blackVertex p) 2
        rw [hneighbor] at h
        exact h.mp htwo
      let q := φ.faceAt (blackVertex p)
      have hdata := φ.faceAt_black_data p
      have hfirst : (surfacePlaquetteEdge φ.spin q).1 = blackVertex p := by
        simpa [q] using hdata.1
      have hmatch : φ.matching.val (blackVertex p) = q.val.2 := by
        simpa [q] using hdata.2
      have hcube := surfaceFace_cube_eq_blackBase q p hfirst
      have hnorm : q.val.2 = 2 := hmatch.symm.trans hblack
      have hbase : q.val.1 = matchingCube (p + (1, 1)) q.val.1.2.2 := by
        simpa [blackFaceBase, hnorm] using hcube
      let k := q.val.1.2.2
      have hsurf : φ.spin q.val.1 = true ∧
          φ.spin (q.val.1 + unitVec q.val.2) = false := q.property
      have hsurf' := hsurf
      rw [hbase] at hsurf'
      have ht : φ.spin (matchingCube (p + (1, 1)) k) = true := by
        simpa [k] using hsurf'.1
      have hf : φ.spin (matchingCube p (k + 1)) = false := by
        have heq : q.val.1 + unitVec q.val.2 = matchingCube p (k + 1) := by
          rw [hbase, hnorm]
          ext <;> simp [matchingCube, unitVec] <;> ring
        rw [← heq]
        simpa [hnorm] using hsurf.2
      have htp : φ.spin (matchingCube p k) = true :=
        monotone3_true_lower φ.spin φ.monotone (matchingCube p k)
          (matchingCube (p + (1, 1)) k) (by simp [matchingCube] <;> omega)
          (by simp [matchingCube] <;> omega) (by simp [matchingCube] <;> omega) ht
      have htr : φ.spin (matchingCube (p + (0, 1)) k) = true :=
        monotone3_true_lower φ.spin φ.monotone (matchingCube (p + (0, 1)) k)
          (matchingCube (p + (1, 1)) k) (by simp [matchingCube] <;> omega)
          (by simp [matchingCube] <;> omega) (by simp [matchingCube] <;> omega) ht
      have hfp : φ.spin (matchingCube (p + (0, 1)) (k + 1)) = false :=
        monotone3_false_upper φ.spin φ.monotone (matchingCube p (k + 1))
          (matchingCube (p + (0, 1)) (k + 1)) (by simp [matchingCube] <;> omega)
          (by simp [matchingCube] <;> omega) (by simp [matchingCube] <;> omega) hf
      have hp₁ := diagonalHeight_true_at φ p k htp
      have hp₂ := diagonalHeight_false_at φ p (k + 1) hf
      have hr₁ := diagonalHeight_true_at φ (p + (0, 1)) k htr
      have hr₂ := diagonalHeight_false_at φ (p + (0, 1)) (k + 1) hfp
      simp [matchingNorthStep, hone]
      omega

/-- The reference cutoff height agrees with its matching height up to the
single diagonal translation fixed at the origin (§4.1.1 [`sec:canonical-extension`]). -/
theorem PeriodicFootprintReference.diagonalHeight_eq_matchingHeight
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    φ.diagonalHeight p = matchingHeight φ.matching p + φ.diagonalHeight 0 :=
  matchingHeight_unique φ.matching φ.diagonalHeight
    (fun q => φ.diagonalHeight_east_step q)
    (fun q => φ.diagonalHeight_north_step q) p

private theorem PeriodicFootprintReference.diagonalHeight_period
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    φ.diagonalHeight (diagonalPeriods n Θ₁ Θ₂ p) =
      φ.diagonalHeight 0 + (physicalPeriods n Θ₁ Θ₂ p).2.2 := by
  let γ := physicalPeriods n Θ₁ Θ₂ p
  let t := diagonalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  have hcube (k : ℤ) : matchingCube t (k + γ.2.2) = matchingCube 0 k + γ := by
    ext <;> simp [t, γ, matchingCube, diagonalPeriods_apply, physicalPeriods] <;> ring_nf
  have hspin (k : ℤ) : φ.spin (matchingCube t (k + γ.2.2)) =
      φ.spin (matchingCube 0 k) := by
    rw [hcube k]
    exact φ.periodic (matchingCube 0 k) γ hγ
  have hcut (k : ℤ) :
      (k + γ.2.2 ≤ φ.diagonalHeight t) ↔ k ≤ φ.diagonalHeight 0 := by
    constructor
    · intro hk
      have hs := (φ.diagonalHeight_graph t (k + γ.2.2)).2 hk
      rw [hspin k] at hs
      exact (φ.diagonalHeight_graph 0 k).1 hs
    · intro hk
      have hs := (φ.diagonalHeight_graph 0 k).2 hk
      rw [← hspin k] at hs
      exact (φ.diagonalHeight_graph t (k + γ.2.2)).1 hs
  have hlow : φ.diagonalHeight 0 + γ.2.2 ≤ φ.diagonalHeight t := by
    simpa using (hcut (φ.diagonalHeight 0)).2 le_rfl
  have hnot : ¬ (φ.diagonalHeight 0 + 1 + γ.2.2 ≤ φ.diagonalHeight t) := by
    intro h
    have hh := (hcut (φ.diagonalHeight 0 + 1)).mp h
    omega
  change φ.diagonalHeight t = φ.diagonalHeight 0 + γ.2.2
  omega

private theorem cube_eq_of_diagProj_and_third {a b : Cube}
    (h : diagProj a = diagProj b) (hz : a.2.2 = b.2.2) : a = b := by
  rcases a with ⟨x, y, z⟩
  rcases b with ⟨u, v, w⟩
  have h₁ : x - z = u - w := by
    have hh := congrArg Prod.fst h
    simpa [diagProj] using hh
  have h₂ : y - z = v - w := by
    have hh := congrArg (fun q : HexCoord => q.2) h
    simpa [diagProj] using hh
  have h₃ : z = w := hz
  simp only [Prod.mk.injEq]
  constructor <;> omega

/-- The reference surface is the matching surface after one global diagonal
translation, on its whole cube carrier. -/
theorem PeriodicFootprintReference.spin_eq_matchingSurface_translate
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (c : Cube) :
    φ.spin c = matchingSurface φ.matching
      (c - (φ.diagonalHeight 0, φ.diagonalHeight 0, φ.diagonalHeight 0)) := by
  let p := diagProj c
  let z := c.2.2
  have hc : c = matchingCube p z := by
    apply cube_eq_of_diagProj_and_third
    · simp [p, diagProj, matchingCube]
    · simp [z, matchingCube]
  have hspin : φ.spin (matchingCube p z) = decide (z ≤ φ.diagonalHeight p) := by
    have hgraph := φ.diagonalHeight_graph p z
    cases hv : φ.spin (matchingCube p z) with
    | false =>
        have hn : ¬ z ≤ φ.diagonalHeight p := by
          intro hz
          have hh := hgraph.mpr hz
          rw [hv] at hh
          contradiction
        simp [hv, hn]
    | true =>
        have hz : z ≤ φ.diagonalHeight p := hgraph.mp hv
        simp [hv, hz]
  rw [hc, hspin]
  have hshift : matchingCube p z -
      (φ.diagonalHeight 0, φ.diagonalHeight 0, φ.diagonalHeight 0) =
        matchingCube p (z - φ.diagonalHeight 0) := by
    ext <;> simp [matchingCube] <;> omega
  rw [hshift, matchingSurface_diagonal_ends]
  exact Bool.decide_congr (by
    rw [φ.diagonalHeight_eq_matchingHeight p]
    omega)

/-- The face at a black triangle in the reference surface is the matching's
canonical face, translated by the same diagonal constant (§4.1.1 [`sec:canonical-extension`]). -/
theorem PeriodicFootprintReference.faceAt_black_cube_eq
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (p : HexCoord) :
    (φ.faceAt (blackVertex p)).val.1 =
      matchingFaceCube φ.matching p +
        (φ.diagonalHeight 0, φ.diagonalHeight 0, φ.diagonalHeight 0) := by
  let q := φ.faceAt (blackVertex p)
  let δ : Cube := (φ.diagonalHeight 0, φ.diagonalHeight 0, φ.diagonalHeight 0)
  have hdata := φ.faceAt_black_data p
  have hfirst : (surfacePlaquetteEdge φ.spin q).1 = blackVertex p := by
    simpa [q] using hdata.1
  have hproperty : IsSurfacePlaquette (matchingSurface φ.matching)
      (q.val.1 - δ) q.val.2 := by
    constructor
    · have h := φ.spin_eq_matchingSurface_translate q.val.1
      rw [q.property.1] at h
      exact h.symm
    · have h := φ.spin_eq_matchingSurface_translate (q.val.1 + unitVec q.val.2)
      rw [q.property.2] at h
      have hcube : q.val.1 + unitVec q.val.2 - δ =
          (q.val.1 - δ) + unitVec q.val.2 := by abel
      rw [hcube] at h
      exact h.symm
  let q' : SurfacePlaquette (matchingSurface φ.matching) :=
    ⟨(q.val.1 - δ, q.val.2), hproperty⟩
  have hdiag : diagProj (q.val.1 - δ) = diagProj q.val.1 := by
    rcases q.val.1 with ⟨x, y, z⟩
    simp [δ, diagProj]
  have hedge : surfacePlaquetteEdge (matchingSurface φ.matching) q' =
      surfacePlaquetteEdge φ.spin q := by
    change plaquetteEdge (q.val.1 - δ) q.val.2 = plaquetteEdge q.val.1 q.val.2
    simp [plaquetteEdge, hdiag]
  have hq'first : (surfacePlaquetteEdge (matchingSurface φ.matching) q').1 =
      blackVertex p := by
    rw [hedge]
    exact hfirst
  obtain ⟨p', hp'orient, hp'cube⟩ :=
    matchingSurface_face φ.matching q'.val.1 q'.val.2 q'.property
  have hcanonicalFirst :
      (surfacePlaquetteEdge (matchingSurface φ.matching) q').1 = blackVertex p' := by
    change (plaquetteEdge q'.val.1 q'.val.2).1 = blackVertex p'
    rw [hp'cube, ← hp'orient]
    exact congrArg Prod.fst (matchingFaceCube_edge φ.matching p')
  have hp' : p' = p := by
    have h := congrArg (fun v : HexVertex => v.1) (hcanonicalFirst.symm.trans hq'first)
    simpa [blackVertex] using h
  have hcube := hp'cube
  rw [hp'] at hcube
  change q.val.1 - δ = matchingFaceCube φ.matching p at hcube
  calc
    q.val.1 = (q.val.1 - δ) + δ := by abel
    _ = matchingFaceCube φ.matching p + δ := by rw [hcube]

/-- A reference whose whole 3D period action is physical induces a matching
in the physical period sector (§4.1.1 [`sec:canonical-extension`]). -/
theorem PeriodicFootprintReference.gammaCompatibleMatching
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    GammaCompatibleMatching n Θ₁ Θ₂ φ.matching := by
  intro p
  let t : diagonalLattice n Θ₁ Θ₂ :=
    ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hheight : matchingHeight φ.matching t.val = γ.2.2 := by
    have hperiod := φ.diagonalHeight_period p
    have hgraph := φ.diagonalHeight_eq_matchingHeight (diagonalPeriods n Θ₁ Θ₂ p)
    change φ.diagonalHeight (diagonalPeriods n Θ₁ Θ₂ p) =
      φ.diagonalHeight 0 + γ.2.2 at hperiod
    rw [hgraph] at hperiod
    change matchingHeight φ.matching (diagonalPeriods n Θ₁ Θ₂ p) = γ.2.2
    omega
  have hproj : diagProj (matchingPeriodHom φ.matching t) = diagProj γ := by
    change diagonalProjection (matchingPeriodHom φ.matching t) = diagonalProjection γ
    rw [matchingPeriodHom_projection]
    rfl
  have hz : (matchingPeriodHom φ.matching t).2.2 = γ.2.2 := by
    change matchingHeight φ.matching t.val = γ.2.2
    exact hheight
  exact cube_eq_of_diagProj_and_third hproj hz

end
end TiltedIsing.Impl.Lozenge
