-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureMatchingDet

/-!
# Supported permutations and torus matchings

This module identifies permutations supported on the three honeycomb offsets
with the square-torus orientation matching carrier (§5.1 [`sec:fat-determinant`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- A permutation is supported when every black row maps to one of its three
honeycomb neighbors in reflected Fourier coordinates. -/
def squareTorusPermSupported (n : ℕ)
    (σ : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3))) : Prop :=
  ∀ q, ∃ i : Fin 3, σ q = q + squareTorusFourierOffset n i

/-- The finite type of supported row permutations. -/
abbrev SquareTorusSupportedPerm (n : ℕ) :=
  {σ : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)) //
    squareTorusPermSupported n σ}

/-- A supported permutation determines a perfect matching through its forward
map on black vertices and inverse map on white vertices. -/
noncomputable def squareTorusSupportedPermTorusMatching (n : ℕ)
    (σ : SquareTorusSupportedPerm n) :
    HoneycombTorusMatching (squareHoneycombPeriod n) := by
  classical
  let e := squareTorusReflectedCoordinateEquiv n
  refine ⟨fun v => if v.2 then
      (e.symm (σ.val (e v.1)), false) else
      (e.symm (σ.val.symm (e v.1)), true), ?_, ?_⟩
  · intro v
    rcases v with ⟨q, b⟩
    cases b
    · let p := σ.val.symm (e q)
      let i := Classical.choose (σ.property p)
      have hi : σ.val p = p + squareTorusFourierOffset n i :=
        Classical.choose_spec (σ.property p)
      have hp : e q = p + squareTorusFourierOffset n i := by
        calc
          e q = σ.val p := by simp [p]
          _ = p + squareTorusFourierOffset n i := hi
      have hneighbor :
          quotientNeighbor (squareHoneycombPeriod n) (e.symm p, true) i = (q, false) := by
        apply Prod.ext
        · apply e.injective
          rw [squareTorusReflectedCoordinateEquiv_neighbor]
          rw [e.apply_symm_apply]
          exact hp.symm
        · rfl
      refine ⟨i, ?_⟩
      change (e.symm (σ.val.symm (e q)), true) = quotientNeighbor
        (squareHoneycombPeriod n) (q, false) i
      have hinv := quotientNeighbor_involutive (squareHoneycombPeriod n) i
        (e.symm p, true)
      change quotientNeighbor (squareHoneycombPeriod n)
        (quotientNeighbor (squareHoneycombPeriod n) (e.symm p, true) i) i =
          (e.symm p, true) at hinv
      rw [hneighbor] at hinv
      simpa [p] using hinv.symm
    · let i := Classical.choose (σ.property (e q))
      have hi : σ.val (e q) = e q + squareTorusFourierOffset n i :=
        Classical.choose_spec (σ.property (e q))
      refine ⟨i, ?_⟩
      change (e.symm (σ.val (e q)), false) = quotientNeighbor
        (squareHoneycombPeriod n) (q, true) i
      apply Prod.ext
      · apply e.injective
        rw [squareTorusReflectedCoordinateEquiv_neighbor]
        simpa using hi
      · rfl
  · intro v
    rcases v with ⟨q, b⟩
    cases b <;> simp [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- The orientation field extracted from the supported permutation's torus
matching. -/
noncomputable def squareTorusSupportedPermToMatching (n : ℕ)
    (σ : SquareTorusSupportedPerm n) : SquareTorusOrientationMatching n := by
  classical
  let T := squareTorusSupportedPermTorusMatching n σ
  refine ⟨T.orientation, ?_⟩
  intro v
  have h := T.orientation_mate_of_injective (squareHoneycombNeighbor_injective n) v
  rw [T.orientation_spec] at h
  exact h

/-- The extracted matching has exactly the supported permutation as its row
map. -/
theorem squareTorusSupportedPermToMatching_perm (n : ℕ)
    (σ : SquareTorusSupportedPerm n) :
    squareTorusOrientationMatchingPerm
        (squareTorusSupportedPermToMatching n σ) = σ.val := by
  classical
  apply Equiv.ext
  intro q
  let e := squareTorusReflectedCoordinateEquiv n
  let q' := e.symm q
  let i := Classical.choose (σ.property q)
  have hi : σ.val q = q + squareTorusFourierOffset n i :=
    Classical.choose_spec (σ.property q)
  have hneighbor :
      quotientNeighbor (squareHoneycombPeriod n) (q', true) i =
        (e.symm (σ.val q), false) := by
    apply Prod.ext
    · apply e.injective
      rw [squareTorusReflectedCoordinateEquiv_neighbor]
      rw [show e q' = q by simp [q']]
      simpa using hi.symm
    · rfl
  have hlabel :
      (squareTorusSupportedPermTorusMatching n σ).orientation (q', true) = i := by
    apply squareHoneycombNeighbor_injective n (q', true)
    have hmate :
        (squareTorusSupportedPermTorusMatching n σ).mate (q', true) =
          (e.symm (σ.val q), false) := by
      simp only [squareTorusSupportedPermTorusMatching, ↓reduceIte]
      rw [show e q' = q by simp [q']]
    exact ((squareTorusSupportedPermTorusMatching n σ).orientation_spec
      (q', true)).symm.trans (hmate.trans hneighbor.symm)
  have hq : e q' = q := by simp [q']
  rw [show q = e q' from hq.symm]
  rw [squareTorusOrientationMatchingPerm_apply]
  have hlabel' :
      (squareTorusSupportedPermToMatching n σ).val (q', true) = i := by
    simpa [squareTorusSupportedPermToMatching] using hlabel
  calc
    e q' + squareTorusFourierOffset n
        ((squareTorusSupportedPermToMatching n σ).val (q', true)) =
        e q' + squareTorusFourierOffset n i := by rw [hlabel']
    _ = σ.val (e q') := by rw [hq]; exact hi.symm

/-- Every square-torus matching induces a supported permutation. -/
theorem squareTorusOrientationMatchingPerm_supported (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    squareTorusPermSupported n (squareTorusOrientationMatchingPerm M) := by
  intro q
  let i := M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true)
  refine ⟨i, ?_⟩
  have h := squareTorusOrientationMatchingPerm_apply n M
    ((squareTorusReflectedCoordinateEquiv n).symm q)
  simpa using h

/-- The three Fourier offsets are distinct for every side length n + 3. -/
theorem squareTorusFourierOffset_injective (n : ℕ) :
    Function.Injective (squareTorusFourierOffset n) := by
  intro i j hij
  have h10 : (1 : ZMod (n + 3)) ≠ 0 := by
    intro h
    have hdiv : n + 3 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (n + 3)).mp h
    have hle : n + 3 ≤ 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have h01 : (0 : ZMod (n + 3)) ≠ 1 := Ne.symm h10
  fin_cases i <;> fin_cases j <;>
    simp [squareTorusFourierOffset, h10, h01] at hij ⊢

/-- Equal row permutations force equal orientation labels at every black
triangle. -/
theorem squareTorusOrientationMatching_val_eq_of_perm_eq (n : ℕ)
    (M N : SquareTorusOrientationMatching n)
    (hperm : squareTorusOrientationMatchingPerm M =
      squareTorusOrientationMatchingPerm N)
    (q : HexCoord ⧸ squareHoneycombPeriod n) :
    M.val (q, true) = N.val (q, true) := by
  have hrow := congrArg
    (fun p : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)) =>
      p (squareTorusReflectedCoordinateEquiv n q)) hperm
  rw [squareTorusOrientationMatchingPerm_apply n M q,
    squareTorusOrientationMatchingPerm_apply n N q] at hrow
  apply squareTorusFourierOffset_injective n
  exact add_left_cancel hrow

/-- The canonical torus mate map retains the matching's recorded edge label. -/
theorem squareTorusOrientationMatching_toTorus_orientation (n : ℕ)
    (M : SquareTorusOrientationMatching n)
    (v : QuotientHexVertex (squareHoneycombPeriod n)) :
    M.toTorus.orientation v = M.val v := by
  apply squareHoneycombNeighbor_injective n v
  rw [← M.toTorus.orientation_spec]
  rfl

/-- The induced row permutation determines the whole orientation matching. -/
theorem squareTorusOrientationMatching_eq_of_perm_eq (n : ℕ)
    (M N : SquareTorusOrientationMatching n)
    (hperm : squareTorusOrientationMatchingPerm M =
      squareTorusOrientationMatchingPerm N) : M = N := by
  apply Subtype.ext
  funext v
  rcases v with ⟨q, b⟩
  cases b with
  | false =>
    let v := (q, false)
    let bM := ((M.toTorus.mate v).1, true)
    have hcolorM : (M.toTorus.mate v).2 = true := by
      rw [M.toTorus.orientation_spec]
      simp [v, quotientNeighbor]
    have hmateM : M.toTorus.mate v = bM := by
      exact Prod.ext rfl hcolorM
    have hmateMback : M.toTorus.mate bM = v := by
      have h := M.toTorus.involutive v
      rw [hmateM] at h
      exact h
    have hblackVal := squareTorusOrientationMatching_val_eq_of_perm_eq n M N hperm bM.1
    have hNorient := squareTorusOrientationMatching_toTorus_orientation n N bM
    have hMorient := squareTorusOrientationMatching_toTorus_orientation n M bM
    have hmateNb : N.toTorus.mate bM = M.toTorus.mate bM := by
      rw [N.toTorus.orientation_spec, M.toTorus.orientation_spec,
        hNorient, hMorient, hblackVal]
    have hmateNback : N.toTorus.mate v = bM := by
      have h := N.toTorus.involutive bM
      rw [hmateNb, hmateMback] at h
      exact h
    have hMlabel : M.val bM = M.val v := by
      have h := M.property v
      change M.val (M.toTorus.mate v) = M.val v at h
      rw [hmateM] at h
      exact h
    have hNlabel : N.val bM = N.val v := by
      have h := N.property v
      change N.val (N.toTorus.mate v) = N.val v at h
      rw [hmateNback] at h
      exact h
    exact hMlabel.symm.trans (hblackVal.trans hNlabel)
  | true =>
    exact squareTorusOrientationMatching_val_eq_of_perm_eq n M N hperm q

/-- Supported row permutations and square-torus orientation matchings are
equivalent finite carriers. -/
noncomputable def squareTorusSupportedPermMatchingEquiv (n : ℕ) :
    SquareTorusSupportedPerm n ≃ SquareTorusOrientationMatching n where
  toFun := squareTorusSupportedPermToMatching n
  invFun M := ⟨squareTorusOrientationMatchingPerm M,
    squareTorusOrientationMatchingPerm_supported n M⟩
  left_inv σ := by
    apply Subtype.ext
    exact squareTorusSupportedPermToMatching_perm n σ
  right_inv M :=
    squareTorusOrientationMatching_eq_of_perm_eq n
      (squareTorusSupportedPermToMatching n
        ⟨squareTorusOrientationMatchingPerm M,
          squareTorusOrientationMatchingPerm_supported n M⟩)
      M (squareTorusSupportedPermToMatching_perm n
        ⟨squareTorusOrientationMatchingPerm M,
          squareTorusOrientationMatchingPerm_supported n M⟩)

end TiltedIsing.Impl.Dimers

end
