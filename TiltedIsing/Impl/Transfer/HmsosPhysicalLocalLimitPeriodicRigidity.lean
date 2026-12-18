-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnchoringRigidity
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationShift

/-! # Anchoring whole periodic spin changes

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. This argument uses a finite
physical column interval, rather than finiteness of the whole defect.
It therefore applies to wrapping defects as well.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The full relative change function, without a spatial cutoff. -/
def hmsosFullSpinChange (φ σ : Cube → Bool) (c : Cube) : Bool := decide (σ c ≠ φ c)

/-- A nontrivial sorting-preserving change removes an occupied cube. -/
theorem hmsosFullSpinChange_removed (φ : PlanarFootprintReference) (σ : Cube → Bool)
    (he : HasFiberEnds 2 σ) (hs : tetris 2 σ = φ.spin) (hne : σ ≠ φ.spin) :
    ∃ c, σ c = false ∧ φ.spin c = true := by
  by_contra hn
  have hle (c : Cube) : φ.spin c ≤ σ c := by
    cases hφ : φ.spin c <;> cases hσ : σ c <;> simp_all
  apply hne
  funext c
  have hq := tetris_preserves_charge 2 σ he c
  rw [hs] at hq
  have hh := hmsosFiber_eq_of_le_of_charge_eq (fiber 2 φ.spin c) (fiber 2 σ c)
    (φ.ends 2 c) (he c) (fun z => hle (setCubeCoord c 2 z)) hq
  exact (congrFun hh c.2.2).symm

/-- A positive lift shift of a nontrivial full change cannot remain
physical over the same reference. Only monotonicity in the physical
height direction is used; supports may wrap. -/
theorem hmsosFullSpinChange_not_shift_of_pos
    (φ : PlanarFootprintReference) (σ τ : Cube → Bool)
    (he : HasFiberEnds 2 σ) (hs : tetris 2 σ = φ.spin) (hne : σ ≠ φ.spin)
    (hσ : ∀ c, σ (stepCube c 1) ≤ σ c)
    (hτ : ∀ c, τ (stepCube c 1) ≤ τ c)
    (k : ℤ) (hk : 0 < k)
    (hchange : ∀ c, hmsosFullSpinChange φ.spin τ c =
      hmsosFullSpinChange φ.spin σ (c + (k,k,k))) : False := by
  obtain ⟨c, hσc, hφc⟩ := hmsosFullSpinChange_removed φ σ he hs hne
  let T : Set ℤ := {z | c.2.1 ≤ z ∧ φ.spin (c.1,z,c.2.2) = true}
  have hTf : T.Finite := by
    obtain ⟨b, hb⟩ := (φ.ends 1 c).2
    apply (Set.finite_Ico c.2.1 b).subset
    rintro z ⟨hz, hv⟩
    refine ⟨hz, ?_⟩
    by_contra hn
    have hh := hb z (by omega)
    change φ.spin (c.1,z,c.2.2) = false at hh
    simp_all
  have hcT : c.2.1 ∈ hTf.toFinset := by simpa [T] using hφc
  let m := hTf.toFinset.max' ⟨_,hcT⟩
  have hcm : c.2.1 ≤ m := Finset.le_max' _ _ hcT
  have hmT : m ∈ T := hTf.mem_toFinset.mp (Finset.max'_mem _ _)
  have hσanti : Antitone (fun z : ℤ => σ (c.1,z,c.2.2)) :=
    antitone_int_of_succ_le (fun z => hσ (c.1,z,c.2.2))
  have hσm : σ (c.1,m,c.2.2) = false :=
    le_antisymm (hσc ▸ hσanti hcm) bot_le
  have hσnext : σ (c.1,m+1,c.2.2) = false :=
    le_antisymm (hσc ▸ hσanti (show c.2.1 ≤ m+1 by omega)) bot_le
  have hφnext : φ.spin (c.1,m+1,c.2.2) = false := by
    cases hv : φ.spin (c.1,m+1,c.2.2)
    · rfl
    · have ht : m+1 ∈ hTf.toFinset := hTf.mem_toFinset.mpr ⟨by omega,hv⟩
      have hh := Finset.le_max' hTf.toFinset _ ht
      change m+1 ≤ m at hh
      omega
  let low : Cube := c - (k,k,k)
  let high : Cube := (c.1-k,m-k+1,c.2.2-k)
  have hφlow : φ.spin low = true := by
    have hh := hmsosPlanarReference_antitone_cube φ (show low ≤ c from
      ⟨by dsimp [low]; omega, by dsimp [low]; omega, by dsimp [low]; omega⟩)
    exact le_antisymm le_top (hφc ▸ hh)
  have hφhigh : φ.spin high = true := by
    have hh := hmsosPlanarReference_antitone_cube φ
      (show high ≤ (c.1,m,c.2.2) from ⟨by dsimp [high]; omega,
        by dsimp [high]; omega, by dsimp [high]; omega⟩)
    exact le_antisymm le_top (hmT.2 ▸ hh)
  have hτlow : τ low = false := by
    have hh := hchange low
    have hlow : low + (k,k,k) = c := sub_add_cancel _ _
    rw [hlow] at hh
    simp only [hmsosFullSpinChange, hφlow, hσc, hφc] at hh
    cases hv : τ low <;> simp_all
  have hτhigh : τ high = true := by
    have hh := hchange high
    have hhigh : high + (k,k,k) = (c.1,m+1,c.2.2) := by
      ext <;> simp [high] <;> ring
    rw [hhigh] at hh
    simp only [hmsosFullSpinChange, hφhigh, hσnext, hφnext] at hh
    cases hv : τ high <;> simp_all
  have hτanti : Antitone (fun z : ℤ => τ (c.1-k,z,c.2.2-k)) :=
    antitone_int_of_succ_le (fun z => hτ (c.1-k,z,c.2.2-k))
  have hh := hτanti (show c.2.1-k ≤ m-k+1 by omega)
  change τ high ≤ τ low at hh
  rw [hτhigh, hτlow] at hh
  exact Bool.false_ne_true (hh rfl)

/-- Common-list quotienting loses no full physical state over a fixed
reference lift, including on the periodic carrier. -/
theorem hmsosFullSpinChange_eq_of_commonShift
    (φ : PlanarFootprintReference) (σ τ : Cube → Bool)
    (heσ : HasFiberEnds 2 σ) (hsσ : tetris 2 σ = φ.spin)
    (heτ : HasFiberEnds 2 τ) (hsτ : tetris 2 τ = φ.spin)
    (hσ : ∀ c, σ (stepCube c 1) ≤ σ c)
    (hτ : ∀ c, τ (stepCube c 1) ≤ τ c)
    (k : ℤ) (hchange : ∀ c, hmsosFullSpinChange φ.spin τ c =
      hmsosFullSpinChange φ.spin σ (c + (k,k,k))) : σ = τ := by
  by_cases hne : σ = φ.spin
  · subst σ
    funext c
    have hh := hchange c
    cases h₁ : τ c <;> cases h₂ : φ.spin c <;> simp_all [hmsosFullSpinChange]
  have hτne : τ ≠ φ.spin := by
    intro heq
    apply hne
    funext c
    have hh := hchange (c - (k,k,k))
    rw [sub_add_cancel, heq] at hh
    simpa [hmsosFullSpinChange] using hh.symm
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hback (c : Cube) : hmsosFullSpinChange φ.spin σ c =
        hmsosFullSpinChange φ.spin τ (c + (-k,-k,-k)) := by
      have hh := hchange (c + (-k,-k,-k))
      have hc : c + (-k,-k,-k) + (k,k,k) = c := by
        ext <;> simp <;> ring
      rw [hc] at hh
      exact hh.symm
    exact (hmsosFullSpinChange_not_shift_of_pos φ τ σ heτ hsτ hτne hτ hσ (-k)
      (by omega) hback).elim
  · subst k
    funext c
    have hh := hchange c
    simp only [show (0,0,0) = (0 : Cube) from rfl, add_zero, hmsosFullSpinChange] at hh
    cases h₁ : σ c <;> cases h₂ : τ c <;> cases h₃ : φ.spin c <;> simp_all
  · exact (hmsosFullSpinChange_not_shift_of_pos φ σ τ heσ hsσ hne hσ hτ k hk hchange).elim

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosFullSpinChange_removed`

```lean
theorem hmsosFullSpinChange_removed (φ : PlanarFootprintReference) (σ : Cube → Bool)
 (he: HasFiberEnds 2 σ) (hs: tetris 2 σ = φ.spin) (hne: σ ≠ φ.spin):
 ∃ c, σ c = false ∧ φ.spin c = true
```

### `hmsosFullSpinChange_not_shift_of_pos`

```lean
theorem hmsosFullSpinChange_not_shift_of_pos
 (φ : PlanarFootprintReference) (σ τ : Cube → Bool)
 (he: HasFiberEnds 2 σ) (hs: tetris 2 σ = φ.spin) (hne: σ ≠ φ.spin)
 (hσ : ∀ c, σ (stepCube c 1) ≤ σ c)
 (hτ : ∀ c, τ (stepCube c 1) ≤ τ c)
 (k: ℤ) (hk: 0 < k)
 (hchange: ∀ c, hmsosFullSpinChange φ.spin τ c =
 hmsosFullSpinChange φ.spin σ (c + (k,k,k))): False
```

### `hmsosFullSpinChange_eq_of_commonShift`

```lean
theorem hmsosFullSpinChange_eq_of_commonShift
 (φ : PlanarFootprintReference) (σ τ : Cube → Bool)
 (heσ : HasFiberEnds 2 σ) (hsσ : tetris 2 σ = φ.spin)
 (heτ : HasFiberEnds 2 τ) (hsτ : tetris 2 τ = φ.spin)
 (hσ : ∀ c, σ (stepCube c 1) ≤ σ c)
 (hτ : ∀ c, τ (stepCube c 1) ≤ τ c)
 (k: ℤ) (hchange: ∀ c, hmsosFullSpinChange φ.spin τ c =
 hmsosFullSpinChange φ.spin σ (c + (k,k,k))): σ = τ
```

-/
