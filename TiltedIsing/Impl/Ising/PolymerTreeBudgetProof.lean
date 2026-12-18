-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PolymerTreeBudget
public import TiltedIsing.Impl.Ising.GasRepresentationProof

import Mathlib.Tactic

/-!
# Contour counting for the polymer tree budget

This module develops the quotient support carrier needed to count contours by rooted plaquette
animals (§6.6.1 [`sec:ising-bubbles`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

/-- Disagreement bonds in one horizontal period cell (§6.6.1 [`sec:ising-bubbles`]). -/
def polymerCellDisagreements (n : ℕ+) (τ : Cube → Bool) : Set Bond :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2)}

/-- A flat end-separating reference configuration, used to reduce a zero-end contour filling to
the finite tilted Ising configuration space. -/
private noncomputable def polymerReferenceLevel (n Θ₁ Θ₂ : ℕ+) (c : Cube) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

private noncomputable def polymerReferenceConfig (n Θ₁ Θ₂ : ℕ+) : Cube → Bool :=
  fun c => decide (polymerReferenceLevel n Θ₁ Θ₂ c < 0)

private theorem polymerReferenceLevel_period₁ (n Θ₁ Θ₂ : ℕ+) (c : Cube) :
    polymerReferenceLevel n Θ₁ Θ₂
        (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
      polymerReferenceLevel n Θ₁ Θ₂ c := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold polymerReferenceLevel
  push_cast
  field_simp
  ring

private theorem polymerReferenceLevel_period₂ (n Θ₁ Θ₂ : ℕ+) (c : Cube) :
    polymerReferenceLevel n Θ₁ Θ₂
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
      polymerReferenceLevel n Θ₁ Θ₂ c := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold polymerReferenceLevel
  push_cast
  field_simp
  ring

private theorem polymerReferenceConfig_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    polymerReferenceConfig n Θ₁ Θ₂ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  change (∀ c : Cube,
      polymerReferenceConfig n Θ₁ Θ₂
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        polymerReferenceConfig n Θ₁ Θ₂ c ∧
      polymerReferenceConfig n Θ₁ Θ₂
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        polymerReferenceConfig n Θ₁ Θ₂ c) ∧
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      polymerReferenceConfig n Θ₁ Θ₂ c = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      polymerReferenceConfig n Θ₁ Θ₂ c = false)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · simp only [polymerReferenceConfig, polymerReferenceLevel_period₁]
    · simp only [polymerReferenceConfig, polymerReferenceLevel_period₂]
  · intro c hc
    change decide (polymerReferenceLevel n Θ₁ Θ₂ c < 0) = true
    apply decide_eq_true
    dsimp [TiltedIsing.InBottomSlab] at hc
    unfold polymerReferenceLevel
    linarith
  · intro c hc
    change decide (polymerReferenceLevel n Θ₁ Θ₂ c < 0) = false
    apply decide_eq_false
    dsimp [TiltedIsing.InTopSlab] at hc
    unfold polymerReferenceLevel
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith

/-- The xor of a contour filling with the flat reference is a finite-cylinder Ising
configuration. -/
private theorem contourFilling_xor_reference_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) :
    (fun c => contourFilling n Θ₁ Θ₂ M γ c ^^ polymerReferenceConfig n Θ₁ Θ₂ c) ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  rcases (contourFilling_spec n Θ₁ Θ₂ M γ).1 with
    ⟨hperiod, hbottom, htop, _⟩
  rcases polymerReferenceConfig_mem n Θ₁ Θ₂ M with
    ⟨rperiod, rbottom, rtop⟩
  change (∀ c : Cube,
      (contourFilling n Θ₁ Θ₂ M γ
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) ^^ polymerReferenceConfig n Θ₁ Θ₂
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ))) =
        (contourFilling n Θ₁ Θ₂ M γ c ^^ polymerReferenceConfig n Θ₁ Θ₂ c) ∧
      (contourFilling n Θ₁ Θ₂ M γ
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) ^^ polymerReferenceConfig n Θ₁ Θ₂
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ))) =
        (contourFilling n Θ₁ Θ₂ M γ c ^^ polymerReferenceConfig n Θ₁ Θ₂ c)) ∧
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      (contourFilling n Θ₁ Θ₂ M γ c ^^ polymerReferenceConfig n Θ₁ Θ₂ c) = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      (contourFilling n Θ₁ Θ₂ M γ c ^^ polymerReferenceConfig n Θ₁ Θ₂ c) = false)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · rw [(hperiod c).1, (rperiod c).1]
    · rw [(hperiod c).2, (rperiod c).2]
  · intro c hc
    rw [hbottom c hc, rbottom c hc]
    rfl
  · intro c hc
    rw [htop c hc, rtop c hc]
    rfl

/-- The cell disagreement set of every closed contour filling is finite. -/
theorem polymerCellDisagreements_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) :
    (polymerCellDisagreements n (contourFilling n Θ₁ Θ₂ M γ)).Finite := by
  let τ := contourFilling n Θ₁ Θ₂ M γ
  let ρ := polymerReferenceConfig n Θ₁ Θ₂
  let σ := fun c => τ c ^^ ρ c
  have hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    simpa [σ, τ, ρ] using contourFilling_xor_reference_mem n Θ₁ Θ₂ M γ
  have hσfin : (polymerCellDisagreements n σ).Finite := by
    change {p : (ℤ × ℤ × ℤ) × Fin 3 |
      0 ≤ p.1.1 ∧ p.1.1 < ((n : ℕ) : ℤ) ∧
        0 ≤ p.1.2.1 ∧ p.1.2.1 < ((n : ℕ) : ℤ) ∧
          σ p.1 ≠ σ (p.1 + ![((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1)] p.2)}.Finite
    exact TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ hσ
  have hρfin : (polymerCellDisagreements n ρ).Finite := by
    change {p : (ℤ × ℤ × ℤ) × Fin 3 |
      0 ≤ p.1.1 ∧ p.1.1 < ((n : ℕ) : ℤ) ∧
        0 ≤ p.1.2.1 ∧ p.1.2.1 < ((n : ℕ) : ℤ) ∧
          ρ p.1 ≠ ρ (p.1 + ![((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1)] p.2)}.Finite
    exact TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M ρ
      (polymerReferenceConfig_mem n Θ₁ Θ₂ M)
  have hsubset : polymerCellDisagreements n τ ⊆
      polymerCellDisagreements n σ ∪ polymerCellDisagreements n ρ := by
    intro b hb
    rcases hb with ⟨hx0, hxn, hy0, hyn, hdis⟩
    have hτeq : τ = fun c => σ c ^^ ρ c := by
      funext c
      cases hτc : τ c <;> cases hρc : ρ c <;> simp [σ, hτc, hρc]
    have hτdis : b ∈ TiltedIsing.Impl.Tetris.disagreementBonds
        (fun c => σ c ^^ ρ c) := by
      rw [← hτeq]
      exact hdis
    rw [TiltedIsing.Impl.Ising.disagreementBonds_xor σ ρ] at hτdis
    rcases Set.mem_symmDiff.mp hτdis with hσdis | hρdis
    · exact Or.inl ⟨hx0, hxn, hy0, hyn, hσdis.1⟩
    · exact Or.inr ⟨hx0, hxn, hy0, hyn, hρdis.1⟩
  exact (hσfin.union hρfin).subset hsubset

private theorem contourPeriod₁ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (x y z q : ℤ) :
    τ (x + q * ((n : ℕ) : ℤ), y, z - q * ((Θ₁ : ℕ) : ℤ)) = τ (x, y, z) := by
  rcases hτ with ⟨hperiod, _, _, _⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x + (k : ℤ) * ((n : ℕ) : ℤ), y,
        z - (k : ℤ) * ((Θ₁ : ℕ) : ℤ))).1
      have hpoint :
          (x + (k + 1) * ((n : ℕ) : ℤ), y,
              z - (k + 1) * ((Θ₁ : ℕ) : ℤ)) =
            (x + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ), y,
              z - (k : ℤ) * ((Θ₁ : ℕ) : ℤ) - ((Θ₁ : ℕ) : ℤ)) := by
        ext <;> ring_nf
      rw [hpoint, hs, ih]
  | pred k ih =>
      have hs := (hperiod (x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ), y,
        z - (- (k : ℤ) - 1) * ((Θ₁ : ℕ) : ℤ))).1
      have hpoint :
          (x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ), y,
              z - (- (k : ℤ) - 1) * ((Θ₁ : ℕ) : ℤ) - ((Θ₁ : ℕ) : ℤ)) =
            (x + (- (k : ℤ)) * ((n : ℕ) : ℤ), y,
              z - (- (k : ℤ)) * ((Θ₁ : ℕ) : ℤ)) := by
        ext <;> ring_nf
      calc
        τ (x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ), y,
            z - (- (k : ℤ) - 1) * ((Θ₁ : ℕ) : ℤ)) =
            τ (x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ), y,
              z - (- (k : ℤ) - 1) * ((Θ₁ : ℕ) : ℤ) - ((Θ₁ : ℕ) : ℤ)) := hs.symm
        _ = τ (x + (- (k : ℤ)) * ((n : ℕ) : ℤ), y,
              z - (- (k : ℤ)) * ((Θ₁ : ℕ) : ℤ)) := by rw [hpoint]
        _ = τ (x, y, z) := ih

private theorem contourPeriod₂ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (x y z q : ℤ) :
    τ (x, y + q * ((n : ℕ) : ℤ), z - q * ((Θ₂ : ℕ) : ℤ)) = τ (x, y, z) := by
  rcases hτ with ⟨hperiod, _, _, _⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x, y + (k : ℤ) * ((n : ℕ) : ℤ),
        z - (k : ℤ) * ((Θ₂ : ℕ) : ℤ))).2
      have hpoint :
          (x, y + (k + 1) * ((n : ℕ) : ℤ),
              z - (k + 1) * ((Θ₂ : ℕ) : ℤ)) =
            (x, y + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ),
              z - (k : ℤ) * ((Θ₂ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ)) := by
        ext <;> ring_nf
      rw [hpoint, hs, ih]
  | pred k ih =>
      have hs := (hperiod (x, y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ),
        z - (- (k : ℤ) - 1) * ((Θ₂ : ℕ) : ℤ))).2
      have hpoint :
          (x, y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ),
              z - (- (k : ℤ) - 1) * ((Θ₂ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ)) =
            (x, y + (- (k : ℤ)) * ((n : ℕ) : ℤ),
              z - (- (k : ℤ)) * ((Θ₂ : ℕ) : ℤ)) := by
        ext <;> ring_nf
      calc
        τ (x, y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ),
            z - (- (k : ℤ) - 1) * ((Θ₂ : ℕ) : ℤ)) =
            τ (x, y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ),
              z - (- (k : ℤ) - 1) * ((Θ₂ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ)) := hs.symm
        _ = τ (x, y + (- (k : ℤ)) * ((n : ℕ) : ℤ),
              z - (- (k : ℤ)) * ((Θ₂ : ℕ) : ℤ)) := by rw [hpoint]
        _ = τ (x, y, z) := ih

private theorem contourFilling_period (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) (c δ : Cube)
    (hδ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ) :
    contourFilling n Θ₁ Θ₂ M γ (c + δ) = contourFilling n Θ₁ Θ₂ M γ c := by
  have hτ := (contourFilling_spec n Θ₁ Θ₂ M γ).1
  rcases hδ with ⟨a, b, hδ⟩
  have h1 := contourPeriod₁ n Θ₁ Θ₂ M _ hτ c.1
    (c.2.1 + b * ((n : ℕ) : ℤ))
    (c.2.2 - b * ((Θ₂ : ℕ) : ℤ)) a
  have h2 := contourPeriod₂ n Θ₁ Θ₂ M _ hτ c.1 c.2.1 c.2.2 b
  rw [hδ]
  have hcoord : c +
      (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
        -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ)) =
      (c.1 + a * ((n : ℕ) : ℤ), c.2.1 + b * ((n : ℕ) : ℤ),
        c.2.2 - a * ((Θ₁ : ℕ) : ℤ) - b * ((Θ₂ : ℕ) : ℤ)) := by
    ext <;> simp [Prod.add_def] <;> ring
  rw [hcoord]
  calc
    contourFilling n Θ₁ Θ₂ M γ
        (c.1 + a * ((n : ℕ) : ℤ), c.2.1 + b * ((n : ℕ) : ℤ),
          c.2.2 - a * ((Θ₁ : ℕ) : ℤ) - b * ((Θ₂ : ℕ) : ℤ)) =
        contourFilling n Θ₁ Θ₂ M γ
          (c.1, c.2.1 + b * ((n : ℕ) : ℤ),
            c.2.2 - b * ((Θ₂ : ℕ) : ℤ)) := by
              convert h1 using 1 <;> congr 1 <;> ring
    _ = contourFilling n Θ₁ Θ₂ M γ c := h2

/-- The finite set of quotient plaquettes carried by a contour. -/
noncomputable def contourPlaquetteSupport (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂) := by
  classical
  exact (polymerCellDisagreements_finite n Θ₁ Θ₂ M γ).toFinset.image
    (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂))

/-- The quotient support is the image of the contour's fundamental-cell disagreements. -/
theorem mem_contourPlaquetteSupport_iff (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ ↔
      ∃ b ∈ polymerCellDisagreements n (contourFilling n Θ₁ Θ₂ M γ),
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b = q := by
  classical
  rw [contourPlaquetteSupport, Finset.mem_image]
  have hfin := polymerCellDisagreements_finite n Θ₁ Θ₂ M γ
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hfin.mem_toFinset.mp hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hfin.mem_toFinset.mpr hb, rfl⟩

private theorem polymerCellQuotient_injective (n Θ₁ Θ₂ : ℕ+)
    {b b' : Bond}
    (hb : 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ))
    (hb' : 0 ≤ b'.1.1 ∧ b'.1.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ b'.1.2.1 ∧ b'.1.2.1 < ((n : ℕ) : ℤ))
    (hquot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b =
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b') : b = b' := by
  rcases b with ⟨c, i⟩
  rcases b' with ⟨c', i'⟩
  have hcoordsB : 0 ≤ c.1 ∧ c.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ c.2.1 ∧ c.2.1 < ((n : ℕ) : ℤ) := hb
  have hcoordsB' : 0 ≤ c'.1 ∧ c'.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ c'.2.1 ∧ c'.2.1 < ((n : ℕ) : ℤ) := hb'
  rcases Quotient.exact hquot with ⟨δ, hδ, htrans⟩
  rcases hδ with ⟨u, v, hδ⟩
  change (c, i) = (c' + δ, i') at htrans
  have hcx : c.1 = c'.1 + u * ((n : ℕ) : ℤ) := by
    have h := congrArg (fun z : Bond => z.1.1) htrans
    simpa [hδ] using h
  have hcy : c.2.1 = c'.2.1 + v * ((n : ℕ) : ℤ) := by
    have h := congrArg (fun z : Bond => z.1.2.1) htrans
    simpa [hδ] using h
  have hn : 0 < ((n : ℕ) : ℤ) := Int.natCast_pos.mpr n.pos
  have hu : u = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmul : u * ((n : ℕ) : ℤ) ≤ -((n : ℕ) : ℤ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show -u - 1 ≥ 0 by omega)) hn.le]
      rcases hcoordsB with ⟨hx0, hxn, _, _⟩
      rcases hcoordsB' with ⟨hx0', hxn', _, _⟩
      rw [hcx] at hx0
      nlinarith
    · have hmul : ((n : ℕ) : ℤ) ≤ u * ((n : ℕ) : ℤ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show u - 1 ≥ 0 by omega)) hn.le]
      rcases hcoordsB with ⟨hx0, hxn, _, _⟩
      rcases hcoordsB' with ⟨hx0', hxn', _, _⟩
      rw [hcx] at hxn
      nlinarith
  have hv : v = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmul : v * ((n : ℕ) : ℤ) ≤ -((n : ℕ) : ℤ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show -v - 1 ≥ 0 by omega)) hn.le]
      rcases hcoordsB with ⟨_, _, hy0, hyn⟩
      rcases hcoordsB' with ⟨_, _, hy0', hyn'⟩
      rw [hcy] at hy0
      nlinarith
    · have hmul : ((n : ℕ) : ℤ) ≤ v * ((n : ℕ) : ℤ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show v - 1 ≥ 0 by omega)) hn.le]
      rcases hcoordsB with ⟨_, _, hy0, hyn⟩
      rcases hcoordsB' with ⟨_, _, hy0', hyn'⟩
      rw [hcy] at hyn
      nlinarith
  subst u
  subst v
  have hzero : δ = (0, 0, 0) := by
    rw [hδ]
    simp
  rw [hzero] at htrans
  simp [Prod.add_def] at htrans
  exact Prod.ext htrans.1 htrans.2

/-- Quotient support size is the source contour length (§6.6.1 [`sec:ising-bubbles`]). -/
theorem contourPlaquetteSupport_card (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) :
    (contourPlaquetteSupport n Θ₁ Θ₂ M γ).card = contourArea n Θ₁ Θ₂ M γ := by
  classical
  let τ := contourFilling n Θ₁ Θ₂ M γ
  have hfin := polymerCellDisagreements_finite n Θ₁ Θ₂ M γ
  have hinj : Set.InjOn (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂))
      (polymerCellDisagreements n τ) := by
    intro b hb b' hb' hq
    rcases hb with ⟨hb₁, hb₂, hb₃, hb₄, _⟩
    rcases hb' with ⟨hb₁', hb₂', hb₃', hb₄', _⟩
    exact polymerCellQuotient_injective n Θ₁ Θ₂
      ⟨hb₁, hb₂, hb₃, hb₄⟩ ⟨hb₁', hb₂', hb₃', hb₄'⟩ hq
  have hinj' : Set.InjOn (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂))
      (hfin.toFinset : Set Bond) := by
    intro b hb b' hb' hq
    exact hinj (hfin.mem_toFinset.mp hb) (hfin.mem_toFinset.mp hb') hq
  have hcard : (contourPlaquetteSupport n Θ₁ Θ₂ M γ).card =
      (polymerCellDisagreements n τ).ncard := by
    rw [contourPlaquetteSupport, Finset.card_image_iff.mpr hinj']
    exact (Set.ncard_eq_toFinset_card _ hfin).symm
  have henergy : TiltedIsing.isingEnergy n τ =
      (polymerCellDisagreements n τ).ncard := by
    unfold TiltedIsing.isingEnergy polymerCellDisagreements TiltedIsing.unitVec
    rfl
  rw [contourArea]
  simpa [τ] using hcard.trans henergy.symm

private theorem contourFilling_normalize (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) (x y z : ℤ) :
    contourFilling n Θ₁ Θ₂ M γ (x, y, z) =
      contourFilling n Θ₁ Θ₂ M γ
        (x % ((n : ℕ) : ℤ), y % ((n : ℕ) : ℤ),
          z + (x / ((n : ℕ) : ℤ)) * ((Θ₁ : ℕ) : ℤ) +
            (y / ((n : ℕ) : ℤ)) * ((Θ₂ : ℕ) : ℤ)) := by
  let N : ℤ := ((n : ℕ) : ℤ)
  let A : ℤ := ((Θ₁ : ℕ) : ℤ)
  let B : ℤ := ((Θ₂ : ℕ) : ℤ)
  have hτ := (contourFilling_spec n Θ₁ Θ₂ M γ).1
  have hx : x % N + (x / N) * N = x := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv x N
  have hy : y % N + (y / N) * N = y := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv y N
  have hpx := contourPeriod₁ n Θ₁ Θ₂ M _ hτ (x % N) y
    (z + (x / N) * A) (x / N)
  have hpy := contourPeriod₂ n Θ₁ Θ₂ M _ hτ (x % N) (y % N)
    (z + (x / N) * A + (y / N) * B) (y / N)
  have hz₁ : z + (x / N) * A - (x / N) * A = z := by ring
  have hz₂ : z + (x / N) * A + (y / N) * B - (y / N) * B =
      z + (x / N) * A := by ring
  change contourFilling n Θ₁ Θ₂ M γ (x, y, z) = _
  calc
    contourFilling n Θ₁ Θ₂ M γ (x, y, z) =
        contourFilling n Θ₁ Θ₂ M γ
          (x % N + (x / N) * N, y, z + (x / N) * A - (x / N) * A) := by
            rw [hx, hz₁]
    _ = contourFilling n Θ₁ Θ₂ M γ
        (x % N, y, z + (x / N) * A) := hpx
    _ = contourFilling n Θ₁ Θ₂ M γ
        (x % N, y % N + (y / N) * N,
          z + (x / N) * A + (y / N) * B - (y / N) * B) := by
            rw [hy, hz₂]
    _ = contourFilling n Θ₁ Θ₂ M γ
        (x % N, y % N, z + (x / N) * A + (y / N) * B) := hpy

private theorem normalizeContourBond (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) (b : Bond) :
    ∃ b₀ : Bond,
      0 ≤ b₀.1.1 ∧ b₀.1.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ b₀.1.2.1 ∧ b₀.1.2.1 < ((n : ℕ) : ℤ) ∧
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ =
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∧
      ((b ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M γ)) ↔
        b₀ ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M γ)) := by
  rcases b with ⟨c, i⟩
  let N : ℤ := ((n : ℕ) : ℤ)
  let qx := c.1 / N
  let qy := c.2.1 / N
  let x₀ := c.1 % N
  let y₀ := c.2.1 % N
  let z₀ := c.2.2 + qx * ((Θ₁ : ℕ) : ℤ) + qy * ((Θ₂ : ℕ) : ℤ)
  let δ : Cube := (-qx * N, -qy * N,
    qx * ((Θ₁ : ℕ) : ℤ) + qy * ((Θ₂ : ℕ) : ℤ))
  let b₀ : Bond := ((x₀, y₀, z₀), i)
  have hNpos : 0 < N := by dsimp [N]; exact Int.natCast_pos.mpr n.pos
  have hx₀ : 0 ≤ x₀ := Int.emod_nonneg _ hNpos.ne'
  have hx₁ : x₀ < N := Int.emod_lt_of_pos _ hNpos
  have hy₀ : 0 ≤ y₀ := Int.emod_nonneg _ hNpos.ne'
  have hy₁ : y₀ < N := Int.emod_lt_of_pos _ hNpos
  have hδ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ := by
    refine ⟨-qx, -qy, ?_⟩
    change (-qx * N, -qy * N,
        qx * ((Θ₁ : ℕ) : ℤ) + qy * ((Θ₂ : ℕ) : ℤ)) =
      (-qx * ((n : ℕ) : ℤ), -qy * ((n : ℕ) : ℤ),
        -(-qx * ((Θ₁ : ℕ) : ℤ)) - (-qy * ((Θ₂ : ℕ) : ℤ)))
    dsimp [N]
    ext <;> ring_nf
  have hx : x₀ + qx * N = c.1 := by
    dsimp [x₀, qx, N]
    rw [mul_comm]
    exact Int.emod_add_mul_ediv _ _
  have hy : y₀ + qy * N = c.2.1 := by
    dsimp [y₀, qy, N]
    rw [mul_comm]
    exact Int.emod_add_mul_ediv _ _
  have hcoords : c + δ = (x₀, y₀, z₀) := by
    dsimp [δ, Prod.add_def]
    apply Prod.ext
    · change c.1 + -qx * N = x₀
      rw [← hx]
      ring
    · apply Prod.ext
      · change c.2.1 + -qy * N = y₀
        rw [← hy]
        ring
      · dsimp [z₀]
        ring
  have hquot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ =
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (c, i) := by
    apply Quotient.sound
    refine ⟨δ, hδ, ?_⟩
    apply Prod.ext
    · change (x₀, y₀, z₀) = c + δ
      exact hcoords.symm
    · rfl
  have hτ := (contourFilling_spec n Θ₁ Θ₂ M γ).1
  have hbase := contourFilling_period n Θ₁ Θ₂ M γ c δ hδ
  let d := c + TiltedIsing.unitVec i
  have hend := contourFilling_period n Θ₁ Θ₂ M γ d δ hδ
  have hb0 : b₀.1 = c + δ := by
    change (x₀, y₀, z₀) = c + δ
    exact hcoords.symm
  have hd0 : b₀.1 + TiltedIsing.unitVec i = d + δ := by
    rw [hb0]
    dsimp [d]
    ext <;> simp [Prod.add_def] <;> abel
  refine ⟨b₀, hx₀, hx₁, hy₀, hy₁, hquot, ?_⟩
  change (contourFilling n Θ₁ Θ₂ M γ c ≠
      contourFilling n Θ₁ Θ₂ M γ (c + TiltedIsing.unitVec i)) ↔
    (contourFilling n Θ₁ Θ₂ M γ b₀.1 ≠
      contourFilling n Θ₁ Θ₂ M γ (b₀.1 + TiltedIsing.unitVec i))
  rw [← hbase, ← hend, ← hb0, ← hd0]

/-- Equal quotient plaquette supports determine the lifted contour and hence the contour. -/
theorem contourPlaquetteSupport_injective (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Function.Injective (contourPlaquetteSupport n Θ₁ Θ₂ M) := by
  intro γ δ hsupport
  apply Subtype.ext
  have hset : γ.1 = δ.1 := by
    apply Set.ext
    intro b
    have hγ := (contourFilling_spec n Θ₁ Θ₂ M γ).2.1
    have hδ := (contourFilling_spec n Θ₁ Θ₂ M δ).2.1
    constructor
    · intro hb
      have hdisγ : b ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M γ) := by
        simpa [hγ] using hb
      obtain ⟨b₀, hx₀, hx₁, hy₀, hy₁, hquot, hnorm⟩ :=
        normalizeContourBond n Θ₁ Θ₂ M γ b
      have hb₀ : b₀ ∈ polymerCellDisagreements n
          (contourFilling n Θ₁ Θ₂ M γ) := ⟨hx₀, hx₁, hy₀, hy₁, hnorm.mp hdisγ⟩
      have hqmem : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ ∈
          contourPlaquetteSupport n Θ₁ Θ₂ M γ :=
        (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ M γ _).2 ⟨b₀, hb₀, rfl⟩
      have hqmem' : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ ∈
          contourPlaquetteSupport n Θ₁ Θ₂ M δ := by rw [← hsupport]; exact hqmem
      rcases (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ M δ _).mp hqmem' with
        ⟨b₁, hb₁, hq₁⟩
      have hb₁' : b₁ ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M δ) := by
        rcases hb₁ with ⟨_, _, _, _, h⟩
        simpa [polymerCellDisagreements, disagreementBonds] using h
      have hq01 : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ =
          Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₁ := hq₁.symm
      have hb₀eq : b₀ = b₁ := by
        rcases hb₀ with ⟨hx₀', hx₁', hy₀', hy₁', _⟩
        rcases hb₁ with ⟨hx₀'', hx₁'', hy₀'', hy₁'', _⟩
        exact polymerCellQuotient_injective n Θ₁ Θ₂
          ⟨hx₀', hx₁', hy₀', hy₁'⟩ ⟨hx₀'', hx₁'', hy₀'', hy₁''⟩ hq01
      obtain ⟨bδ₀, hδx₀, hδx₁, hδy₀, hδy₁, hδquot, hnormδ⟩ :=
        normalizeContourBond n Θ₁ Θ₂ M δ b
      have hbδ₀eq : bδ₀ = b₀ := by
        exact polymerCellQuotient_injective n Θ₁ Θ₂
          ⟨hδx₀, hδx₁, hδy₀, hδy₁⟩
          (by rcases hb₀ with ⟨a, a', d, e, _⟩; exact ⟨a, a', d, e⟩)
          (hδquot.trans hquot.symm)
      have hdisδ : b ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M δ) := by
        apply hnormδ.mpr
        rw [hbδ₀eq, hb₀eq]
        exact hb₁'
      simpa [hδ] using hdisδ
    · intro hb
      have hdisδ : b ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M δ) := by
        simpa [hδ] using hb
      obtain ⟨b₀, hx₀, hx₁, hy₀, hy₁, hquot, hnorm⟩ :=
        normalizeContourBond n Θ₁ Θ₂ M δ b
      have hb₀ : b₀ ∈ polymerCellDisagreements n
          (contourFilling n Θ₁ Θ₂ M δ) := ⟨hx₀, hx₁, hy₀, hy₁, hnorm.mp hdisδ⟩
      have hqmem : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ ∈
          contourPlaquetteSupport n Θ₁ Θ₂ M δ :=
        (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ M δ _).2 ⟨b₀, hb₀, rfl⟩
      have hqmem' : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ ∈
          contourPlaquetteSupport n Θ₁ Θ₂ M γ := by rw [hsupport]; exact hqmem
      rcases (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ M γ _).mp hqmem' with
        ⟨b₁, hb₁, hq₁⟩
      have hb₁' : b₁ ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M γ) := by
        rcases hb₁ with ⟨_, _, _, _, h⟩
        simpa [polymerCellDisagreements, disagreementBonds] using h
      have hq01 : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ =
          Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₁ := hq₁.symm
      have hb₀eq : b₀ = b₁ := by
        rcases hb₀ with ⟨hx₀', hx₁', hy₀', hy₁', _⟩
        rcases hb₁ with ⟨hx₀'', hx₁'', hy₀'', hy₁'', _⟩
        exact polymerCellQuotient_injective n Θ₁ Θ₂
          ⟨hx₀', hx₁', hy₀', hy₁'⟩ ⟨hx₀'', hx₁'', hy₀'', hy₁''⟩ hq01
      obtain ⟨bγ₀, hγx₀, hγx₁, hγy₀, hγy₁, hγquot, hnormγ⟩ :=
        normalizeContourBond n Θ₁ Θ₂ M γ b
      have hbγ₀eq : bγ₀ = b₀ := by
        exact polymerCellQuotient_injective n Θ₁ Θ₂
          ⟨hγx₀, hγx₁, hγy₀, hγy₁⟩
          (by rcases hb₀ with ⟨a, a', d, e, _⟩; exact ⟨a, a', d, e⟩)
          (hγquot.trans hquot.symm)
      have hdisγ : b ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M γ) := by
        apply hnormγ.mpr
        rw [hbγ₀eq, hb₀eq]
        exact hb₁'
      simpa [hγ] using hdisγ
  exact hset

private theorem contourSupport_mem_of_bond (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) (b : Bond) (hb : b ∈ γ.1) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈
      contourPlaquetteSupport n Θ₁ Θ₂ M γ := by
  have hdis : b ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M γ) := by
    simpa [(contourFilling_spec n Θ₁ Θ₂ M γ).2.1] using hb
  obtain ⟨b₀, hx₀, hx₁, hy₀, hy₁, hquot, hnorm⟩ :=
    normalizeContourBond n Θ₁ Θ₂ M γ b
  have hb₀ : b₀ ∈ polymerCellDisagreements n
      (contourFilling n Θ₁ Θ₂ M γ) :=
    ⟨hx₀, hx₁, hy₀, hy₁, hnorm.mp hdis⟩
  have hmem : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀ ∈
      contourPlaquetteSupport n Θ₁ Θ₂ M γ :=
    (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ M γ _).2 ⟨b₀, hb₀, rfl⟩
  rw [← hquot]
  exact hmem

private theorem contourPlaquetteStep_adj_or_eq (n Θ₁ Θ₂ : ℕ+)
    (τ : Cube → Bool) (b b' : Bond)
    (hstep : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) ∧
      τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ∧
        (TiltedIsing.PlaquetteAdj b b' ∨
          (b'.2 = b.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (b'.1 - b.1)))) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b =
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' ∨
      (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj
        (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b)
        (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b') := by
  rcases hstep with ⟨_, _, hadj | ⟨hdir, hperiod⟩⟩
  · let q := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b
    let q' := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b'
    have hrel : CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q' := ⟨b, b', rfl, rfl, hadj⟩
    by_cases hqq : q = q'
    · exact Or.inl hqq
    · apply Or.inr
      change q ≠ q' ∧
        (CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q' ∨
          CylinderPlaquetteAdjacent n Θ₁ Θ₂ q' q)
      exact ⟨hqq, Or.inl hrel⟩
  · apply Or.inl
    apply Quotient.sound
    rcases b with ⟨c, i⟩
    rcases b' with ⟨c', i'⟩
    change i' = i at hdir
    have hδ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (c - c') := by
      have hneg := TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hperiod
      simpa using hneg
    refine ⟨c - c', hδ, ?_⟩
    change (c, i) = translateBond (c - c') (c', i')
    subst i'
    apply Prod.ext
    · simp [translateBond]
    · rfl

private theorem contourSameComponent_reflTransGen (n Θ₁ Θ₂ : ℕ+)
    (τ : Cube → Bool) (b b' : Bond)
    (hcomp : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ τ b b') :
    Relation.ReflTransGen
      (fun q q' : CylinderPlaquetteQuotient n Θ₁ Θ₂ =>
        q = q' ∨ (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj q q')
      (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b)
      (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b') := by
  induction hcomp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a a' hprev hstep ih =>
      have hstep' := contourPlaquetteStep_adj_or_eq n Θ₁ Θ₂ τ a a' hstep
      exact Relation.ReflTransGen.tail ih hstep'

/-- Every contour's quotient plaquettes form a connected set in the cylinder graph. -/
theorem contourPlaquetteSupport_connected (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) :
    (contourPlaquetteSupport n Θ₁ Θ₂ M γ).Nonempty ∧
      ((cylinderPlaquetteGraph n Θ₁ Θ₂).induce
        (contourPlaquetteSupport n Θ₁ Θ₂ M γ : Set
          (CylinderPlaquetteQuotient n Θ₁ Θ₂))).Connected := by
  classical
  let S := contourPlaquetteSupport n Θ₁ Θ₂ M γ
  let G := cylinderPlaquetteGraph n Θ₁ Θ₂
  have hnonempty : S.Nonempty := by
    rcases γ.2 with ⟨τ, hτ, hdis, hne, _⟩
    rcases hne with ⟨b, hb⟩
    refine ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b, ?_⟩
    simpa [S, hdis] using contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b hb
  have hpre : (G.induce (S : Set (CylinderPlaquetteQuotient n Θ₁ Θ₂))).Preconnected := by
    intro q q'
    obtain ⟨b, hb, hq⟩ :=
      (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ M γ q.1).mp q.2
    obtain ⟨b', hb', hq'⟩ :=
      (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ M γ q'.1).mp q'.2
    have hdisb : b ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M γ) := by
      rcases hb with ⟨_, _, _, _, h⟩
      simpa [polymerCellDisagreements, disagreementBonds] using h
    have hdisb' : b' ∈ disagreementBonds (contourFilling n Θ₁ Θ₂ M γ) := by
      rcases hb' with ⟨_, _, _, _, h⟩
      simpa [polymerCellDisagreements, disagreementBonds] using h
    have hγb : b ∈ γ.1 := by
      simpa [(contourFilling_spec n Θ₁ Θ₂ M γ).2.1] using hdisb
    have hγb' : b' ∈ γ.1 := by
      simpa [(contourFilling_spec n Θ₁ Θ₂ M γ).2.1] using hdisb'
    have hcomp := (contourFilling_spec n Θ₁ Θ₂ M γ).2.2.2 b hγb b' hγb'
    let R : {x : CylinderPlaquetteQuotient n Θ₁ Θ₂ // x ∈ S} →
        {x : CylinderPlaquetteQuotient n Θ₁ Θ₂ // x ∈ S} → Prop := fun x y =>
      x = y ∨ (G.induce (S : Set (CylinderPlaquetteQuotient n Θ₁ Θ₂))).Adj x y
    have hqmem : q = ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b,
        contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b hγb⟩ := by
      apply Subtype.ext
      exact hq.symm
    have hq'mem : q' = ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b',
        contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b' hγb'⟩ := by
      apply Subtype.ext
      exact hq'.symm
    have hpath : Relation.ReflTransGen R
        ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b,
          contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b hγb⟩
        ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b',
          contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b' hγb'⟩ := by
      have hmap : ∀ {a : Bond},
          Relation.ReflTransGen
            (fun x y : Bond =>
              (contourFilling n Θ₁ Θ₂ M γ) x.1 ≠
                  (contourFilling n Θ₁ Θ₂ M γ) (x.1 + TiltedIsing.unitVec x.2) ∧
                (contourFilling n Θ₁ Θ₂ M γ) y.1 ≠
                  (contourFilling n Θ₁ Θ₂ M γ) (y.1 + TiltedIsing.unitVec y.2) ∧
                (TiltedIsing.PlaquetteAdj x y ∨
                  (y.2 = x.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (y.1 - x.1))))
            a b' →
          ∀ ha : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a ∈ S,
            Relation.ReflTransGen R
              ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a, ha⟩
              ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b',
                contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b' hγb'⟩ := by
        intro a h
        induction h using Relation.ReflTransGen.head_induction_on with
        | refl =>
            intro ha
            exact Relation.ReflTransGen.refl
        | @head a c hstep htail ih =>
            intro ha
            have haBond : a ∈ γ.1 := by
              rw [← (contourFilling_spec n Θ₁ Θ₂ M γ).2.1]
              simpa [disagreementBonds] using hstep.1
            have hcBond : c ∈ γ.1 := by
              rw [← (contourFilling_spec n Θ₁ Θ₂ M γ).2.1]
              simpa [disagreementBonds] using hstep.2.1
            have hcS : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) c ∈ S :=
              contourSupport_mem_of_bond n Θ₁ Θ₂ M γ c hcBond
            have hquotStep := contourPlaquetteStep_adj_or_eq n Θ₁ Θ₂
              (contourFilling n Θ₁ Θ₂ M γ) a c hstep
            have hstepR : R
                ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) a, ha⟩
                ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) c, hcS⟩ := by
              rcases hquotStep with heq | hadj
              · exact Or.inl (Subtype.ext heq)
              · exact Or.inr hadj
            exact Relation.ReflTransGen.head hstepR (ih hcS)
      exact hmap hcomp (contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b hγb)
    have hpathAdj : Relation.ReflTransGen
        (G.induce (S : Set (CylinderPlaquetteQuotient n Θ₁ Θ₂))).Adj
        ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b,
          contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b hγb⟩
        ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b',
          contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b' hγb'⟩ := by
      have hconvert : ∀ {x y : {q : CylinderPlaquetteQuotient n Θ₁ Θ₂ // q ∈ S}},
          Relation.ReflTransGen R x y →
            Relation.ReflTransGen
              (G.induce (S : Set (CylinderPlaquetteQuotient n Θ₁ Θ₂))).Adj x y := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y hprev hxy ih =>
            rcases hxy with heq | hadj
            · subst y
              exact ih
            · exact Relation.ReflTransGen.tail ih hadj
      exact hconvert hpath
    apply (SimpleGraph.reachable_iff_reflTransGen (G := G.induce S) q q').2
    simpa [hqmem, hq'mem] using hpathAdj
  letI : Nonempty {q : CylinderPlaquetteQuotient n Θ₁ Θ₂ // q ∈ S} :=
    Set.nonempty_coe_sort.mpr hnonempty
  exact ⟨hnonempty, ⟨hpre⟩⟩

private theorem contourArea_pos (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : 0 < contourArea n Θ₁ Θ₂ M γ := by
  rw [← contourPlaquetteSupport_card]
  exact Finset.card_pos.mpr (contourPlaquetteSupport_connected n Θ₁ Θ₂ M γ).1

private noncomputable def contourRootedAt (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) (m : ℕ) :
    Finset (IsingContour n Θ₁ Θ₂ M) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact Finset.univ.filter (fun δ =>
    q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M δ ∧
      contourArea n Θ₁ Θ₂ M δ = m)

private theorem contourRootedCount (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) (m : ℕ) :
    (contourRootedAt n Θ₁ Θ₂ M q m).card ≤ 18 ^ (2 * (m - 1)) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  let G := cylinderPlaquetteGraph n Θ₁ Θ₂
  let target := TiltedIsing.Impl.Combinatorics.rootedConnectedVertexSets G q m
  let s := contourRootedAt n Θ₁ Θ₂ M q m
  let f : IsingContour n Θ₁ Θ₂ M → Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂) :=
    contourPlaquetteSupport n Θ₁ Θ₂ M
  have hmaps : ∀ δ ∈ s, f δ ∈ target := by
    intro δ hδ
    have hδ' : q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M δ ∧
        contourArea n Θ₁ Θ₂ M δ = m := by simpa [s, contourRootedAt] using hδ
    rcases hδ' with ⟨hq, hm⟩
    change (f δ).card = m ∧ q ∈ f δ ∧
      (G.induce ((f δ : Finset _) : Set _)).Connected
    refine ⟨?_, hq, ?_⟩
    · rw [contourPlaquetteSupport_card]
      exact hm
    · exact (contourPlaquetteSupport_connected n Θ₁ Θ₂ M δ).2
  have hinj : Set.InjOn f (s : Set (IsingContour n Θ₁ Θ₂ M)) := by
    intro δ hδ δ' hδ' heq
    exact contourPlaquetteSupport_injective n Θ₁ Θ₂ M heq
  haveI : SimpleGraph.LocallyFinite G := fun q =>
    (cylinderPlaquetteNeighborSet_finite_card_le q).1.fintype
  haveI : DecidableRel G.Adj := Classical.decRel _
  have htargetFinite : target.Finite :=
    TiltedIsing.Impl.Combinatorics.rootedConnectedVertexSets_finite G q m
  have hcount : (s : Set (IsingContour n Θ₁ Θ₂ M)).ncard ≤ target.ncard :=
    Set.ncard_le_ncard_of_injOn f (by intro δ hδ; exact hmaps δ hδ) hinj htargetFinite
  have htargetCount : target.ncard ≤ 18 ^ (2 * (m - 1)) := by
    exact cylinderPlaquetteRootedConnectedSetCount n Θ₁ Θ₂ q m
  simpa [s, target] using hcount.trans htargetCount

private noncomputable def contoursContainingPlaquette (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) : Finset (IsingContour n Θ₁ Θ₂ M) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact Finset.univ.filter fun γ =>
    q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ

/-- The finite set of contours incompatible with a fixed contour, including equality
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def incompatibleContours (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : Finset (IsingContour n Θ₁ Θ₂ M) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact Finset.univ.filter fun δ => contoursIncompatible γ δ

private noncomputable def plaquetteClosedNeighbors {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂) := by
  classical
  exact ((cylinderPlaquetteNeighborSet_finite_card_le q).1.toFinset) ∪ {q}

private theorem mem_plaquetteClosedNeighbors {n Θ₁ Θ₂ : ℕ+}
    (q q' : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    q' ∈ plaquetteClosedNeighbors q ↔
      q' = q ∨ (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj q q' := by
  classical
  simp [plaquetteClosedNeighbors, SimpleGraph.mem_neighborSet]

private theorem plaquetteClosedNeighbors_card_le {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (plaquetteClosedNeighbors q).card ≤ 19 := by
  classical
  have hneighbor := cylinderPlaquetteNeighborSet_finite_card_le q
  have hcard : (hneighbor.1.toFinset).card ≤ 18 := by
    rw [← Set.ncard_eq_toFinset_card _ hneighbor.1]
    exact hneighbor.2
  calc
    (plaquetteClosedNeighbors q).card ≤
        hneighbor.1.toFinset.card + ({q} : Finset _).card :=
      Finset.card_union_le _ _
    _ ≤ 18 + 1 := Nat.add_le_add hcard (by simp)
    _ = 19 := by norm_num

private theorem incompatible_contour_has_nearby_root (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ δ : IsingContour n Θ₁ Θ₂ M) (hinc : contoursIncompatible γ δ) :
    ∃ p ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ,
      ∃ q ∈ plaquetteClosedNeighbors p,
        δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q := by
  rcases hinc with ⟨b, hb, b', hb', heq | hadj⟩
  · let p := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b
    let q := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b'
    have hp : p ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ :=
      contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b hb
    have hq : q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M δ :=
      contourSupport_mem_of_bond n Θ₁ Θ₂ M δ b' hb'
    have hpq : p = q := by
      rcases heq with ⟨ε, hε, hbond⟩
      exact Quotient.sound ⟨ε, hε, hbond⟩
    refine ⟨p, hp, q, ?_, ?_⟩
    · exact (mem_plaquetteClosedNeighbors p q).2 (Or.inl hpq.symm)
    · simp [contoursContainingPlaquette, hq]
  · let p := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b
    let q := Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b'
    have hp : p ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ :=
      contourSupport_mem_of_bond n Θ₁ Θ₂ M γ b hb
    have hq : q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M δ :=
      contourSupport_mem_of_bond n Θ₁ Θ₂ M δ b' hb'
    rcases hadj with ⟨ε, hε, hadj'⟩
    have hquot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂)
        (translateBond ε b') = q := by
      apply Quotient.sound
      exact ⟨ε, hε, rfl⟩
    have hgraphRel : CylinderPlaquetteAdjacent n Θ₁ Θ₂ p q :=
      ⟨b, translateBond ε b', rfl, hquot, hadj'⟩
    have hnear : q ∈ plaquetteClosedNeighbors p := by
      by_cases hpq : p = q
      · exact (mem_plaquetteClosedNeighbors p q).2 (Or.inl hpq.symm)
      · have hgraph : (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj p q := by
          change p ≠ q ∧
            (CylinderPlaquetteAdjacent n Θ₁ Θ₂ p q ∨
              CylinderPlaquetteAdjacent n Θ₁ Θ₂ q p)
          exact ⟨hpq, Or.inl hgraphRel⟩
        exact (mem_plaquetteClosedNeighbors p q).2 (Or.inr hgraph)
    refine ⟨p, hp, q, ?_, ?_⟩
    · exact hnear
    · simp [contoursContainingPlaquette, hq]

private theorem contourRootWeight_sum_le (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) (α : ℝ)
    (hα : 0 ≤ α) (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q,
      Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ))) ≤
      2 * Real.exp (-α) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  let s := contoursContainingPlaquette n Θ₁ Θ₂ M q
  let t := s.image (contourArea n Θ₁ Θ₂ M)
  let B := t.sup id
  have hmaps : ∀ γ ∈ s, contourArea n Θ₁ Θ₂ M γ ∈ t := by
    intro γ hγ
    exact Finset.mem_image.mpr ⟨γ, hγ, rfl⟩
  have hsplit :
      (∑ γ ∈ s, Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ))) =
        ∑ m ∈ t, ∑ γ ∈ s with contourArea n Θ₁ Θ₂ M γ = m,
          Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps
      (fun γ => Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)))).symm
  have htSub : t ⊆ Finset.Icc 1 B := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨γ, hγ, rfl⟩
    simp only [Finset.mem_Icc]
    constructor
    · exact contourArea_pos n Θ₁ Θ₂ M γ
    · exact Finset.le_sup (f := id) (hmaps γ hγ)
  have hfiber_bound (m : ℕ) :
      (s.filter fun γ => contourArea n Θ₁ Θ₂ M γ = m).card ≤ 18 ^ (2 * (m - 1)) := by
    apply le_trans (Finset.card_le_card ?_)
    · exact contourRootedCount n Θ₁ Θ₂ M q m
    · intro γ hγ
      have hq : γ ∈ s := (Finset.mem_filter.mp hγ).1
      have hm : contourArea n Θ₁ Θ₂ M γ = m := (Finset.mem_filter.mp hγ).2
      have hq' : q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ := by
        simpa [s, contoursContainingPlaquette] using hq
      simpa [contourRootedAt, hq', hm]
  have hfiber (m : ℕ) :
      (∑ γ ∈ s with contourArea n Θ₁ Θ₂ M γ = m,
        Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ))) =
      ((s.filter fun γ => contourArea n Θ₁ Θ₂ M γ = m).card : ℝ) *
        Real.exp (-α * (m : ℝ)) := by
    calc
      _ = ∑ γ ∈ s.filter (fun γ => contourArea n Θ₁ Θ₂ M γ = m),
          Real.exp (-α * (m : ℝ)) := by
            apply Finset.sum_congr rfl
            intro γ hγ
            rw [Finset.mem_filter] at hγ
            rw [hγ.2]
      _ = _ := by simp
  have hweighted :
      (∑ γ ∈ s, Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ))) ≤
        ∑ m ∈ t, (324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ)) := by
    rw [hsplit]
    apply Finset.sum_le_sum
    intro m hm
    rw [hfiber m]
    have hcard : ((s.filter fun γ => contourArea n Θ₁ Θ₂ M γ = m).card : ℝ) ≤
        (18 : ℝ) ^ (2 * (m - 1)) := by
      exact_mod_cast hfiber_bound m
    have hpow : (18 : ℝ) ^ (2 * (m - 1)) = (324 : ℝ) ^ (m - 1) := by
      rw [show 324 = (18 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [hpow] at hcard
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
  have hfactor (m : ℕ) (hm : 1 ≤ m) :
      (324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ)) =
        Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
    have hexp : Real.exp (-α * (m : ℝ)) = Real.exp (-α) ^ m := by
      rw [show -α * (m : ℝ) = (m : ℝ) * -α by ring]
      exact Real.exp_nat_mul (-α) m
    let k := m - 1
    have hmk : k + 1 = m := Nat.sub_add_cancel hm
    have hpow : Real.exp (-α) ^ m = Real.exp (-α) ^ k * Real.exp (-α) := by
      rw [← hmk, pow_succ]
    calc
      _ = (324 : ℝ) ^ k * Real.exp (-α) ^ m := by rw [hexp]
      _ = (324 : ℝ) ^ k * (Real.exp (-α) ^ k * Real.exp (-α)) := by rw [hpow]
      _ = Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ k := by
        rw [mul_pow]
        ring
  have hgeom :
      (∑ m ∈ Finset.Icc 1 B,
        ((324 : ℝ) * Real.exp (-α)) ^ (m - 1)) ≤ 2 := by
    let r : ℝ := 324 * Real.exp (-α)
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := lt_of_le_of_lt hr (by norm_num)
    have hshift :
        (∑ m ∈ Finset.Icc 1 B, r ^ (m - 1)) = ∑ k ∈ Finset.range B, r ^ k := by
      have himage : (Finset.Icc 1 B).image (fun m => m - 1) = Finset.range B := by
        ext k
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨m, ⟨hm₁, hmB⟩, rfl⟩
          omega
        · intro hk
          refine ⟨k + 1, ⟨by omega, by omega⟩, by omega⟩
      rw [← himage, Finset.sum_image (by
        intro m hm m' hm' heq
        change m - 1 = m' - 1 at heq
        have hm₁ := (Finset.mem_Icc.mp hm).1
        have hm'₁ := (Finset.mem_Icc.mp hm').1
        have h₁ : m - 1 + 1 = m := Nat.sub_add_cancel hm₁
        have h₂ : m' - 1 + 1 = m' := Nat.sub_add_cancel hm'₁
        calc
          m = m - 1 + 1 := h₁.symm
          _ = m' - 1 + 1 := congrArg (fun k => k + 1) heq
          _ = m' := h₂)]
    calc
      _ = ∑ k ∈ Finset.range B, r ^ k := hshift
      _ ≤ (1 : ℝ) / (1 - r) := by
        rw [Finset.range_eq_Ico]
        simpa using (geom_sum_Ico_le_of_lt_one hr0 hr1 (m := 0) (n := B))
      _ ≤ 2 := by
        apply (div_le_iff₀ (by linarith)).2
        dsimp [r]
        nlinarith [hr]
  calc
    _ ≤ ∑ m ∈ t, (324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ)) := hweighted
    _ = ∑ m ∈ t, Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hfactor m (Finset.mem_Icc.mp (htSub hm)).1]
    _ ≤ ∑ m ∈ Finset.Icc 1 B,
        Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg htSub
      intro m hm hnot
      positivity
    _ = Real.exp (-α) *
        ∑ m ∈ Finset.Icc 1 B,
          ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.exp (-α) := by
      calc
        _ = Real.exp (-α) *
            ∑ m ∈ Finset.Icc 1 B,
              ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by rw [mul_comm]
        _ ≤ Real.exp (-α) * 2 := mul_le_mul_of_nonneg_left hgeom (Real.exp_nonneg _)
        _ = 2 * Real.exp (-α) := by ring

/-- The source polymer tree budget: for sufficiently large inverse temperature, the weighted
sum of contours incompatible with any fixed contour is bounded by its area
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem ising_polymer_tree_budget :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : IsingContour n Θ₁ Θ₂ M),
        (∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
          Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ M δ : ℝ)) *
            Real.exp (contourArea n Θ₁ Θ₂ M δ : ℝ)) ≤
          contourArea n Θ₁ Θ₂ M γ := by
  refine ⟨1000, by norm_num, ?_⟩
  intro β hβ n Θ₁ Θ₂ M γ
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  let α : ℝ := 3 * β / 4 - 1
  let S := contourPlaquetteSupport n Θ₁ Θ₂ M γ
  let U := incompatibleContours n Θ₁ Θ₂ M γ
  let w : IsingContour n Θ₁ Θ₂ M → ℝ := fun δ =>
    Real.exp (-α * (contourArea n Θ₁ Θ₂ M δ : ℝ))
  have hαlarge : 749 ≤ α := by
    dsimp [α]
    nlinarith
  have hα : 0 ≤ α := le_trans (by norm_num) hαlarge
  have hexp : 750 ≤ Real.exp α := by
    calc
      750 ≤ α + 1 := by linarith
      _ ≤ Real.exp α := Real.add_one_le_exp α
  have hexpNeg : Real.exp (-α) ≤ 1 / 750 := by
    rw [Real.exp_neg]
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hexp
  have hr : 324 * Real.exp (-α) ≤ 1 / 2 := by nlinarith
  have hsmall : 38 * Real.exp (-α) ≤ 1 := by nlinarith
  have hweight (δ : IsingContour n Θ₁ Θ₂ M) :
      Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ M δ : ℝ)) *
          Real.exp (contourArea n Θ₁ Θ₂ M δ : ℝ) = w δ := by
    rw [← Real.exp_add]
    congr 1
    dsimp [w, α]
    ring
  have hpoint (δ : IsingContour n Θ₁ Θ₂ M)
      (hδ : δ ∈ U) :
      w δ ≤ ∑ p ∈ S, ∑ q ∈ plaquetteClosedNeighbors p,
        if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0 := by
    have hinc : contoursIncompatible γ δ := by
      simpa [U, incompatibleContours] using hδ
    obtain ⟨p, hp, q, hq, hroot⟩ :=
      incompatible_contour_has_nearby_root n Θ₁ Θ₂ M γ δ hinc
    have hqsum : w δ ≤ ∑ q' ∈ plaquetteClosedNeighbors p,
        if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then w δ else 0 := by
      have hnonneg : ∀ q' ∈ plaquetteClosedNeighbors p,
          0 ≤ if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then w δ else 0 := by
        intro q' hq'
        by_cases h : δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q'
        · simp [h, w, Real.exp_nonneg]
        · simp [h]
      simpa [hroot] using
        (Finset.single_le_sum hnonneg hq :
          (if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0) ≤ _)
    have hpSum :
        (∑ q' ∈ plaquetteClosedNeighbors p,
          if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then w δ else 0) ≤
        ∑ p' ∈ S, ∑ q' ∈ plaquetteClosedNeighbors p',
          if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then w δ else 0 :=
      Finset.single_le_sum (f := fun p' =>
        ∑ q' ∈ plaquetteClosedNeighbors p',
          if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then w δ else 0)
        (fun p' hp' => Finset.sum_nonneg fun q' hq' => by
          by_cases h : δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q'
          · simp [h, w, Real.exp_nonneg]
          · simp [h]) hp
    exact hqsum.trans hpSum
  have hdouble :
      (∑ δ ∈ U, w δ) ≤
        ∑ δ ∈ U, ∑ p ∈ S, ∑ q ∈ plaquetteClosedNeighbors p,
          if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0 :=
    Finset.sum_le_sum fun δ hδ => hpoint δ hδ
  have hswap :
      (∑ δ ∈ U, ∑ p ∈ S, ∑ q ∈ plaquetteClosedNeighbors p,
        if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0) =
      ∑ p ∈ S, ∑ q ∈ plaquetteClosedNeighbors p, ∑ δ ∈ U,
        if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
  have hfilterBound (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
      (∑ δ ∈ U,
        if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0) ≤
      ∑ δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q, w δ := by
    calc
      _ = ∑ δ ∈ U.filter
          (fun δ => δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q), w δ := by
        rw [← Finset.sum_filter]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun δ hδ => (Finset.mem_filter.mp hδ).2)
        (fun δ hδ hnot => Real.exp_nonneg _)
  have hlocal (p : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
      (∑ q ∈ plaquetteClosedNeighbors p,
        ∑ δ ∈ U,
          if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0) ≤
        19 * (2 * Real.exp (-α)) := by
    calc
      _ ≤ ∑ q ∈ plaquetteClosedNeighbors p, 2 * Real.exp (-α) := by
        apply Finset.sum_le_sum
        intro q hq
        exact (hfilterBound q).trans
          (contourRootWeight_sum_le n Θ₁ Θ₂ M q α hα hr)
      _ = ((plaquetteClosedNeighbors p).card : ℝ) * (2 * Real.exp (-α)) := by simp
      _ ≤ 19 * (2 * Real.exp (-α)) := by
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast plaquetteClosedNeighbors_card_le p)
          (by positivity)
  have houter :
      (∑ p ∈ S, ∑ q ∈ plaquetteClosedNeighbors p, ∑ δ ∈ U,
        if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0) ≤
      ∑ p ∈ S, 19 * (2 * Real.exp (-α)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact hlocal p
  have harea : (S.card : ℝ) = contourArea n Θ₁ Θ₂ M γ := by
    exact_mod_cast contourPlaquetteSupport_card n Θ₁ Θ₂ M γ
  calc
    (∑ δ ∈ U,
        Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ M δ : ℝ)) *
          Real.exp (contourArea n Θ₁ Θ₂ M δ : ℝ))
      = ∑ δ ∈ U, w δ := by
          apply Finset.sum_congr rfl
          intro δ hδ
          exact hweight δ
    _ ≤ ∑ δ ∈ U, ∑ p ∈ S, ∑ q ∈ plaquetteClosedNeighbors p,
        if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0 := hdouble
    _ = ∑ p ∈ S, ∑ q ∈ plaquetteClosedNeighbors p, ∑ δ ∈ U,
        if δ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q then w δ else 0 := hswap
    _ ≤ ∑ p ∈ S, 19 * (2 * Real.exp (-α)) := houter
    _ = (S.card : ℝ) * (19 * (2 * Real.exp (-α))) := by simp
    _ = contourArea n Θ₁ Θ₂ M γ * (38 * Real.exp (-α)) := by
      rw [harea]
      ring
    _ ≤ contourArea n Θ₁ Θ₂ M γ := by
      exact mul_le_of_le_one_right (by positivity) hsmall

end TiltedIsing.Impl.Ising

end
