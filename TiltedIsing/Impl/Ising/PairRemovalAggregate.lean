-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PairRemovalBase
public import TiltedIsing.Impl.Combinatorics.ConnectedSets

import Mathlib.Tactic

/-!
# Aggregate pair-removal estimate

The source sums the specified-pair Peierls bound over connected quotient-plaquette
supports (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

/-- Membership in the quotient support is equivalent to disagreement on any lifted bond.
The support is defined by its fundamental-cell representatives, while the cochain is periodic
on the whole lattice (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemovalSupport_disagreement_iff
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (τ : Cube → Bool)
    (hτ : IsNormalizedEndCochain n Θ₁ Θ₂ M τ)
    (b : TiltedIsing.Impl.Tetris.Bond) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈
        pairRemovalPlaquetteSupport n Θ₁ Θ₂ M ⟨τ, hτ⟩ ↔
      τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) := by
  constructor
  · intro hmem
    rcases (mem_pairRemovalPlaquetteSupport_iff n Θ₁ Θ₂ M ⟨τ, hτ⟩ _).mp hmem with
      ⟨b', hb', hquot⟩
    rcases b' with ⟨d, i⟩
    rcases b with ⟨c, j⟩
    rcases Quotient.exact hquot with ⟨δ, hδ, hbond⟩
    change (d, i) = (c + δ, j) at hbond
    have hcoord : d = c + δ := congrArg Prod.fst hbond
    have hdir : i = j := congrArg Prod.snd hbond
    subst j
    have hperiod₁ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (d - c) := by
      rw [show d - c = δ by rw [hcoord]; abel]
      exact hδ
    have hperiod₂ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
        (d + TiltedIsing.unitVec i - (c + TiltedIsing.unitVec i)) := by
      rw [show d + TiltedIsing.unitVec i - (c + TiltedIsing.unitVec i) = δ by
        rw [hcoord]; abel]
      exact hδ
    have hstart := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M τ hτ hperiod₁
    have hend := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M τ hτ hperiod₂
    have hdis' : τ d ≠ τ (d + TiltedIsing.unitVec i) := by
      simpa [isingCellDisagreements, TiltedIsing.Impl.Tetris.disagreementBonds,
        TiltedIsing.unitVec] using hb'.2.2.2.2
    rw [hstart, hend]
    exact hdis'
  · intro hdis
    exact pairRemovalPlaquetteSupport_complete n Θ₁ Θ₂ M τ hτ b hdis

/-- A normalized cochain is uniquely determined by its quotient disagreement support
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemovalConfig_eq_of_support_eq
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ ρ : PairRemovalConfig n Θ₁ Θ₂ M)
    (hsupport : pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ =
      pairRemovalPlaquetteSupport n Θ₁ Θ₂ M ρ) : σ = ρ := by
  apply Subtype.ext
  have hsame : ∀ c i,
      σ.1 c ≠ σ.1 (c + TiltedIsing.unitVec i) ↔
        ρ.1 c ≠ ρ.1 (c + TiltedIsing.unitVec i) := by
    intro c i
    let b : TiltedIsing.Impl.Tetris.Bond := (c, i)
    have hmem :
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈
            pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ ↔
          Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈
            pairRemovalPlaquetteSupport n Θ₁ Θ₂ M ρ := by
      rw [hsupport]
    rw [pairRemovalSupport_disagreement_iff n Θ₁ Θ₂ M σ.1 σ.2 b,
      pairRemovalSupport_disagreement_iff n Θ₁ Θ₂ M ρ.1 ρ.2 b] at hmem
    exact hmem
  let c₀ : Cube := (0, 0,
    -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 2)
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.property
  have hθ : (2 : ℝ) ≤ (Θ₁ : ℝ) + (Θ₂ : ℝ) := by
    have hθ₁ : 1 ≤ (Θ₁ : ℕ) := Nat.succ_le_of_lt Θ₁.property
    have hθ₂ : 1 ≤ (Θ₂ : ℕ) := Nat.succ_le_of_lt Θ₂.property
    have hnat : 2 ≤ (Θ₁ : ℕ) + (Θ₂ : ℕ) := by omega
    exact_mod_cast hnat
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv : (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2 / (n : ℝ) ≤
      (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2 := by
    apply (div_le_iff₀ hnpos).2
    have hnonneg : 0 ≤
        (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2 := by positivity
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hn)]
  have hc₀ : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c₀ := by
    unfold TiltedIsing.InBottomSlab
    dsimp [c₀]
    push_cast
    have hsum : (2 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ) := hθ
    have hnum : ((Θ₁ : ℕ) : ℝ) * (0 + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * (0 + 1 / 2) =
        (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2 := by ring
    rw [hnum]
    nlinarith [hdiv, hsum]
  have hvalue : σ.1 c₀ = ρ.1 c₀ := by
    rw [σ.2.2.1 c₀ hc₀, ρ.2.2.1 c₀ hc₀]
  exact TiltedIsing.Impl.binary_eq_of_same_disagreements σ.1 ρ.1 hsame c₀ hvalue

/-- A normalized cochain with nonempty connected quotient support is a connected cylinder
plaquette surface, grouped here by its area (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
def IsConnectedPairRemovalSupport
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : PairRemovalConfig n Θ₁ Θ₂ M) : Prop :=
  (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ).Nonempty ∧
    ((cylinderPlaquetteGraph n Θ₁ Θ₂).induce
      (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ :
        Set (CylinderPlaquetteQuotient n Θ₁ Θ₂))).Connected

/-- The finite family of normalized connected cochains with a specified quotient-support area.
`pairRemovalConfig_eq_of_support_eq` makes this family no larger than its set of supports. -/
noncomputable def pairRemovalConnectedConfigs
    (n Θ₁ Θ₂ : ℕ+) (M m : ℕ) : Finset (PairRemovalConfig n Θ₁ Θ₂ M) := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact Finset.univ.filter fun σ =>
    (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ).card = m ∧
      IsConnectedPairRemovalSupport n Θ₁ Θ₂ M σ

/-- Signed height of a cube center relative to the tilted interface plane. -/
@[expose] noncomputable def pairRemovalTiltedHeight (n Θ₁ Θ₂ : ℕ+) (c : Cube) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

/-- A quotient bond meets the finite tilted cylinder when its unit segment intersects the
closed band between the two tilted boundary planes. This is the bond carrier in the source's
definition of `V_Λ` (Proposition 2.10 [`prop:ising-multiple-surfaces`]; compare Definition 1.1 [`def:3dIsing`]). -/
@[expose] def pairRemovalBondMeetsCylinder
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (b : TiltedIsing.Impl.Tetris.Bond) : Prop :=
  min (pairRemovalTiltedHeight n Θ₁ Θ₂ b.1)
      (pairRemovalTiltedHeight n Θ₁ Θ₂ (b.1 + TiltedIsing.unitVec b.2)) ≤ (M : ℝ) ∧
    -(M : ℝ) ≤ max (pairRemovalTiltedHeight n Θ₁ Θ₂ b.1)
      (pairRemovalTiltedHeight n Θ₁ Θ₂ (b.1 + TiltedIsing.unitVec b.2))

private theorem pairRemovalDisagreementBond_meetsCylinder
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (b : TiltedIsing.Impl.Tetris.Bond)
    (hdis : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)) :
    pairRemovalBondMeetsCylinder n Θ₁ Θ₂ M b := by
  rcases hσ with ⟨_, hbottom, htop⟩
  have hbottom' : ∀ c, pairRemovalTiltedHeight n Θ₁ Θ₂ c < -(M : ℝ) →
      σ c = true := by
    intro c hc
    apply hbottom c
    unfold TiltedIsing.InBottomSlab
    dsimp [pairRemovalTiltedHeight] at hc ⊢
    linarith
  have htop' : ∀ c, (M : ℝ) < pairRemovalTiltedHeight n Θ₁ Θ₂ c →
      σ c = false := by
    intro c hc
    apply htop c
    unfold TiltedIsing.InTopSlab
    dsimp [pairRemovalTiltedHeight] at hc ⊢
    linarith
  constructor
  · by_contra h
    have h' : (M : ℝ) < min (pairRemovalTiltedHeight n Θ₁ Θ₂ b.1)
        (pairRemovalTiltedHeight n Θ₁ Θ₂ (b.1 + TiltedIsing.unitVec b.2)) :=
      lt_of_not_ge h
    rcases lt_min_iff.mp h' with ⟨h₀, h₁⟩
    exact hdis (by rw [htop' b.1 h₀, htop' _ h₁])
  · by_contra h
    have h' : max (pairRemovalTiltedHeight n Θ₁ Θ₂ b.1)
        (pairRemovalTiltedHeight n Θ₁ Θ₂ (b.1 + TiltedIsing.unitVec b.2)) < -(M : ℝ) :=
      lt_of_not_ge h
    rcases max_lt_iff.mp h' with ⟨h₀, h₁⟩
    exact hdis (by rw [hbottom' b.1 h₀, hbottom' _ h₁])

/-- The literal quotient-cylinder bond carrier counted by `V_Λ`, including boundary-crossing
bonds. -/
@[expose] def pairRemovalCylinderBondSet
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Set (CylinderPlaquetteQuotient n Θ₁ Θ₂) :=
  {q | ∃ b : TiltedIsing.Impl.Tetris.Bond,
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b = q ∧
      pairRemovalBondMeetsCylinder n Θ₁ Θ₂ M b}

private theorem pairRemovalTiltedHeight_period
    (n Θ₁ Θ₂ : ℕ+) (c δ : Cube)
    (hδ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ) :
    pairRemovalTiltedHeight n Θ₁ Θ₂ (c + δ) =
      pairRemovalTiltedHeight n Θ₁ Θ₂ c := by
  rcases hδ with ⟨a, b, rfl⟩
  rcases c with ⟨x, y, z⟩
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold pairRemovalTiltedHeight
  dsimp [Prod.add_def]
  push_cast
  field_simp
  ring

private theorem pairRemovalTiltedHeight_step
    (n Θ₁ Θ₂ : ℕ+) (c : Cube) (i : Fin 3) :
    pairRemovalTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) -
        pairRemovalTiltedHeight n Θ₁ Θ₂ c =
      if i = 0 then (Θ₁ : ℝ) / ((n : ℕ) : ℝ)
      else if i = 1 then (Θ₂ : ℝ) / ((n : ℕ) : ℝ) else 1 := by
  fin_cases i <;>
    simp [pairRemovalTiltedHeight, TiltedIsing.unitVec, Prod.add_def] <;> ring

private theorem pairRemovalBondMeetsCylinder_translate
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (δ : Cube) (b : TiltedIsing.Impl.Tetris.Bond)
    (hδ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ) :
    pairRemovalBondMeetsCylinder n Θ₁ Θ₂ M (translateBond δ b) ↔
      pairRemovalBondMeetsCylinder n Θ₁ Θ₂ M b := by
  rcases b with ⟨c, i⟩
  have hstart := pairRemovalTiltedHeight_period n Θ₁ Θ₂ c δ hδ
  have hend := pairRemovalTiltedHeight_period n Θ₁ Θ₂
    (c + TiltedIsing.unitVec i) δ hδ
  have hcoord : c + δ + TiltedIsing.unitVec i =
      c + TiltedIsing.unitVec i + δ := by
    ext <;> simp [Prod.add_def, add_comm, add_left_comm, add_assoc]
  simpa [pairRemovalBondMeetsCylinder, translateBond, hcoord, hstart, hend]

/-- Every bond meeting the finite tilted cylinder has a representative in the finite
fundamental box used to materialize its quotient class. -/
private theorem pairRemovalMeetingBond_mem_roots
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (b : TiltedIsing.Impl.Tetris.Bond)
    (hmeet : pairRemovalBondMeetsCylinder n Θ₁ Θ₂ M b) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈ pairRemovalCylinderRoots n Θ₁ Θ₂ M := by
  classical
  rcases b with ⟨c, i⟩
  let N : ℤ := ((n : ℕ) : ℤ)
  let qx := c.1 / N
  let qy := c.2.1 / N
  let x₀ := c.1 % N
  let y₀ := c.2.1 % N
  let z₀ := c.2.2 + qx * ((Θ₁ : ℕ) : ℤ) + qy * ((Θ₂ : ℕ) : ℤ)
  let δ : Cube := (-qx * N, -qy * N,
    qx * ((Θ₁ : ℕ) : ℤ) + qy * ((Θ₂ : ℕ) : ℤ))
  let b₀ : TiltedIsing.Impl.Tetris.Bond := ((x₀, y₀, z₀), i)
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
    ext <;> ring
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
  have hmeet₀ : pairRemovalBondMeetsCylinder n Θ₁ Θ₂ M b₀ := by
    have hbtrans : translateBond δ (c, i) = b₀ := by
      apply Prod.ext
      · exact hcoords
      · rfl
    rw [← hbtrans]
    exact (pairRemovalBondMeetsCylinder_translate n Θ₁ Θ₂ M δ (c, i) hδ).mpr hmeet
  have hdeltaHeight :
      0 ≤ pairRemovalTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) -
        pairRemovalTiltedHeight n Θ₁ Θ₂ c ∧
      pairRemovalTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) -
        pairRemovalTiltedHeight n Θ₁ Θ₂ c ≤
          1 + (Θ₁ : ℝ) + (Θ₂ : ℝ) := by
    have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by
      have hnat : 1 ≤ (n : ℕ) := by omega
      exact_mod_cast hnat
    have hnpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
    have hθ₁nonneg : (0 : ℝ) ≤ (Θ₁ : ℝ) := by positivity
    have hθ₂nonneg : (0 : ℝ) ≤ (Θ₂ : ℝ) := by positivity
    have hθ₁ : (Θ₁ : ℝ) / ((n : ℕ) : ℝ) ≤ (Θ₁ : ℝ) := by
      rw [div_le_iff₀ hnpos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (Θ₁ : ℝ) by positivity)
        (sub_nonneg.mpr hn)]
    have hθ₂ : (Θ₂ : ℝ) / ((n : ℕ) : ℝ) ≤ (Θ₂ : ℝ) := by
      rw [div_le_iff₀ hnpos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (Θ₂ : ℝ) by positivity)
        (sub_nonneg.mpr hn)]
    rw [pairRemovalTiltedHeight_step]
    constructor
    · split_ifs <;> positivity
    · split_ifs <;> linarith [hθ₁, hθ₂, hθ₁nonneg, hθ₂nonneg]
  have hplane :
      0 ≤ ((((Θ₁ : ℕ) : ℝ) * ((x₀ : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y₀ : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) ∧
      ((((Θ₁ : ℕ) : ℝ) * ((x₀ : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y₀ : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) ≤
          (Θ₁ : ℝ) + (Θ₂ : ℝ) := by
    have hn : 0 < ((n : ℕ) : ℝ) := by positivity
    have hxR : (x₀ : ℝ) + 1 / 2 ≤ ((n : ℕ) : ℝ) := by
      have hxN : x₀ ≤ N - 1 := by omega
      have hxReal : (x₀ : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by
        exact_mod_cast (show x₀ + 1 ≤ N by omega)
      linarith
    have hyR : (y₀ : ℝ) + 1 / 2 ≤ ((n : ℕ) : ℝ) := by
      have hyN : y₀ ≤ N - 1 := by omega
      have hyReal : (y₀ : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by
        exact_mod_cast (show y₀ + 1 ≤ N by omega)
      linarith
    constructor
    · positivity
    · rw [div_le_iff₀ hn]
      nlinarith [mul_le_mul_of_nonneg_left hxR (show 0 ≤ (Θ₁ : ℝ) by positivity),
        mul_le_mul_of_nonneg_left hyR (show 0 ≤ (Θ₂ : ℝ) by positivity)]
  rcases hmeet₀ with ⟨hmin₀, hmax₀⟩
  have hstart₀ : pairRemovalTiltedHeight n Θ₁ Θ₂ (x₀, y₀, z₀) =
      pairRemovalTiltedHeight n Θ₁ Θ₂ c := by
    rw [← hcoords]
    exact pairRemovalTiltedHeight_period n Θ₁ Θ₂ c δ hδ
  have hendCoord : (x₀, y₀, z₀) + TiltedIsing.unitVec i =
      (c + TiltedIsing.unitVec i) + δ := by
    rw [← hcoords]
    ext <;> simp [Prod.add_def] <;> abel
  have hend₀ : pairRemovalTiltedHeight n Θ₁ Θ₂
      ((x₀, y₀, z₀) + TiltedIsing.unitVec i) =
      pairRemovalTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) := by
    rw [hendCoord]
    exact pairRemovalTiltedHeight_period n Θ₁ Θ₂
      (c + TiltedIsing.unitVec i) δ hδ
  have h₀ : pairRemovalTiltedHeight n Θ₁ Θ₂ (x₀, y₀, z₀) ≤ (M : ℝ) := by
    have hle : pairRemovalTiltedHeight n Θ₁ Θ₂ c ≤
        pairRemovalTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) :=
      (sub_nonneg.mp hdeltaHeight.1)
    have hle₀ : pairRemovalTiltedHeight n Θ₁ Θ₂ (x₀, y₀, z₀) ≤
        pairRemovalTiltedHeight n Θ₁ Θ₂ ((x₀, y₀, z₀) + TiltedIsing.unitVec i) := by
      rw [hstart₀, hend₀]
      exact hle
    rw [min_eq_left hle₀] at hmin₀
    exact hmin₀
  have h₁ : -(M : ℝ) ≤
      pairRemovalTiltedHeight n Θ₁ Θ₂ ((x₀, y₀, z₀) + TiltedIsing.unitVec i) := by
    have hle₀ : pairRemovalTiltedHeight n Θ₁ Θ₂ (x₀, y₀, z₀) ≤
        pairRemovalTiltedHeight n Θ₁ Θ₂ ((x₀, y₀, z₀) + TiltedIsing.unitVec i) := by
      have hle : pairRemovalTiltedHeight n Θ₁ Θ₂ c ≤
          pairRemovalTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) :=
        (sub_nonneg.mp hdeltaHeight.1)
      rw [hstart₀, hend₀]
      exact hle
    rw [max_eq_right hle₀] at hmax₀
    exact hmax₀
  have hzloR : -(M : ℝ) - 2 * ((Θ₁ : ℕ) : ℝ) -
      2 * ((Θ₂ : ℕ) : ℝ) - 2 ≤ (z₀ : ℝ) := by
    have hdelta' := hdeltaHeight.2
    rw [← hend₀, ← hstart₀] at hdelta'
    have hstartLower : -(M : ℝ) - (1 + (Θ₁ : ℝ) + (Θ₂ : ℝ)) ≤
        pairRemovalTiltedHeight n Θ₁ Θ₂ (x₀, y₀, z₀) := by
      linarith [h₁, hdelta']
    dsimp [pairRemovalTiltedHeight] at hstartLower
    dsimp [z₀]
    linarith [hplane.2]
  have hzhouR : (z₀ : ℝ) ≤ (M : ℝ) +
      2 * ((Θ₁ : ℕ) : ℝ) + 2 * ((Θ₂ : ℕ) : ℝ) + 2 := by
    dsimp [pairRemovalTiltedHeight] at h₀
    dsimp [z₀]
    linarith [hplane.1]
  have hzlo : -cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ z₀ := by
    have hzloZ : -(M : ℤ) - 2 * ((Θ₁ : ℕ) : ℤ) -
        2 * ((Θ₂ : ℕ) : ℤ) - 2 ≤ z₀ := by
      exact_mod_cast hzloR
    change -((M : ℤ) + 2 * ((Θ₁ : ℕ) : ℤ) +
      2 * ((Θ₂ : ℕ) : ℤ) + 2) ≤ z₀
    omega
  have hzhou : z₀ ≤ cylinderPlaquetteHeightBound Θ₁ Θ₂ M := by
    have hzhouZ : z₀ ≤ (M : ℤ) + 2 * ((Θ₁ : ℕ) : ℤ) +
        2 * ((Θ₂ : ℕ) : ℤ) + 2 := by
      exact_mod_cast hzhouR
    change z₀ ≤ (M : ℤ) + 2 * ((Θ₁ : ℕ) : ℤ) +
      2 * ((Θ₂ : ℕ) : ℤ) + 2
    exact hzhouZ
  have hrep : b₀ ∈ cylinderPlaquetteRepresentativeSet n Θ₁ Θ₂ M := by
    change 0 ≤ x₀ ∧ x₀ < ((n : ℕ) : ℤ) ∧
      0 ≤ y₀ ∧ y₀ < ((n : ℕ) : ℤ) ∧
      -cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ z₀ ∧
        z₀ ≤ cylinderPlaquetteHeightBound Θ₁ Θ₂ M
    exact ⟨hx₀, by simpa [N] using hx₁, hy₀, by simpa [N] using hy₁, hzlo, hzhou⟩
  unfold pairRemovalCylinderRoots
  letI : Finite (FiniteCylinderPlaquette n Θ₁ Θ₂ M) :=
    finiteCylinderPlaquette_finite n Θ₁ Θ₂ M
  letI : Fintype (FiniteCylinderPlaquette n Θ₁ Θ₂ M) := Fintype.ofFinite _
  apply Finset.mem_image.mpr
  refine ⟨⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₀, b₀, hrep, rfl⟩,
    Finset.mem_univ _, ?_⟩
  simpa [hquot]

/-- `V_Λ` is the literal number of quotient bonds whose segments meet the finite tilted
cylinder (Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
noncomputable def pairRemovalCylinderBondRoots
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂) := by
  classical
  exact (pairRemovalCylinderRoots n Θ₁ Θ₂ M).filter fun q =>
    q ∈ pairRemovalCylinderBondSet n Θ₁ Θ₂ M

/-- Every finite-cylinder disagreement plaquette is one of the quotient-cylinder bond roots. -/
theorem pairRemovalSupport_subset_cylinderBondRoots
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : PairRemovalConfig n Θ₁ Θ₂ M) :
    pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ ⊆
      pairRemovalCylinderBondRoots n Θ₁ Θ₂ M := by
  classical
  intro q hq
  rcases (mem_pairRemovalPlaquetteSupport_iff n Θ₁ Θ₂ M σ q).mp hq with
    ⟨b, hb, hq⟩
  have hmeet := pairRemovalDisagreementBond_meetsCylinder n Θ₁ Θ₂ M σ.1 σ.2 b
    hb.2.2.2.2
  rw [← hq]
  simp only [pairRemovalCylinderBondRoots, Finset.mem_filter]
  exact ⟨pairRemovalMeetingBond_mem_roots n Θ₁ Θ₂ M b hmeet, b, rfl, hmeet⟩

/-- Rooted connected sets in the quotient-cylinder bond carrier obey the degree-18 animal
bound. The roots are the cylinder's own possible plaquettes (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemoval_connectedSetCountOnCylinderBonds
    (n Θ₁ Θ₂ : ℕ+) (M m : ℕ) :
    (TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots
      (cylinderPlaquetteGraph n Θ₁ Θ₂)
      (pairRemovalCylinderBondRoots n Θ₁ Θ₂ M) m).ncard ≤
      (pairRemovalCylinderBondRoots n Θ₁ Θ₂ M).card * 18 ^ (2 * (m - 1)) := by
  classical
  let G := cylinderPlaquetteGraph n Θ₁ Θ₂
  let roots := pairRemovalCylinderBondRoots n Θ₁ Θ₂ M
  letI : G.LocallyFinite := fun q => by
    letI : Finite (G.neighborSet q) := (pairRemovalNeighborSet_finite_card_le q).1
    exact Fintype.ofFinite _
  have hdeg : ∀ q : CylinderPlaquetteQuotient n Θ₁ Θ₂, G.degree q ≤ 18 := by
    intro q
    rw [← SimpleGraph.ncard_neighborSet]
    exact (pairRemovalNeighborSet_finite_card_le q).2
  exact TiltedIsing.Impl.Combinatorics.connectedSetCountOnRoots G 18 hdeg roots m

/-- At each area `m`, the number of normalized connected component cochains is at most the
finite-root animal count (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemovalConnectedConfigs_card_le
    (n Θ₁ Θ₂ : ℕ+) (M m : ℕ) :
    (pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card ≤
      (pairRemovalCylinderBondRoots n Θ₁ Θ₂ M).card * 18 ^ (2 * (m - 1)) := by
  classical
  let G := cylinderPlaquetteGraph n Θ₁ Θ₂
  let roots := pairRemovalCylinderBondRoots n Θ₁ Θ₂ M
  let animals := TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots G roots m
  letI : G.LocallyFinite := fun q => by
    letI : Finite (G.neighborSet q) := (pairRemovalNeighborSet_finite_card_le q).1
    exact Fintype.ofFinite _
  letI : DecidableRel G.Adj := Classical.decRel _
  have hanimalsFinite : animals.Finite :=
    TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots_finite G roots m
  have hinj : Set.InjOn (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M)
      (pairRemovalConnectedConfigs n Θ₁ Θ₂ M m : Set (PairRemovalConfig n Θ₁ Θ₂ M)) := by
    intro σ hσ ρ hρ heq
    exact pairRemovalConfig_eq_of_support_eq n Θ₁ Θ₂ M σ ρ heq
  have himage :
      (pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).image
          (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M) ⊆ hanimalsFinite.toFinset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨σ, hσ, rfl⟩
    rw [hanimalsFinite.mem_toFinset]
    have hprops := (Finset.mem_filter.mp hσ).2
    rcases hprops with ⟨hcard, hconn⟩
    rcases hconn with ⟨⟨q, hq⟩, hconnected⟩
    have hroot : q ∈ roots := by
      exact pairRemovalSupport_subset_cylinderBondRoots n Θ₁ Θ₂ M σ hq
    exact ⟨hcard, hconnected, q, hroot, hq⟩
  have hanimalsCard := pairRemoval_connectedSetCountOnCylinderBonds n Θ₁ Θ₂ M m
  calc
    (pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card =
        ((pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).image
          (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M)).card := by
            rw [Finset.card_image_iff.mpr hinj]
    _ ≤ hanimalsFinite.toFinset.card := Finset.card_le_card himage
    _ = animals.ncard := (Set.ncard_eq_toFinset_card _ hanimalsFinite).symm
    _ ≤ roots.card * 18 ^ (2 * (m - 1)) := by
      simpa [animals, roots, G] using hanimalsCard

/-- Every plaquette in a normalized cochain support is a vertex in the finite cylinder root
carrier (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem pairRemovalSupport_subset_roots
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : PairRemovalConfig n Θ₁ Θ₂ M) :
    pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ ⊆
      pairRemovalCylinderRoots n Θ₁ Θ₂ M := by
  classical
  intro q hq
  obtain ⟨q', hqval⟩ :=
    pairRemovalSupport_subset_finiteCylinder n Θ₁ Θ₂ M σ q hq
  unfold pairRemovalCylinderRoots
  letI : Finite (FiniteCylinderPlaquette n Θ₁ Θ₂ M) :=
    finiteCylinderPlaquette_finite n Θ₁ Θ₂ M
  letI : Fintype (FiniteCylinderPlaquette n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact Finset.mem_image.mpr ⟨q', Finset.mem_univ _, hqval⟩

/-- If `K ≥ 3`, two distinct edges on the end path yield disjoint normalized connected
component cochains. Their areas are both at least the monotone sector area
(the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]). -/
theorem exists_two_connected_path_cochains
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hK : 3 ≤ TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ) :
    ∃ τ₁ τ₂ : PairRemovalConfig n Θ₁ Θ₂ M,
      IsConnectedPairRemovalSupport n Θ₁ Θ₂ M τ₁ ∧
      IsConnectedPairRemovalSupport n Θ₁ Θ₂ M τ₂ ∧
      Disjoint (disagreementBonds τ₁.1) (disagreementBonds τ₂.1) ∧
      disagreementBonds τ₁.1 ⊆ disagreementBonds σ.1 ∧
      disagreementBonds τ₂.1 ⊆ disagreementBonds σ.1 ∧
      sectorArea n Θ₁ Θ₂ ≤ TiltedIsing.isingEnergy n τ₁.1 ∧
      sectorArea n Θ₁ Θ₂ ≤ TiltedIsing.isingEnergy n τ₂.1 := by
  classical
  let htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (lowerEndCube Θ₁ Θ₂ M)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (upperEndCube M)
  let path := Classical.choose (htree.existsUnique_path lo hi)
  have hpath : path.IsPath := (Classical.choose_spec (htree.existsUnique_path lo hi)).1
  let components := TiltedIsing.Impl.Erasure.pathPlaquetteComponents n Θ₁ Θ₂ σ.1 path
  have hcard : components.card =
      TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ := by rfl
  have hlt : 1 < components.card := by rw [hcard]; omega
  obtain ⟨q₁, q₂, hq₁, hq₂, hqne⟩ := Finset.one_lt_card_iff.mp hlt
  change q₁ ∈ path.edges.toFinset.attach.image
    (TiltedIsing.Impl.Erasure.pathPlaquetteComponent n Θ₁ Θ₂ σ.1 path) at hq₁
  change q₂ ∈ path.edges.toFinset.attach.image
    (TiltedIsing.Impl.Erasure.pathPlaquetteComponent n Θ₁ Θ₂ σ.1 path) at hq₂
  rcases Finset.mem_image.mp hq₁ with ⟨e₁, he₁, rfl⟩
  rcases Finset.mem_image.mp hq₂ with ⟨e₂, he₂, rfl⟩
  have he₁' : e₁.1 ∈ path.edges := List.mem_toFinset.mp e₁.2
  have he₂' : e₂.1 ∈ path.edges := List.mem_toFinset.mp e₂.2
  let hbond₁ := TiltedIsing.Impl.Erasure.phaseGraph_walk_edge_has_disagreementBond
    n Θ₁ Θ₂ σ.1 path e₁.1 he₁'
  let hbond₂ := TiltedIsing.Impl.Erasure.phaseGraph_walk_edge_has_disagreementBond
    n Θ₁ Θ₂ σ.1 path e₂.1 he₂'
  let b₁ := Classical.choose hbond₁
  let b₂ := Classical.choose hbond₂
  have hb₁ := Classical.choose_spec hbond₁
  have hb₂ := Classical.choose_spec hbond₂
  have hedge₁ : Sym2.mk (Quot.mk _ b₁.1)
      (Quot.mk _ (b₁.1 + TiltedIsing.unitVec b₁.2)) ∈ path.edges := by
    rw [hb₁.2]
    exact he₁'
  have hedge₂ : Sym2.mk (Quot.mk _ b₂.1)
      (Quot.mk _ (b₂.1 + TiltedIsing.unitVec b₂.2)) ∈ path.edges := by
    rw [hb₂.2]
    exact he₂'
  have hdistinct : ¬ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b₁ b₂ := by
    intro hcomp
    apply hqne
    have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1 σ.2 b₁ b₂ hb₁.1 hb₂.1).mp hcomp
    change TiltedIsing.Impl.Erasure.pathPlaquetteComponent n Θ₁ Θ₂ σ.1 path e₁ =
      TiltedIsing.Impl.Erasure.pathPlaquetteComponent n Θ₁ Θ₂ σ.1 path e₂
    unfold TiltedIsing.Impl.Erasure.pathPlaquetteComponent
    exact Quot.sound hcomp
  let τ₁ := pathComponentCochain n Θ₁ Θ₂ M σ b₁ hb₁.1
  let τ₂ := pathComponentCochain n Θ₁ Θ₂ M σ b₂ hb₂.1
  let s₁ : PairRemovalConfig n Θ₁ Θ₂ M :=
    ⟨τ₁, (pathComponentCochain_spec n Θ₁ Θ₂ M σ b₁ hb₁.1 path hpath hedge₁).1⟩
  let s₂ : PairRemovalConfig n Θ₁ Θ₂ M :=
    ⟨τ₂, (pathComponentCochain_spec n Θ₁ Θ₂ M σ b₂ hb₂.1 path hpath hedge₂).1⟩
  have hconn₁ : IsConnectedPairRemovalSupport n Θ₁ Θ₂ M s₁ := by
    refine ⟨?_, ?_⟩
    · exact ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₁,
        pairRemovalPlaquetteSupport_complete n Θ₁ Θ₂ M τ₁ s₁.2 b₁
          ((pathComponentCochain_spec n Θ₁ Θ₂ M σ b₁ hb₁.1 path hpath hedge₁).2 b₁ |>.2
            (Relation.ReflTransGen.refl))⟩
    · simpa [s₁, τ₁] using pathComponentPlaquetteSupport_connected
        n Θ₁ Θ₂ M σ b₁ hb₁.1 path hpath hedge₁
  have hconn₂ : IsConnectedPairRemovalSupport n Θ₁ Θ₂ M s₂ := by
    refine ⟨?_, ?_⟩
    · exact ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b₂,
        pairRemovalPlaquetteSupport_complete n Θ₁ Θ₂ M τ₂ s₂.2 b₂
          ((pathComponentCochain_spec n Θ₁ Θ₂ M σ b₂ hb₂.1 path hpath hedge₂).2 b₂ |>.2
            (Relation.ReflTransGen.refl))⟩
    · simpa [s₂, τ₂] using pathComponentPlaquetteSupport_connected
        n Θ₁ Θ₂ M σ b₂ hb₂.1 path hpath hedge₂
  have hdisj := pathComponentCochains_disjoint_of_distinct_components
    n Θ₁ Θ₂ M σ b₁ b₂ hb₁.1 hb₂.1 path hpath hedge₁ path hpath hedge₂ hdistinct
  have hsub₁ := pathComponentCochain_support_subset
    n Θ₁ Θ₂ M σ b₁ hb₁.1 path hpath hedge₁
  have hsub₂ := pathComponentCochain_support_subset
    n Θ₁ Θ₂ M σ b₂ hb₂.1 path hpath hedge₂
  have harea₁ := isingMultipleSurfaces_minimumArea n Θ₁ Θ₂ M s₁
  have harea₂ := isingMultipleSurfaces_minimumArea n Θ₁ Θ₂ M s₂
  exact ⟨s₁, s₂, hconn₁, hconn₂, hdisj, hsub₁, hsub₂, harea₁.2.2, harea₂.2.2⟩

/-- All normalized finite-cylinder cochains with nonempty connected quotient support. -/
noncomputable def pairRemovalConnectedCandidates
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Finset (PairRemovalConfig n Θ₁ Θ₂ M) := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact Finset.univ.filter (IsConnectedPairRemovalSupport n Θ₁ Θ₂ M)

/-- The source volume `V_Λ`: the number of quotient-cylinder bonds that can meet the finite
cylinder (Proposition 2.10 [`prop:ising-multiple-surfaces`]). This is counted on the quotient carrier of actual
finite-cylinder disagreement locations, not in the larger fundamental-coordinate box. -/
@[expose] noncomputable def pairRemovalCylinderVolume
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : ℕ :=
  (pairRemovalCylinderBondRoots n Θ₁ Θ₂ M).card

/-- Area-indexed connected cochains; the first coordinate is the support cardinality. -/
noncomputable def pairRemovalConnectedAreaConfigs
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Finset (ℕ × PairRemovalConfig n Θ₁ Θ₂ M) := by
  classical
  exact (Finset.range (pairRemovalCylinderVolume n Θ₁ Θ₂ M + 1)).biUnion fun m =>
    (pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).image fun σ => (m, σ)

/-- The unnormalized one-surface sum over area-indexed connected cochains. -/
noncomputable def pairRemovalConnectedSurfaceWeight
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) : ℝ := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ p ∈ pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M,
    Real.exp (-β * (TiltedIsing.isingEnergy n p.2.1 : ℝ))

/-- Every connected normalized cochain has its unique area-indexed representative in the finite
surface family. -/
theorem pairRemovalConnectedAreaConfig_mem
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : PairRemovalConfig n Θ₁ Θ₂ M)
    (hσ : IsConnectedPairRemovalSupport n Θ₁ Θ₂ M σ) :
    ((pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ).card, σ) ∈
      pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M := by
  classical
  let V := pairRemovalCylinderVolume n Θ₁ Θ₂ M
  have hsize : (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ).card ≤ V :=
    Finset.card_le_card (pairRemovalSupport_subset_cylinderBondRoots n Θ₁ Θ₂ M σ)
  unfold pairRemovalConnectedAreaConfigs
  apply Finset.mem_biUnion.mpr
  refine ⟨(pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ).card,
    Finset.mem_range.mpr (by dsimp [V, pairRemovalCylinderVolume] at hsize ⊢; omega), ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨σ, ?_, rfl⟩
  simp [pairRemovalConnectedConfigs, hσ]

/-- The first coordinate of an area-indexed connected cochain is its support size. -/
theorem pairRemovalConnectedAreaConfigs_spec
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (p : ℕ × PairRemovalConfig n Θ₁ Θ₂ M)
    (hp : p ∈ pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M) :
    p.1 = (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M p.2).card ∧
      IsConnectedPairRemovalSupport n Θ₁ Θ₂ M p.2 := by
  classical
  unfold pairRemovalConnectedAreaConfigs at hp
  rcases Finset.mem_biUnion.mp hp with ⟨m, hm, hmem⟩
  rcases Finset.mem_image.mp hmem with ⟨σ, hσ, hpair⟩
  have hfirst : m = p.1 := congrArg Prod.fst hpair
  have hsecond : σ = p.2 := congrArg Prod.snd hpair
  unfold pairRemovalConnectedConfigs at hσ
  rcases Finset.mem_filter.mp hσ with ⟨_, hprops⟩
  rcases hprops with ⟨hcard, hconnected⟩
  constructor
  · calc
      p.1 = m := hfirst.symm
      _ = (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M σ).card := hcard.symm
      _ = (pairRemovalPlaquetteSupport n Θ₁ Θ₂ M p.2).card := by rw [hsecond]
  · simpa [hsecond] using hconnected

/-- The area-indexed surface sum is the sum by support cardinality. -/
theorem pairRemovalConnectedSurfaceWeight_eq_layers
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) :
    pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β =
      ∑ m ∈ Finset.range (pairRemovalCylinderVolume n Θ₁ Θ₂ M + 1),
        ((pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card : ℝ) *
          Real.exp (-β * (m : ℝ)) := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  let areas := Finset.range (pairRemovalCylinderVolume n Θ₁ Θ₂ M + 1)
  let layer (m : ℕ) :=
    (pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).image fun σ => (m, σ)
  have hdisj : Set.PairwiseDisjoint (↑areas) layer := by
    intro m hm k hk hmk
    apply Finset.disjoint_left.mpr
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨σ, _, hσ⟩
    rcases Finset.mem_image.mp hp₂ with ⟨ρ, _, hρ⟩
    apply hmk
    have hEq : (m, σ) = (k, ρ) := hσ.trans hρ.symm
    exact congrArg Prod.fst hEq
  unfold pairRemovalConnectedSurfaceWeight pairRemovalConnectedAreaConfigs
  change (∑ p ∈ areas.biUnion layer,
      Real.exp (-β * (TiltedIsing.isingEnergy n p.2.1 : ℝ))) = _
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_image (by
    intro σ hσ ρ hρ heq
    exact (Prod.mk.inj heq).2)]
  calc
    (∑ σ ∈ pairRemovalConnectedConfigs n Θ₁ Θ₂ M m,
        Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))) =
      ∑ σ ∈ pairRemovalConnectedConfigs n Θ₁ Θ₂ M m,
        Real.exp (-β * (m : ℝ)) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          unfold pairRemovalConnectedConfigs at hσ
          rcases Finset.mem_filter.mp hσ with ⟨_, hprops⟩
          have hcard := hprops.1
          have henergy : TiltedIsing.isingEnergy n σ.1 = m := by
            rw [← pairRemovalPlaquetteSupport_card n Θ₁ Θ₂ M σ]
            exact hcard
          rw [show (TiltedIsing.isingEnergy n σ.1 : ℝ) = (m : ℝ) by exact_mod_cast henergy]
    _ = ((pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card : ℝ) *
        Real.exp (-β * (m : ℝ)) := by simp

/-- A connected cochain cannot have area below the monotone sector area. -/
theorem pairRemovalConnectedConfigs_eq_empty_of_lt_sectorArea
    (n Θ₁ Θ₂ : ℕ+) (M m : ℕ)
    (hm : m < sectorArea n Θ₁ Θ₂) :
    pairRemovalConnectedConfigs n Θ₁ Θ₂ M m = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro σ hσ
  unfold pairRemovalConnectedConfigs at hσ
  rcases Finset.mem_filter.mp hσ with ⟨_, hprops⟩
  have henergy : TiltedIsing.isingEnergy n σ.1 = m := by
    rw [← pairRemovalPlaquetteSupport_card n Θ₁ Θ₂ M σ]
    exact hprops.1
  have hmin := (isingMultipleSurfaces_minimumArea n Θ₁ Θ₂ M σ).2.2
  omega

/-- Rooted animal counting and the Peierls factor give a geometric bound for one connected
surface. The entropy factor `324^m` is absorbed by the fixed energy shift 648. -/
theorem pairRemovalConnectedSurfaceWeight_le
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (hβ : 648 ≤ β) :
    pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β ≤
      2 * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) *
        Real.exp (-((β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ))) := by
  classical
  let V := pairRemovalCylinderVolume n Θ₁ Θ₂ M
  let N₀ := sectorArea n Θ₁ Θ₂
  let q : ℝ := 324 * Real.exp (-β)
  have hN₀ : 0 < N₀ := by
    dsimp [N₀, sectorArea]
    positivity
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hexp648 : (649 : ℝ) ≤ Real.exp 648 := by
    have h := Real.add_one_le_exp (648 : ℝ)
    norm_num at h
    exact h
  have hprod : Real.exp (-648) * Real.exp 648 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hneg648 : Real.exp (-648) ≤ 1 / 649 := by
    have hmul := mul_le_mul_of_nonneg_left hexp648 (Real.exp_nonneg (-648))
    nlinarith [hprod]
  have hβexp : Real.exp (-β) ≤ Real.exp (-648) :=
    Real.exp_le_exp.mpr (by linarith)
  have hq_half : q ≤ 1 / 2 := by
    dsimp [q]
    calc
      324 * Real.exp (-β) ≤ 324 * Real.exp (-648) :=
        mul_le_mul_of_nonneg_left hβexp (by norm_num)
      _ ≤ 324 / 649 := by
        calc
          324 * Real.exp (-648) ≤ 324 * (1 / 649) :=
            mul_le_mul_of_nonneg_left hneg648 (by norm_num)
          _ = 324 / 649 := by ring
      _ ≤ 1 / 2 := by norm_num
  have hq_lt_one : q < 1 := lt_of_le_of_lt hq_half (by norm_num)
  have h324 : (324 : ℝ) ≤ Real.exp 648 := by linarith
  have hq_shift : q ≤ Real.exp (-(β - 648)) := by
    dsimp [q]
    calc
      324 * Real.exp (-β) ≤ Real.exp 648 * Real.exp (-β) :=
        mul_le_mul_of_nonneg_right h324 (Real.exp_nonneg (-β))
      _ = Real.exp (-(β - 648)) := by rw [← Real.exp_add]; congr 1 <;> ring
  have hqN : q ^ N₀ ≤ Real.exp (-((β - 648) * (N₀ : ℝ))) := by
    have hpow := pow_le_pow_left₀ hq_nonneg hq_shift N₀
    calc
      q ^ N₀ ≤ Real.exp (-(β - 648)) ^ N₀ := hpow
      _ = Real.exp (-((β - 648) * (N₀ : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hden : 0 < 1 - q := by linarith
  have htail :
      q ^ N₀ / (1 - q) ≤ 2 * q ^ N₀ := by
    apply (div_le_iff₀ hden).2
    have hpow_nonneg : 0 ≤ q ^ N₀ := pow_nonneg hq_nonneg _
    nlinarith [mul_nonneg hpow_nonneg (sub_nonneg.mpr hq_half)]
  let layer (m : ℕ) :=
    ((pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card : ℝ) *
      Real.exp (-β * (m : ℝ))
  have hlayer (m : ℕ) (hm : N₀ ≤ m) :
      layer m ≤ (V : ℝ) * q ^ m := by
    have hmpos : 1 ≤ m := by omega
    have hpow : 18 ^ (2 * (m - 1)) ≤ 324 ^ m := by
      calc
        18 ^ (2 * (m - 1)) ≤ 18 ^ (2 * m) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 324 ^ m := by
          rw [show (324 : ℕ) = 18 ^ 2 by norm_num, pow_mul]
    have hcard := pairRemovalConnectedConfigs_card_le n Θ₁ Θ₂ M m
    have hcard' : (pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card ≤ V * 324 ^ m := by
      exact hcard.trans (Nat.mul_le_mul_left V hpow)
    have hcardR :
        ((pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card : ℝ) ≤
          (V : ℝ) * (324 : ℝ) ^ m := by exact_mod_cast hcard'
    have hconst : layer m =
        ((pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card : ℝ) *
          Real.exp (-β * (m : ℝ)) := rfl
    have hexp : Real.exp (-β * (m : ℝ)) = Real.exp (-β) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    dsimp [layer]
    rw [hexp]
    calc
      ((pairRemovalConnectedConfigs n Θ₁ Θ₂ M m).card : ℝ) * Real.exp (-β) ^ m ≤
          ((V : ℝ) * (324 : ℝ) ^ m) * Real.exp (-β) ^ m :=
            mul_le_mul_of_nonneg_right hcardR (pow_nonneg (Real.exp_nonneg _) _)
      _ = (V : ℝ) * q ^ m := by
        dsimp [q]
        rw [mul_pow]
        ring
  have hzero (m : ℕ) (hm : m ∈ Finset.range (V + 1))
      (hsmall : m < N₀) : layer m = 0 := by
    dsimp [layer]
    rw [pairRemovalConnectedConfigs_eq_empty_of_lt_sectorArea n Θ₁ Θ₂ M m hsmall]
    simp
  rw [pairRemovalConnectedSurfaceWeight_eq_layers]
  have hIco_subset : Finset.Ico N₀ (V + 1) ⊆ Finset.range (V + 1) := by
    intro m hm
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
  have hzeroOutside (m : ℕ) (hm : m ∈ Finset.range (V + 1))
      (hout : m ∉ Finset.Ico N₀ (V + 1)) : layer m = 0 := by
    have hmupper := Finset.mem_range.mp hm
    have hmlower : m < N₀ := by
      by_contra hnot
      have hNle : N₀ ≤ m := by omega
      exact hout (Finset.mem_Ico.mpr ⟨hNle, hmupper⟩)
    exact hzero m hm hmlower
  have hsum_range := Finset.sum_subset hIco_subset hzeroOutside
  rw [← hsum_range]
  calc
    (∑ m ∈ Finset.Ico N₀ (V + 1), layer m) ≤
        ∑ m ∈ Finset.Ico N₀ (V + 1), (V : ℝ) * q ^ m := by
          apply Finset.sum_le_sum
          intro m hm
          exact hlayer m (Finset.mem_Ico.mp hm).1
    _ = (V : ℝ) * ∑ m ∈ Finset.Ico N₀ (V + 1), q ^ m := by
          rw [← Finset.mul_sum]
    _ ≤ (V : ℝ) * (q ^ N₀ / (1 - q)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg V)
          exact geom_sum_Ico_le_of_lt_one hq_nonneg hq_lt_one
    _ ≤ (V : ℝ) * (2 * q ^ N₀) := by
          apply mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg V)
    _ ≤ 2 * (V : ℝ) *
        Real.exp (-((β - 648) * (N₀ : ℝ))) := by
          calc
            (V : ℝ) * (2 * q ^ N₀) = 2 * (V : ℝ) * q ^ N₀ := by ring
            _ ≤ 2 * (V : ℝ) *
                Real.exp (-((β - 648) * (N₀ : ℝ))) :=
                  mul_le_mul_of_nonneg_left hqN (by positivity)

/-- Unnormalized Gibbs weight of the event that at least three end-separating components occur. -/
noncomputable def pairRemovalKge3Weight
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) : ℝ := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  exact ∑ σ ∈ (Finset.univ : Finset (PairRemovalConfig n Θ₁ Θ₂ M)).filter
      (fun σ => 3 ≤ TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ),
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))

/-- Gibbs probability of `K ≥ 3` in the finite cylinder. -/
noncomputable def pairRemovalKge3Probability
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) : ℝ :=
  pairRemovalKge3Weight n Θ₁ Θ₂ M β /
    pairRemovalPartitionFunction n Θ₁ Θ₂ M β

/-- An area-indexed connected surface and an ordered pair of such surfaces. -/
abbrev PairRemovalAreaConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  ℕ × PairRemovalConfig n Θ₁ Θ₂ M

abbrev PairRemovalSurfacePair (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  PairRemovalAreaConfig n Θ₁ Θ₂ M × PairRemovalAreaConfig n Θ₁ Θ₂ M

/-- The finite ordered family of disjoint connected surface pairs. -/
noncomputable def pairRemovalDisjointSurfacePairs
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Finset (PairRemovalSurfacePair n Θ₁ Θ₂ M) := by
  classical
  exact (pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M ×ˢ
      pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M).filter fun p =>
        Disjoint (TiltedIsing.Impl.Tetris.disagreementBonds p.1.2.1)
          (TiltedIsing.Impl.Tetris.disagreementBonds p.2.2.1)

/-- A fixed pair occurs when both normalized disagreement supports are present. -/
def pairRemovalSurfacePairOccurs
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (p : PairRemovalSurfacePair n Θ₁ Θ₂ M)
    (σ : PairRemovalConfig n Θ₁ Θ₂ M) : Prop :=
  TiltedIsing.Impl.Tetris.disagreementBonds p.1.2.1 ⊆
      TiltedIsing.Impl.Tetris.disagreementBonds σ.1 ∧
    TiltedIsing.Impl.Tetris.disagreementBonds p.2.2.1 ⊆
      TiltedIsing.Impl.Tetris.disagreementBonds σ.1

/-- Every configuration with at least three end-separating components contains an occurrence
of a pair in the finite family of disjoint connected surfaces. -/
theorem pairRemoval_exists_surface_pair_of_kge3
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : PairRemovalConfig n Θ₁ Θ₂ M)
    (hK : 3 ≤ TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ) :
    ∃ p ∈ pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M,
      pairRemovalSurfacePairOccurs n Θ₁ Θ₂ M p σ := by
  classical
  obtain ⟨τ₁, τ₂, hconn₁, hconn₂, hdisj, hsub₁, hsub₂, _, _⟩ :=
    exists_two_connected_path_cochains n Θ₁ Θ₂ M σ hK
  let p₁ : PairRemovalAreaConfig n Θ₁ Θ₂ M :=
    ((pairRemovalPlaquetteSupport n Θ₁ Θ₂ M τ₁).card, τ₁)
  let p₂ : PairRemovalAreaConfig n Θ₁ Θ₂ M :=
    ((pairRemovalPlaquetteSupport n Θ₁ Θ₂ M τ₂).card, τ₂)
  let p : PairRemovalSurfacePair n Θ₁ Θ₂ M := (p₁, p₂)
  have hp₁ : p₁ ∈ pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M :=
    pairRemovalConnectedAreaConfig_mem n Θ₁ Θ₂ M τ₁ hconn₁
  have hp₂ : p₂ ∈ pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M :=
    pairRemovalConnectedAreaConfig_mem n Θ₁ Θ₂ M τ₂ hconn₂
  have hprod : p ∈ pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M ×ˢ
      pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M := Finset.mem_product.mpr ⟨hp₁, hp₂⟩
  have hpair : p ∈ pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M := by
    unfold pairRemovalDisjointSurfacePairs
    exact Finset.mem_filter.mpr ⟨hprod, hdisj⟩
  refine ⟨p, hpair, ?_⟩
  exact ⟨hsub₁, hsub₂⟩

/-- The total specified-pair Peierls sum is dominated by the square of the one-surface sum. -/
theorem pairRemoval_disjoint_surface_pair_sum_le
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    (∑ p ∈ pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M,
      Real.exp (-β * ((TiltedIsing.isingEnergy n p.1.2.1 : ℝ) +
        (TiltedIsing.isingEnergy n p.2.2.1 : ℝ)))) ≤
      (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 := by
  classical
  let A := pairRemovalConnectedAreaConfigs n Θ₁ Θ₂ M
  let P := pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M
  let W (p : PairRemovalAreaConfig n Θ₁ Θ₂ M) :=
    Real.exp (-β * (TiltedIsing.isingEnergy n p.2.1 : ℝ))
  have hsubset : P ⊆ A ×ˢ A := by
    intro p hp
    unfold P pairRemovalDisjointSurfacePairs at hp
    exact (Finset.mem_filter.mp hp).1
  have hle :
      (∑ p ∈ P, Real.exp (-β * ((TiltedIsing.isingEnergy n p.1.2.1 : ℝ) +
        (TiltedIsing.isingEnergy n p.2.2.1 : ℝ)))) ≤
      ∑ p ∈ A ×ˢ A, W p.1 * W p.2 := by
    calc
      (∑ p ∈ P, Real.exp (-β * ((TiltedIsing.isingEnergy n p.1.2.1 : ℝ) +
          (TiltedIsing.isingEnergy n p.2.2.1 : ℝ)))) =
        ∑ p ∈ P, W p.1 * W p.2 := by
          apply Finset.sum_congr rfl
          intro p hp
          dsimp [W]
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ ∑ p ∈ A ×ˢ A, W p.1 * W p.2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
          intro p hp _
          exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hprod :
      (∑ p ∈ A ×ˢ A, W p.1 * W p.2) =
        (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 := by
    rw [Finset.sum_product]
    simp only [Prod.fst, Prod.snd]
    calc
      (∑ x ∈ A, ∑ y ∈ A, W x * W y) =
          ∑ x ∈ A, W x * (∑ y ∈ A, W y) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [← Finset.mul_sum]
      _ = (∑ x ∈ A, W x) * (∑ y ∈ A, W y) := by rw [← Finset.sum_mul]
      _ = (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 := by
            simp [W, A, pairRemovalConnectedSurfaceWeight, pow_two]
  exact hle.trans_eq hprod

/-- The event weight is at most the sum of all fixed disjoint-pair occurrence weights. -/
theorem pairRemovalKge3Weight_le_pair_occurrence_sum
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) :
    pairRemovalKge3Weight n Θ₁ Θ₂ M β ≤
      ∑ p ∈ pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M,
        specifiedPairOccurrenceWeight n Θ₁ Θ₂ M β p.1.2.1 p.2.2.1 := by
  classical
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  let A : Finset (PairRemovalConfig n Θ₁ Θ₂ M) :=
    Finset.univ.filter
      (fun σ => 3 ≤ TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ)
  let P := pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M
  let W (σ : PairRemovalConfig n Θ₁ Θ₂ M) :=
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1 : ℝ))
  let occurs (p : PairRemovalSurfacePair n Θ₁ Θ₂ M)
      (σ : PairRemovalConfig n Θ₁ Θ₂ M) :=
    pairRemovalSurfacePairOccurs n Θ₁ Θ₂ M p σ
  have hpoint (σ : PairRemovalConfig n Θ₁ Θ₂ M) (hσ : σ ∈ A) :
      W σ ≤ ∑ p ∈ P, if occurs p σ then W σ else 0 := by
    have hK := (Finset.mem_filter.mp hσ).2
    obtain ⟨p, hp, hocc⟩ := pairRemoval_exists_surface_pair_of_kge3 n Θ₁ Θ₂ M σ hK
    calc
      W σ = if occurs p σ then W σ else 0 := by simp [occurs, hocc]
      _ ≤ ∑ p ∈ P, if occurs p σ then W σ else 0 :=
        Finset.single_le_sum (s := P)
          (f := fun q => if occurs q σ then W σ else 0)
          (fun q hq => by split_ifs <;> positivity) hp
  have hweight :
      pairRemovalKge3Weight n Θ₁ Θ₂ M β = ∑ σ ∈ A, W σ := by
    simp [pairRemovalKge3Weight, A, W]
  rw [hweight]
  calc
    (∑ σ ∈ A, W σ) ≤
        ∑ σ ∈ A, ∑ p ∈ P, if occurs p σ then W σ else 0 := by
          apply Finset.sum_le_sum
          intro σ hσ
          exact hpoint σ hσ
    _ = ∑ p ∈ P, ∑ σ ∈ A, if occurs p σ then W σ else 0 := by
          rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ P,
        specifiedPairOccurrenceWeight n Θ₁ Θ₂ M β p.1.2.1 p.2.2.1 := by
          apply Finset.sum_le_sum
          intro p hp
          calc
            (∑ σ ∈ A, if occurs p σ then W σ else 0) ≤
                ∑ σ ∈ Finset.univ, if occurs p σ then W σ else 0 := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
                  intro σ hσ hmem
                  split_ifs <;> positivity
            _ = specifiedPairOccurrenceWeight n Θ₁ Θ₂ M β p.1.2.1 p.2.2.1 := by
                  unfold specifiedPairOccurrenceWeight
                  simp only [occurs, W, pairRemovalSurfacePairOccurs]
                  rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl
                  intro σ hσ
                  by_cases hocc : pairRemovalSurfacePairOccurs n Θ₁ Θ₂ M p σ
                  · simp [occurs, W, pairRemovalSurfacePairOccurs, hocc]
                  · simp [occurs, W, pairRemovalSurfacePairOccurs, hocc]

/-- Source node `prop:ising-multiple-surfaces#pair-removal` (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]): for an absolute sufficiently-large inverse-temperature constant, the probability
of at least three end-separating components is bounded by the volume square times the Peierls
tail. The constant 648 serves both as the prefactor and the threshold. -/
theorem pairRemoval_probability_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ), C ≤ β →
        pairRemovalKge3Probability n Θ₁ Θ₂ M β ≤
          C * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) ^ 2 *
            Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ)) := by
  classical
  refine ⟨648, by norm_num, ?_⟩
  intro n Θ₁ Θ₂ M β hβ
  letI : Fintype (PairRemovalConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  have hZ : 0 < pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
    obtain ⟨σ, hσ, _⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
    let s : PairRemovalConfig n Θ₁ Θ₂ M := ⟨σ, hσ⟩
    unfold pairRemovalPartitionFunction
    apply Finset.sum_pos
    · intro x hx
      exact Real.exp_pos _
    · exact ⟨s, Finset.mem_univ _⟩
  have hβnonneg : 0 ≤ β := le_trans (by norm_num : (0 : ℝ) ≤ 648) hβ
  have hsurface := pairRemovalConnectedSurfaceWeight_le n Θ₁ Θ₂ M β hβ
  have hpair := pairRemoval_disjoint_surface_pair_sum_le n Θ₁ Θ₂ M β hβnonneg
  have hocc := pairRemovalKge3Weight_le_pair_occurrence_sum n Θ₁ Θ₂ M β
  have hweightBound :
      pairRemovalKge3Weight n Θ₁ Θ₂ M β ≤
        (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 *
          pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
    calc
      pairRemovalKge3Weight n Θ₁ Θ₂ M β ≤
          ∑ p ∈ pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M,
            specifiedPairOccurrenceWeight n Θ₁ Θ₂ M β p.1.2.1 p.2.2.1 := hocc
      _ ≤ ∑ p ∈ pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M,
            Real.exp (-β * ((TiltedIsing.isingEnergy n p.1.2.1 : ℝ) +
              (TiltedIsing.isingEnergy n p.2.2.1 : ℝ))) *
                pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
              apply Finset.sum_le_sum
              intro p hp
              have hdisj := (Finset.mem_filter.mp hp).2
              have hnorm₁ : IsNormalizedEndCochain n Θ₁ Θ₂ M p.1.2.1 := by
                change p.1.2.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
                exact p.1.2.2
              have hnorm₂ : IsNormalizedEndCochain n Θ₁ Θ₂ M p.2.2.1 := by
                change p.2.2.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
                exact p.2.2.2
              exact specifiedPair_occurrence_weight_bound n Θ₁ Θ₂ M β
                p.1.2.1 p.2.2.1 hnorm₁ hnorm₂ hdisj hβnonneg
      _ = (∑ p ∈ pairRemovalDisjointSurfacePairs n Θ₁ Θ₂ M,
            Real.exp (-β * ((TiltedIsing.isingEnergy n p.1.2.1 : ℝ) +
              (TiltedIsing.isingEnergy n p.2.2.1 : ℝ)))) *
                pairRemovalPartitionFunction n Θ₁ Θ₂ M β := by
              rw [← Finset.sum_mul]
      _ ≤ (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 *
            pairRemovalPartitionFunction n Θ₁ Θ₂ M β :=
              mul_le_mul_of_nonneg_right hpair hZ.le
  have hprob : pairRemovalKge3Probability n Θ₁ Θ₂ M β ≤
      (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 := by
    unfold pairRemovalKge3Probability
    exact (div_le_iff₀ hZ).2 hweightBound
  have hsurface_nonneg : 0 ≤ pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β := by
    unfold pairRemovalConnectedSurfaceWeight
    apply Finset.sum_nonneg
    intro p hp
    exact Real.exp_nonneg _
  let B : ℝ := 2 * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) *
    Real.exp (-((β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ)))
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hsquare :
      (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 ≤ B ^ 2 := by
    calc
      (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 =
          pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β *
            pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β := by rw [pow_two]
      _ ≤ B * pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β :=
          mul_le_mul_of_nonneg_right hsurface hsurface_nonneg
      _ ≤ B * B := mul_le_mul_of_nonneg_left hsurface hBnonneg
      _ = B ^ 2 := (pow_two _).symm
  have hExpSq : Real.exp (-((β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ))) ^ 2 =
      Real.exp (-2 * (β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hBsq : B ^ 2 =
      4 * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) ^ 2 *
        Real.exp (-2 * (β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ)) := by
    dsimp [B]
    calc
      (2 * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) *
          Real.exp (-((β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ)))) ^ 2 =
        4 * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) ^ 2 *
          Real.exp (-((β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ))) ^ 2 := by ring
      _ = 4 * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) ^ 2 *
          Real.exp (-2 * (β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ)) := by rw [hExpSq]
  calc
    pairRemovalKge3Probability n Θ₁ Θ₂ M β ≤
        (pairRemovalConnectedSurfaceWeight n Θ₁ Θ₂ M β) ^ 2 := hprob
    _ ≤ B ^ 2 := hsquare
    _ = 4 * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) ^ 2 *
        Real.exp (-2 * (β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ)) := hBsq
    _ ≤ 648 * (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ) ^ 2 *
        Real.exp (-2 * (β - 648) * (sectorArea n Θ₁ Θ₂ : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 648)
            (sq_nonneg (pairRemovalCylinderVolume n Θ₁ Θ₂ M : ℝ))

end TiltedIsing.Impl.Ising

end
